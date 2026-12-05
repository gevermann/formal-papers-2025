module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Junming Liu, P. Muthukumar,
   "Multiplicative operators on analytic function spaces", arXiv:2512.05798 (v1),
   https://arxiv.org/abs/2512.05798v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05798.BesovCore

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary-Divergent Polynomials in Analytic Besov Spaces $B_p$

Establishes the construction of a sequence of complex polynomials bounded in the Besov norm
$\|\cdot\|_{B_p}$ ($1 < p < \infty$) whose pointwise evaluations at a given unimodular point
$c \in \partial\mathbb{D}$ grow unboundedly in modulus, completing the Besov-space polynomial
divergence component of Theorem 3.3 of Behera, Liu, and Muthukumar
(`arXiv:2512.05798v1`).

## Main declarations

* `Papers.arxiv_2512_05798.AnalyticBesovSpace.exists_poly_seq_besov_norm_bdd_eval_unbounded`:
  for $1 < p < \infty$ and any unimodular $c \in \mathbb{C}$ (`‖c‖ = 1`), there exist polynomials
  `P : ℕ → Polynomial ℂ` and `M ≥ 0` with `‖ofPolynomial p (P k)‖ ≤ M` for all `k` and
  `Tendsto (fun k ↦ ‖(P k).eval c‖) atTop atTop`.

## Source correspondence

* `Multiplicative_operators_5-12-2025.tex`:
  - Theorem 3.3 (`\label{almultbesov}`, lines 461--489):
    `AnalyticBesovSpace.exists_poly_seq_besov_norm_bdd_eval_unbounded`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2512_05798

namespace AnalyticBesovSpace

section BoundaryDivergence

private lemma one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane :=
  Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w])

private lemma four_exp_div_one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) :
    ((4 * Real.exp 1 : ℝ) : ℂ) / (1 - w) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have h1w : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hw)
  have hre_pos : 0 < (1 - w).re := by
    simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w]
  rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos (by positivity) hre_pos) (Complex.normSq_pos.mpr h1w)

private lemma log_four_exp_div_one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.log (((4 * Real.exp 1 : ℝ) : ℂ) / (1 - w)) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have h1w_norm_pos : 0 < ‖1 - w‖ :=
    norm_pos_iff.mpr (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hw))
  have h1w_le_two : ‖1 - w‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) w; rw [norm_one] at this; linarith
  have hdiv_ge_exp : Real.exp 1 ≤ 4 * Real.exp 1 / ‖1 - w‖ :=
    (le_div_iff₀ h1w_norm_pos).mpr (by nlinarith [Real.exp_pos 1])
  rw [Complex.log_re, norm_div, Complex.norm_of_nonneg (by positivity)]
  have hlog_ge : 1 ≤ Real.log (4 * Real.exp 1 / ‖1 - w‖) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hdiv_ge_exp)
  linarith

private lemma norm_log_four_exp_div_one_sub_ge (w : ℂ) :
    Real.log (4 * Real.exp 1 / ‖1 - w‖) ≤
      ‖Complex.log (((4 * Real.exp 1 : ℝ) : ℂ) / (1 - w))‖ := by
  have hre_le := Complex.re_le_norm (Complex.log (((4 * Real.exp 1 : ℝ) : ℂ) / (1 - w)))
  rwa [Complex.log_re, norm_div, Complex.norm_of_nonneg (by positivity)] at hre_le

private lemma norm_cpow_real_of_slitPlane {u : ℂ} (hu : u ∈ Complex.slitPlane) (s : ℝ) :
    ‖u ^ (s : ℂ)‖ = ‖u‖ ^ s := by
  rw [Complex.norm_cpow_of_ne_zero (Complex.slitPlane_ne_zero hu), Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]

private lemma norm_one_sub_circleMap_sq_ge {ρ θ : ℝ} (hρ0 : 0 ≤ ρ)
    (hθ : |θ| ≤ Real.pi) :
    (1 - ρ) ^ 2 + (4 * ρ / Real.pi ^ 2) * θ ^ 2 ≤ ‖1 - circleMap 0 ρ θ‖ ^ 2 := by
  have hc : circleMap 0 ρ θ = (ρ * Real.cos θ : ℝ) + (ρ * Real.sin θ : ℝ) * Complex.I := by
    rw [circleMap_zero, Complex.exp_mul_I]; push_cast; ring
  have hsq : ‖1 - circleMap 0 ρ θ‖ ^ 2 = 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
    rw [hc, show (1 : ℂ) - ((ρ * Real.cos θ : ℝ) + (ρ * Real.sin θ : ℝ) * Complex.I) =
        ((1 - ρ * Real.cos θ : ℝ) : ℂ) + (-(ρ * Real.sin θ) : ℝ) * Complex.I by push_cast; ring,
      Complex.sq_norm, Complex.normSq_add_mul_I]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hmul : 2 * ρ * Real.cos θ ≤ 2 * ρ * (1 - 2 / Real.pi ^ 2 * θ ^ 2) :=
    mul_le_mul_of_nonneg_left (Real.cos_le_one_sub_mul_cos_sq hθ) (by positivity)
  rw [hsq]
  linarith [show 1 - 2 * ρ * (1 - 2 / Real.pi ^ 2 * θ ^ 2) + ρ ^ 2 =
    (1 - ρ) ^ 2 + (4 * ρ / Real.pi ^ 2) * θ ^ 2 by ring]

private lemma rpow_div_log_monoOn {σ : ℝ} (hσ : 0 < σ) :
    MonotoneOn (fun t : ℝ ↦ t ^ σ / Real.log t)
      (Ici (max (Real.exp 1) (Real.exp (1 / σ)))) := by
  let a : ℝ := max (Real.exp 1) (Real.exp (1 / σ))
  have ha_ge_e : Real.exp 1 ≤ a := le_max_left _ _
  have ha_ge_s : Real.exp (1 / σ) ≤ a := le_max_right _ _
  have hdiff : ∀ t ∈ Ioi a,
      HasDerivAt (fun x : ℝ ↦ x ^ σ / Real.log x)
        ((t ^ (σ - 1) * (σ * Real.log t - 1)) / (Real.log t) ^ 2) t := fun t ht ↦ by
    have ht_pos : 0 < t := (Real.exp_pos 1).trans_le (ha_ge_e.trans (mem_Ioi.mp ht).le)
    have hlog_ge1 : 1 ≤ Real.log t :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
        (ha_ge_e.trans (mem_Ioi.mp ht).le))
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ σ) (σ * t ^ (σ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    refine (h1.div h2 (zero_lt_one.trans_le hlog_ge1).ne').congr_deriv ?_
    congr 1
    have ht_pow : t ^ σ * t⁻¹ = t ^ (σ - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos, sub_eq_add_neg]
    calc σ * t ^ (σ - 1) * Real.log t - t ^ σ * t⁻¹
        = σ * t ^ (σ - 1) * Real.log t - t ^ (σ - 1) := by rw [ht_pow]
      _ = t ^ (σ - 1) * (σ * Real.log t - 1) := by ring
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ σ / Real.log x) (Ici a) := fun t ht ↦ by
    have ht_pos : 0 < t := (Real.exp_pos 1).trans_le (ha_ge_e.trans ht)
    have hlog_ge1 : 1 ≤ Real.log t :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (ha_ge_e.trans ht))
    exact ((continuousAt_id.rpow_const (Or.inl ht_pos.ne')).div
      (Real.continuousAt_log ht_pos.ne') (zero_lt_one.trans_le hlog_ge1).ne').continuousWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici a) hcont ?_ ?_
  · rw [interior_Ici]; exact fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(hdiff t ht).deriv]
    have ht_pos : 0 < t := (Real.exp_pos 1).trans_le (ha_ge_e.trans (mem_Ioi.mp ht).le)
    have hlog_ge : 1 / σ ≤ Real.log t :=
      (Real.log_exp (1 / σ)).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) (ha_ge_s.trans (mem_Ioi.mp ht).le))
    have hmul : 1 ≤ σ * Real.log t := by
      have := mul_le_mul_of_nonneg_left hlog_ge hσ.le
      rwa [mul_one_div_cancel hσ.ne'] at this
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (by linarith)) (sq_nonneg _)

private lemma rpow_div_log_le_of_ge_exp {σ x y : ℝ} (hσ : 0 < σ)
    (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x ^ σ / Real.log x ≤ max 1 (Real.exp 1 / σ) * (y ^ σ / Real.log y) := by
  let a : ℝ := max (Real.exp 1) (Real.exp (1 / σ))
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hlogx : 1 ≤ Real.log x :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx)
  have hlogy : 1 ≤ Real.log y := hlogx.trans (Real.log_le_log hx_pos hxy)
  by_cases hxa : a ≤ x
  · exact (rpow_div_log_monoOn hσ hxa (hxa.trans hxy) hxy).trans
      (le_mul_of_one_le_left (div_nonneg (Real.rpow_nonneg hy_pos.le _) (by linarith))
        (le_max_left 1 _))
  · push Not at hxa
    have h1_lt_invσ : 1 < 1 / σ := by
      by_contra hle; push Not at hle
      linarith [show a = Real.exp 1 from max_eq_left (Real.exp_le_exp.mpr hle)]
    have ha_eq : a = Real.exp (1 / σ) := max_eq_right (Real.exp_le_exp.mpr h1_lt_invσ.le)
    have hx_lt_s : x < Real.exp (1 / σ) := ha_eq ▸ hxa
    have hlhs : x ^ σ / Real.log x ≤ Real.exp 1 := by
      refine (div_le_self (Real.rpow_nonneg hx_pos.le _) hlogx).trans ?_
      calc x ^ σ ≤ (Real.exp (1 / σ)) ^ σ := Real.rpow_le_rpow hx_pos.le hx_lt_s.le hσ.le
        _ = Real.exp ((1 / σ) * σ) := (Real.exp_mul (1 / σ) σ).symm
        _ = Real.exp 1 := by rw [one_div_mul_cancel hσ.ne']
    have hy_val_ge : σ ≤ y ^ σ / Real.log y := by
      by_cases hya : a ≤ y
      · have hmono := rpow_div_log_monoOn hσ (le_rfl : a ∈ Ici a) hya hya
        have ha_val : a ^ σ / Real.log a = σ * Real.exp 1 := by
          rw [ha_eq, Real.log_exp, ← Real.exp_mul, one_div_mul_cancel hσ.ne', div_eq_mul_inv,
            one_div, inv_inv, mul_comm]
        have hmono' : a ^ σ / Real.log a ≤ y ^ σ / Real.log y := hmono
        rw [ha_val] at hmono'
        exact (le_mul_of_one_le_right hσ.le (Real.one_le_exp zero_le_one)).trans hmono'
      · push Not at hya
        have hy_lt_s : y < Real.exp (1 / σ) := ha_eq ▸ hya
        have hlogy_le : Real.log y ≤ 1 / σ :=
          (Real.log_le_log hy_pos hy_lt_s.le).trans_eq (Real.log_exp _)
        have hys_ge1 : (1 : ℝ) ≤ y ^ σ :=
          Real.one_le_rpow ((Real.one_le_exp zero_le_one).trans (hx.trans hxy)) hσ.le
        calc σ = 1 / (1 / σ) := by rw [one_div_one_div]
          _ ≤ y ^ σ / Real.log y :=
            div_le_div₀ (Real.rpow_nonneg hy_pos.le _) hys_ge1
              (zero_lt_one.trans_le hlogy) hlogy_le
    calc x ^ σ / Real.log x ≤ Real.exp 1 := hlhs
      _ = (Real.exp 1 / σ) * σ := by rw [div_mul_cancel₀ _ hσ.ne']
      _ ≤ max 1 (Real.exp 1 / σ) * (y ^ σ / Real.log y) :=
          mul_le_mul (le_max_right 1 _) hy_val_ge hσ.le (le_trans zero_le_one (le_max_left 1 _))

private lemma inv_rpow_mul_log_rpow_le {δ β v w : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    (hv : 0 < v) (hvw : v ≤ w) (hw2 : w ≤ 2) :
    w ^ (-δ) * (Real.log (2 * Real.exp 1 / w)) ^ (-β) ≤
      (max 1 (Real.exp 1 / (δ / β))) ^ β *
        (v ^ (-δ) * (Real.log (2 * Real.exp 1 / v)) ^ (-β)) := by
  have hw : 0 < w := hv.trans_le hvw
  let x : ℝ := 2 * Real.exp 1 / w
  let y : ℝ := 2 * Real.exp 1 / v
  have hx_ge_e : Real.exp 1 ≤ x := (le_div_iff₀ hw).mpr (by nlinarith [Real.exp_pos 1])
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx_ge_e
  have hxy : x ≤ y := div_le_div_of_nonneg_left (by positivity) hv hvw
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hlogx : 0 < Real.log x :=
    zero_lt_one.trans_le ((Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx_ge_e))
  have hlogy : 0 < Real.log y := hlogx.trans_le (Real.log_le_log hx_pos hxy)
  let σ : ℝ := δ / β
  have hσ : 0 < σ := div_pos hδ hβ
  have hstep := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hx_pos.le _) hlogx.le)
    (rpow_div_log_le_of_ge_exp hσ hx_ge_e hxy) hβ.le
  rw [Real.mul_rpow (le_trans zero_le_one (le_max_left 1 _))
    (div_nonneg (Real.rpow_nonneg hy_pos.le _) hlogy.le),
    Real.div_rpow (Real.rpow_nonneg hx_pos.le _) hlogx.le,
    Real.div_rpow (Real.rpow_nonneg hy_pos.le _) hlogy.le,
    ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hy_pos.le,
    div_mul_cancel₀ _ hβ.ne'] at hstep
  have hxv : x ^ δ = (2 * Real.exp 1) ^ δ * w ^ (-δ) := by
    dsimp only [x]
    rw [Real.div_rpow (by positivity) hw.le, div_eq_mul_inv, Real.rpow_neg hw.le]
  have hyv : y ^ δ = (2 * Real.exp 1) ^ δ * v ^ (-δ) := by
    dsimp only [y]
    rw [Real.div_rpow (by positivity) hv.le, div_eq_mul_inv, Real.rpow_neg hv.le]
  rw [hxv, hyv, div_eq_mul_inv (_ * w ^ (-δ)), div_eq_mul_inv (_ * v ^ (-δ)),
    ← Real.rpow_neg hlogx.le, ← Real.rpow_neg hlogy.le] at hstep
  have h2e : 0 < (2 * Real.exp 1) ^ δ := by positivity
  have hcancel : (2 * Real.exp 1) ^ δ * (w ^ (-δ) * (Real.log x) ^ (-β)) ≤
      (2 * Real.exp 1) ^ δ * ((max 1 (Real.exp 1 / σ)) ^ β *
        (v ^ (-δ) * (Real.log y) ^ (-β))) := by linarith
  exact le_of_mul_le_mul_left hcancel h2e

private lemma setIntegral_circleMap_norm_one_sub_rpow_neg_le {q ρ : ℝ} (hq : 1 < q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ θ in Ioo (-Real.pi) Real.pi, ‖1 - circleMap 0 ρ θ‖ ^ (-q) ≤
      (2 * Real.pi * 2 ^ q + 2 * Real.pi * q / (q - 1)) * (1 - ρ) ^ (-(q - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hcont_lhs : ContinuousOn (fun θ : ℝ ↦ ‖1 - circleMap 0 ρ θ‖ ^ (-q))
      (Icc (-Real.pi) Real.pi) := by
    refine ((continuous_const.sub (continuous_circleMap 0 ρ)).norm.continuousOn).rpow_const
      fun θ _ ↦ Or.inl ?_
    have hn : ‖circleMap 0 ρ θ‖ = ρ := by
      rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hρ0.le, norm_exp_ofReal_mul_I, mul_one]
    have hge : 1 - ρ ≤ ‖1 - circleMap 0 ρ θ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (circleMap 0 ρ θ); rwa [norm_one, hn] at this
    exact (h1ρ.trans_le hge).ne'
  have hint_lhs : IntegrableOn (fun θ : ℝ ↦ ‖1 - circleMap 0 ρ θ‖ ^ (-q))
      (Ioo (-Real.pi) Real.pi) volume :=
    (hcont_lhs.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  by_cases hρ_half : ρ ≤ 1 / 2
  · have hpt : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        ‖1 - circleMap 0 ρ θ‖ ^ (-q) ≤ (2 : ℝ) ^ q * (1 - ρ) ^ (-(q - 1)) := fun θ _ ↦ by
      have hn : ‖circleMap 0 ρ θ‖ = ρ := by
        rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hρ0.le, norm_exp_ofReal_mul_I, mul_one]
      have hge : (1 / 2 : ℝ) ≤ ‖1 - circleMap 0 ρ θ‖ := by
        have := norm_sub_norm_le (1 : ℂ) (circleMap 0 ρ θ); rw [norm_one, hn] at this; linarith
      have h1 : ‖1 - circleMap 0 ρ θ‖ ^ (-q) ≤ (2 : ℝ) ^ q :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by linarith)).trans_eq
          (by rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv])
      have h3 : (1 : ℝ) ≤ (1 - ρ) ^ (-(q - 1)) := by
        rw [Real.rpow_neg h1ρ.le, one_le_inv₀ (Real.rpow_pos_of_pos h1ρ _)]
        exact Real.rpow_le_one h1ρ.le (by linarith) hq1.le
      exact h1.trans (le_mul_of_one_le_right (by positivity) h3)
    calc ∫ θ in Ioo (-Real.pi) Real.pi, ‖1 - circleMap 0 ρ θ‖ ^ (-q)
        ≤ ∫ _θ in Ioo (-Real.pi) Real.pi, (2 : ℝ) ^ q * (1 - ρ) ^ (-(q - 1)) :=
          setIntegral_mono_on hint_lhs (integrableOn_const (hs := by simp)) measurableSet_Ioo hpt
      _ = 2 * Real.pi * (2 : ℝ) ^ q * (1 - ρ) ^ (-(q - 1)) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]; ring
      _ ≤ (2 * Real.pi * 2 ^ q + 2 * Real.pi * q / (q - 1)) * (1 - ρ) ^ (-(q - 1)) :=
          mul_le_mul_of_nonneg_right
            (by linarith [show (0 : ℝ) ≤ 2 * Real.pi * q / (q - 1) by positivity])
            (Real.rpow_nonneg h1ρ.le _)
  · push Not at hρ_half
    let φ : ℝ → ℝ := fun θ ↦ (max (1 - ρ) (|θ| / Real.pi)) ^ (-q)
    have hcont_φ : ContinuousOn φ (Icc (-Real.pi) Real.pi) :=
      ((continuous_const.max (continuous_abs.div_const _)).continuousOn).rpow_const
        fun _ _ ↦ Or.inl (lt_of_lt_of_le h1ρ (le_max_left _ _)).ne'
    have hpt : ∀ θ ∈ Ioo (-Real.pi) Real.pi, ‖1 - circleMap 0 ρ θ‖ ^ (-q) ≤ φ θ :=
      fun θ ⟨hθ1, hθ2⟩ ↦ by
        have hsq := norm_one_sub_circleMap_sq_ge hρ0.le (abs_le.mpr ⟨hθ1.le, hθ2.le⟩)
        have hnn_term : 0 ≤ (4 * ρ / Real.pi ^ 2) * θ ^ 2 := by positivity
        have hmax_le : max (1 - ρ) (|θ| / Real.pi) ≤ ‖1 - circleMap 0 ρ θ‖ := by
          refine max_le ?_ ?_
          · have h1 : (1 - ρ) ^ 2 ≤ ‖1 - circleMap 0 ρ θ‖ ^ 2 := by linarith
            exact (abs_of_pos h1ρ).symm.trans_le
              ((sq_le_sq.mp h1).trans_eq (abs_of_nonneg (norm_nonneg _)))
          · have hc_sq : (|θ| / Real.pi) ^ 2 ≤ (4 * ρ / Real.pi ^ 2) * θ ^ 2 := by
              rw [div_pow, sq_abs, show θ ^ 2 / Real.pi ^ 2 = (1 / Real.pi ^ 2) * θ ^ 2 by ring]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) (sq_nonneg _)
            have h2 : (|θ| / Real.pi) ^ 2 ≤ ‖1 - circleMap 0 ρ θ‖ ^ 2 :=
              hc_sq.trans (by linarith [sq_nonneg (1 - ρ)])
            exact (abs_of_nonneg (by positivity)).symm.trans_le
              ((sq_le_sq.mp h2).trans_eq (abs_of_nonneg (norm_nonneg _)))
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le h1ρ (le_max_left _ _))
          hmax_le (by linarith)
    have hint_φ : IntegrableOn φ (Ioo (-Real.pi) Real.pi) volume :=
      (hcont_φ.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    let δ : ℝ := Real.pi * (1 - ρ)
    have hδ_pos : 0 < δ := mul_pos Real.pi_pos h1ρ
    have hδ_lt_pi : δ < Real.pi := by dsimp only [δ]; nlinarith [Real.pi_pos]
    have heven : ∫ θ in (-Real.pi)..Real.pi, φ θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, φ θ := by
      have hsymm : ∀ θ : ℝ, φ (-θ) = φ θ := fun θ ↦ by dsimp only [φ]; rw [abs_neg]
      have hi1 : IntervalIntegrable φ volume (-Real.pi) 0 :=
        (hcont_φ.mono (by rw [uIcc_of_le (by linarith [Real.pi_pos])]
                          exact Icc_subset_Icc_right Real.pi_pos.le)).intervalIntegrable
      have hi2 : IntervalIntegrable φ volume 0 Real.pi :=
        (hcont_φ.mono (by rw [uIcc_of_le Real.pi_pos.le]
                          exact Icc_subset_Icc_left (by linarith [Real.pi_pos]))).intervalIntegrable
      rw [(intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm]
      have hneg := intervalIntegral.integral_comp_neg φ (a := (0 : ℝ)) (b := Real.pi)
      simp only [neg_zero, hsymm] at hneg
      linarith
    have hsplit_δ : ∫ θ in (0 : ℝ)..Real.pi, φ θ =
        (∫ θ in (0 : ℝ)..δ, φ θ) + ∫ θ in δ..Real.pi, φ θ := by
      have hsub1 : uIcc 0 δ ⊆ Icc (-Real.pi) Real.pi := by
        rw [uIcc_of_le hδ_pos.le]; exact Icc_subset_Icc (by linarith [Real.pi_pos]) hδ_lt_pi.le
      have hsub2 : uIcc δ Real.pi ⊆ Icc (-Real.pi) Real.pi := by
        rw [uIcc_of_le hδ_lt_pi.le]
        exact Icc_subset_Icc (by linarith [Real.pi_pos, hδ_pos]) le_rfl
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont_φ.mono hsub1).intervalIntegrable (hcont_φ.mono hsub2).intervalIntegrable).symm
    have hint1 : ∫ θ in (0 : ℝ)..δ, φ θ = Real.pi * (1 - ρ) ^ (-(q - 1)) := by
      have hcongr : ∫ θ in (0 : ℝ)..δ, φ θ = ∫ _θ in (0 : ℝ)..δ, (1 - ρ) ^ (-q) := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le hδ_pos.le] at hθ
        dsimp only [φ]
        rw [abs_of_nonneg hθ.1, max_eq_left]
        rw [div_le_iff₀ Real.pi_pos, mul_comm]
        exact hθ.2
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp only [δ]
      rw [mul_assoc, show (1 - ρ) * (1 - ρ) ^ (-q) =
        (1 - ρ) ^ (1 : ℝ) * (1 - ρ) ^ (-q) by rw [Real.rpow_one], ← Real.rpow_add h1ρ]
      congr 2; ring
    have hint2 : ∫ θ in δ..Real.pi, φ θ ≤ (Real.pi / (q - 1)) * (1 - ρ) ^ (-(q - 1)) := by
      have hcongr : ∫ θ in δ..Real.pi, φ θ =
          Real.pi ^ q * ∫ θ in δ..Real.pi, θ ^ (-q) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le hδ_lt_pi.le] at hθ
        have hθ_pos : 0 < θ := hδ_pos.trans_le hθ.1
        dsimp only [φ]
        rw [abs_of_pos hθ_pos, max_eq_right, Real.div_rpow hθ_pos.le Real.pi_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le, neg_neg, mul_comm]
        rw [le_div_iff₀ Real.pi_pos, mul_comm]
        exact hθ.1
      have hftc : ∫ θ in δ..Real.pi, θ ^ (-q) =
          (Real.pi ^ (-q + 1) - δ ^ (-q + 1)) / (-q + 1) :=
        integral_rpow (Or.inr ⟨by linarith, notMem_uIcc_of_lt hδ_pos Real.pi_pos⟩)
      rw [hcongr, hftc, show -q + 1 = 1 - q by ring,
        show (Real.pi ^ (1 - q) - δ ^ (1 - q)) / (1 - q) =
          (δ ^ (1 - q) - Real.pi ^ (1 - q)) / (q - 1) by
          rw [← neg_div_neg_eq]; congr 1 <;> ring]
      have hle_div : Real.pi ^ q * ((δ ^ (1 - q) - Real.pi ^ (1 - q)) / (q - 1)) ≤
          Real.pi ^ q * (δ ^ (1 - q) / (q - 1)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg Real.pi_pos.le (1 - q)])
            hq1.le)
          (Real.rpow_nonneg Real.pi_pos.le q)
      refine hle_div.trans_eq ?_
      dsimp only [δ]
      rw [Real.mul_rpow Real.pi_pos.le h1ρ.le, mul_div_assoc', ← mul_assoc,
        ← Real.rpow_add Real.pi_pos, show q + (1 - q) = (1 : ℝ) by ring, Real.rpow_one,
        show (1 : ℝ) - q = -(q - 1) by ring, mul_div_right_comm]
    have hIoo_eq : ∫ θ in Ioo (-Real.pi) Real.pi, φ θ = ∫ θ in (-Real.pi)..Real.pi, φ θ := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    calc ∫ θ in Ioo (-Real.pi) Real.pi, ‖1 - circleMap 0 ρ θ‖ ^ (-q)
        ≤ ∫ θ in Ioo (-Real.pi) Real.pi, φ θ :=
          setIntegral_mono_on hint_lhs hint_φ measurableSet_Ioo hpt
      _ = 2 * ((∫ θ in (0 : ℝ)..δ, φ θ) + ∫ θ in δ..Real.pi, φ θ) := by
          rw [hIoo_eq, heven, hsplit_δ]
      _ ≤ 2 * (Real.pi * (1 - ρ) ^ (-(q - 1)) +
            (Real.pi / (q - 1)) * (1 - ρ) ^ (-(q - 1))) := by
          rw [hint1]; linarith
      _ = (2 * Real.pi + 2 * Real.pi / (q - 1)) * (1 - ρ) ^ (-(q - 1)) := by ring
      _ ≤ (2 * Real.pi * 2 ^ q + 2 * Real.pi * q / (q - 1)) * (1 - ρ) ^ (-(q - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1ρ.le _)
          have h2q : (1 : ℝ) ≤ 2 ^ q := Real.one_le_rpow (by norm_num) hq0.le
          have hq_ge : 2 * Real.pi / (q - 1) ≤ 2 * Real.pi * q / (q - 1) :=
            div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, hq]) hq1.le
          nlinarith [Real.pi_pos]

private lemma lintegral_radial_log_kernel_lt_top {β : ℝ} (hβ : 1 < β) :
    ∫⁻ ρ in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((1 - ρ)⁻¹ * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β)) < ∞ := by
  let h : ℝ → ℝ := fun ρ ↦ (1 - ρ)⁻¹ * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β)
  let H : ℝ → ℝ := fun ρ ↦ (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (1 - β) / (1 - β)
  have hβ1 : 1 - β < 0 := by linarith
  have hH_deriv : ∀ ρ ∈ Ioo (0 : ℝ) 1, HasDerivAt H (h ρ) ρ := fun ρ ⟨_, hρ1⟩ ↦ by
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hdiv_pos : 0 < 2 * Real.exp 1 / (1 - ρ) := div_pos (by positivity) h1ρ
    have hlog_ge1 : 1 ≤ Real.log (2 * Real.exp 1 / (1 - ρ)) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
        ((le_div_iff₀ h1ρ).mpr (by nlinarith [Real.exp_pos 1])))
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ρ :=
      (hasDerivAt_id' ρ).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.exp 1 / (1 - x))
        (2 * Real.exp 1 / (1 - ρ) ^ 2) ρ := by
      refine ((hasDerivAt_const ρ (2 * Real.exp 1)).div hd1 h1ρ.ne').congr_deriv ?_
      ring
    have hd3 : HasDerivAt (fun x : ℝ ↦ Real.log (2 * Real.exp 1 / (1 - x)))
        ((1 - ρ)⁻¹) ρ := by
      refine ((Real.hasDerivAt_log hdiv_pos.ne').comp ρ hd2).congr_deriv ?_
      field_simp [h1ρ.ne', (Real.exp_pos 1).ne']
    have hd4 : HasDerivAt
        (fun x : ℝ ↦ (Real.log (2 * Real.exp 1 / (1 - x))) ^ (1 - β))
        ((1 - β) * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β) * (1 - ρ)⁻¹) ρ := by
      refine ((Real.hasDerivAt_rpow_const (p := 1 - β)
        (Or.inl (zero_lt_one.trans_le hlog_ge1).ne')).comp ρ hd3).congr_deriv ?_
      rw [show (1 - β) - 1 = -β by ring]
    dsimp only [H, h]
    refine (hd4.div_const (1 - β)).congr_deriv ?_
    rw [mul_assoc, mul_div_cancel_left₀ _ hβ1.ne, mul_comm]
  have hbound : ∀ b ∈ Ioo (0 : ℝ) 1,
      ∫⁻ ρ in Ioo (0 : ℝ) b, ENNReal.ofReal (h ρ) ≤ ENNReal.ofReal (0 - H 0) :=
    fun b ⟨hb0, hb1⟩ ↦ by
      have hcont : ContinuousOn H (Icc (0 : ℝ) b) := fun ρ ⟨_, hρb⟩ ↦ by
        have h1ρ : 0 < 1 - ρ := by linarith
        have hdiv_pos : 0 < 2 * Real.exp 1 / (1 - ρ) := div_pos (by positivity) h1ρ
        have hlog_ge1 : 1 ≤ Real.log (2 * Real.exp 1 / (1 - ρ)) :=
          (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
            ((le_div_iff₀ h1ρ).mpr (by nlinarith [Real.exp_pos 1])))
        have hdiv_c : ContinuousAt (fun x : ℝ ↦ 2 * Real.exp 1 / (1 - x)) ρ :=
          continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1ρ.ne'
        have hlog_c : ContinuousAt (fun x : ℝ ↦ Real.log (2 * Real.exp 1 / (1 - x))) ρ :=
          ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hdiv_pos.ne') hdiv_c
        exact ((hlog_c.rpow_const (Or.inl (zero_lt_one.trans_le hlog_ge1).ne')).div_const
          (1 - β)).continuousWithinAt
      have hint_Ioc := intervalIntegral.integrableOn_deriv_of_nonneg hcont
        (fun ρ hρ ↦ hH_deriv ρ ⟨hρ.1, hρ.2.trans hb1⟩)
        (fun ρ ⟨_, hρb⟩ ↦ by
          have h1ρ : 0 < 1 - ρ := by linarith
          have hlog_ge1 : 1 ≤ Real.log (2 * Real.exp 1 / (1 - ρ)) :=
            (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
              ((le_div_iff₀ h1ρ).mpr (by nlinarith [Real.exp_pos 1])))
          exact mul_nonneg (inv_nonneg.mpr h1ρ.le)
            (Real.rpow_nonneg (zero_le_one.trans hlog_ge1) _))
      have hint_Ioo : IntegrableOn h (Ioo (0 : ℝ) b) volume :=
        hint_Ioc.mono_set Ioo_subset_Ioc_self
      have h_eq : ∫ ρ in Ioo (0 : ℝ) b, h ρ = H b - H 0 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb0.le]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb0.le hcont
          (fun ρ hρ ↦ hH_deriv ρ ⟨hρ.1, hρ.2.trans hb1⟩)
          (by rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hb0.le])
      have h_nn : ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) b)), 0 ≤ h ρ :=
        (ae_restrict_mem measurableSet_Ioo).mono fun ρ ⟨_, hρb⟩ ↦ by
          have h1ρ : 0 < 1 - ρ := by linarith
          have hlog_ge1 : 1 ≤ Real.log (2 * Real.exp 1 / (1 - ρ)) :=
            (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
              ((le_div_iff₀ h1ρ).mpr (by nlinarith [Real.exp_pos 1])))
          exact mul_nonneg (inv_nonneg.mpr h1ρ.le)
            (Real.rpow_nonneg (zero_le_one.trans hlog_ge1) _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioo h_nn, h_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hHb_le : H b ≤ 0 := by
        have h1b : 0 < 1 - b := sub_pos.mpr hb1
        have hlog_ge1 : 1 ≤ Real.log (2 * Real.exp 1 / (1 - b)) :=
          (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
            ((le_div_iff₀ h1b).mpr (by nlinarith [Real.exp_pos 1])))
        exact div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (zero_le_one.trans hlog_ge1) _)
          hβ1.le
      linarith
  let b_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, b_seq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp only [b_seq]
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hn).mpr (by linarith)
    exact ⟨by linarith, by linarith [div_pos zero_lt_one hn]⟩
  have hb_mono : Monotone b_seq := fun m n hmn ↦ by
    dsimp only [b_seq]
    exact sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 2)) 1
  let F : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioo (0 : ℝ) (b_seq n)).indicator (fun ρ ↦ ENNReal.ofReal (h ρ))
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦ by
    classical
    have hmeas_h : Measurable h := by
      refine ((measurable_const.sub measurable_id).inv).mul ?_
      exact ((measurable_const.div (measurable_const.sub measurable_id)).log).pow_const _
    exact hmeas_h.ennreal_ofReal.indicator measurableSet_Ioo
  have hF_mono : Monotone F := fun m n hmn ρ ↦ by
    by_cases hm : ρ ∈ Ioo (0 : ℝ) (b_seq m)
    · have hn : ρ ∈ Ioo (0 : ℝ) (b_seq n) := ⟨hm.1, hm.2.trans_le (hb_mono hmn)⟩
      simp only [F, indicator_of_mem hm, indicator_of_mem hn, le_rfl]
    · simp only [F, indicator_of_notMem hm, zero_le]
  have hiSup : (Ioo (0 : ℝ) 1).indicator (fun ρ ↦ ENNReal.ofReal (h ρ)) = ⨆ n : ℕ, F n := by
    ext ρ
    rw [iSup_apply]
    by_cases hρ : ρ ∈ Ioo (0 : ℝ) 1
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hρ.2)
      have hmemN : ρ ∈ Ioo (0 : ℝ) (b_seq N) := by
        refine ⟨hρ.1, ?_⟩
        dsimp only [b_seq]
        have hlt : 1 / ((N : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith [hlt.trans hN]
      rw [indicator_of_mem hρ]
      refine le_antisymm (le_iSup_of_le N (by simp only [F, indicator_of_mem hmemN, le_rfl]))
        (iSup_le fun n ↦ ?_)
      by_cases hn : ρ ∈ Ioo (0 : ℝ) (b_seq n)
      · simp only [F, indicator_of_mem hn, le_rfl]
      · simp only [F, indicator_of_notMem hn]
        exact bot_le
    · rw [indicator_of_notMem hρ]
      refine le_antisymm bot_le (iSup_le fun n ↦ ?_)
      have hnot : ρ ∉ Ioo (0 : ℝ) (b_seq n) := fun hmem ↦
        hρ ⟨hmem.1, hmem.2.trans (hb_mem n).2⟩
      simp only [F, indicator_of_notMem hnot, le_rfl]
  rw [← lintegral_indicator measurableSet_Ioo, hiSup]
  simp_rw [iSup_apply]
  rw [lintegral_iSup hF_meas hF_mono]
  have h_sup_le : ⨆ n : ℕ, ∫⁻ ρ, F n ρ ≤ ENNReal.ofReal (0 - H 0) := by
    refine iSup_le fun n ↦ ?_
    rw [lintegral_indicator measurableSet_Ioo]
    exact hbound (b_seq n) (hb_mem n)
  exact h_sup_le.trans_lt ENNReal.ofReal_lt_top

private lemma integrable_besov_log_test_kernel {p : ℝ} (hp : 1 < p) :
    Integrable (fun z : ℂ ↦
      (1 - ‖z‖ ^ 2) ^ (p - 2) *
        (‖1 - z‖ ^ (-p) * (Real.log (2 * Real.exp 1 / ‖1 - z‖)) ^ (-(p + 1) / 2)))
      Complex.diskAreaMeasure := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let δ : ℝ := (p - 1) / 2
  have hδ : 0 < δ := by positivity
  let β : ℝ := (p + 1) / 2
  have hβ : 1 < β := by dsimp only [β]; linarith
  let q : ℝ := p - δ
  have hq : 1 < q := by dsimp only [q, δ]; linarith
  let Φ : ℂ → ℝ := fun z ↦
    (1 - ‖z‖ ^ 2) ^ (p - 2) * (‖1 - z‖ ^ (-p) * (Real.log (2 * Real.exp 1 / ‖1 - z‖)) ^ (-β))
  have hΦ_eq : (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ (p - 2) *
      (‖1 - z‖ ^ (-p) * (Real.log (2 * Real.exp 1 / ‖1 - z‖)) ^ (-(p + 1) / 2))) = Φ := by
    ext z; dsimp only [Φ, β]; rw [neg_div]
  rw [hΦ_eq]
  have hΦ_cont : ContinuousOn Φ (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1z_pos : 0 < ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at this; linarith
    have h1z_le2 : ‖1 - z‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) z; rw [norm_one] at this; linarith
    have hlog_ge1 : 1 ≤ Real.log (2 * Real.exp 1 / ‖1 - z‖) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
        ((le_div_iff₀ h1z_pos).mpr (by nlinarith [Real.exp_pos 1])))
    refine ContinuousWithinAt.mul ?_ (ContinuousWithinAt.mul ?_ ?_)
    · exact ((continuous_const.sub (continuous_norm.pow 2)).continuousAt.rpow_const
        (Or.inl h1z2.ne')).continuousWithinAt
    · exact ((continuous_const.sub continuous_id).norm.continuousAt.rpow_const
        (Or.inl h1z_pos.ne')).continuousWithinAt
    · have hdiv_cont : ContinuousAt (fun w : ℂ ↦ 2 * Real.exp 1 / ‖1 - w‖) z :=
        continuousAt_const.div (continuous_const.sub continuous_id).norm.continuousAt h1z_pos.ne'
      have hlog_cont : ContinuousAt (fun w : ℂ ↦ Real.log (2 * Real.exp 1 / ‖1 - w‖)) z :=
        ContinuousAt.comp (g := Real.log)
          (Real.continuousAt_log (div_pos (by positivity) h1z_pos).ne') hdiv_cont
      exact (hlog_cont.rpow_const (Or.inl (by linarith))).continuousWithinAt
  refine ⟨Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn hΦ_cont, ?_⟩
  rw [HasFiniteIntegral]
  let G : ℂ → ℝ≥0∞ := fun z ↦ (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (Φ w)) z
  have hG_meas : Measurable G := by
    classical
    have hpw : G = fun z ↦ ENNReal.ofReal ((ball (0 : ℂ) 1).piecewise Φ 0 z) := by
      ext z; by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [G, hz]
    rw [hpw]
    exact (hΦ_cont.measurable_piecewise continuous_zero.continuousOn
      isOpen_ball.measurableSet).ennreal_ofReal
  have hlint_eq : ∫⁻ z, ‖Φ z‖ₑ ∂Complex.diskAreaMeasure = ∫⁻ z, G z ∂Complex.diskAreaMeasure := by
    refine lintegral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1z_pos : 0 < ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at this; linarith
    have h1z_le2 : ‖1 - z‖ ≤ 2 := by
      have := norm_sub_le (1 : ℂ) z; rw [norm_one] at this; linarith
    have hlog_ge1 : 1 ≤ Real.log (2 * Real.exp 1 / ‖1 - z‖) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
        ((le_div_iff₀ h1z_pos).mpr (by nlinarith [Real.exp_pos 1])))
    have hΦ_nn : 0 ≤ Φ z :=
      mul_nonneg (Real.rpow_nonneg h1z2.le _)
        (mul_nonneg (Real.rpow_nonneg h1z_pos.le _) (Real.rpow_nonneg (by linarith) _))
    dsimp only [G]
    rw [indicator_of_mem hz, Real.eNorm_of_nonneg hΦ_nn]
  rw [hlint_eq, Complex.lintegral_diskAreaMeasure_eq_polar G hG_meas]
  let C_wt : ℝ := max 1 (2 ^ (p - 2))
  let C_log : ℝ := (max 1 (Real.exp 1 / (δ / β))) ^ β
  let C_ang : ℝ := 2 * Real.pi * 2 ^ q + 2 * Real.pi * q / (q - 1)
  let C_tot : ℝ := C_wt * C_log * C_ang
  have hC_tot : 0 < C_tot := by
    have : 0 < C_wt := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have : 0 < C_log := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
    have : 0 < C_ang := by positivity
    positivity
  have hpolar_le : ∫⁻ ρ in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (circleMap 0 ρ θ) ≤
      ENNReal.ofReal C_tot * ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ)⁻¹ * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β)) := by
    have hmeas_rad : Measurable (fun ρ : ℝ ↦
        ENNReal.ofReal ((1 - ρ)⁻¹ * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β))) :=
      (((measurable_const.sub measurable_id).inv).mul
        (((measurable_const.div (measurable_const.sub measurable_id)).log).pow_const
          _)).ennreal_ofReal
    rw [← lintegral_const_mul _ hmeas_rad]
    refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun ρ ⟨hρ0, hρ1⟩ ↦ ?_)
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
    have h1ρ2_bound : (1 - ρ ^ 2) ^ (p - 2) ≤ C_wt * (1 - ρ) ^ (p - 2) := by
      rw [show 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) by ring, Real.mul_rpow (by linarith) h1ρ.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1ρ.le _)
      rcases le_or_gt (p - 2) 0 with hle | hgt
      · exact ((Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) hle).trans_eq
          (Real.one_rpow _)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (by linarith) (by linarith) hgt.le).trans (le_max_right _ _)
    have hlog_ρ_ge1 : 1 ≤ Real.log (2 * Real.exp 1 / (1 - ρ)) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
        ((le_div_iff₀ h1ρ).mpr (by nlinarith [Real.exp_pos 1])))
    let S_ρ : ℝ := C_wt * C_log * (1 - ρ) ^ (p - 2) *
      (1 - ρ) ^ (-δ) * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β)
    have hS_nn : 0 ≤ S_ρ := by
      have : 0 ≤ C_wt := le_trans zero_le_one (le_max_left _ _)
      have : 0 ≤ C_log := Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
      positivity
    have hθ_pt : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        G (circleMap 0 ρ θ) ≤ ENNReal.ofReal (S_ρ * ‖1 - circleMap 0 ρ θ‖ ^ (-q)) :=
      fun θ _ ↦ by
        have hn : ‖circleMap 0 ρ θ‖ = ρ := by
          rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hρ0.le, norm_exp_ofReal_mul_I,
            mul_one]
        have hmem : circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, hn]; exact hρ1
        let u : ℝ := ‖1 - circleMap 0 ρ θ‖
        have hu_ge : 1 - ρ ≤ u := by
          have := norm_sub_norm_le (1 : ℂ) (circleMap 0 ρ θ); rwa [norm_one, hn] at this
        have hu_le2 : u ≤ 2 := by
          have := norm_sub_le (1 : ℂ) (circleMap 0 ρ θ); rw [norm_one, hn] at this; linarith
        have hu_pos : 0 < u := h1ρ.trans_le hu_ge
        have h_up : u ^ (-p) = u ^ (-δ) * u ^ (-q) := by
          rw [← Real.rpow_add hu_pos]; congr 1; dsimp only [q]; ring
        have hlog_inv := inv_rpow_mul_log_rpow_le hδ (zero_lt_one.trans hβ) h1ρ hu_ge hu_le2
        have hlog_u_ge1 : 1 ≤ Real.log (2 * Real.exp 1 / u) :=
          (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
            ((le_div_iff₀ hu_pos).mpr (by nlinarith [Real.exp_pos 1])))
        dsimp only [G]
        rw [indicator_of_mem hmem]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [Φ, S_ρ]
        rw [hn, h_up]
        calc (1 - ρ ^ 2) ^ (p - 2) *
              ((u ^ (-δ) * u ^ (-q)) * (Real.log (2 * Real.exp 1 / u)) ^ (-β))
            = (1 - ρ ^ 2) ^ (p - 2) *
                ((u ^ (-δ) * (Real.log (2 * Real.exp 1 / u)) ^ (-β)) * u ^ (-q)) := by ring
          _ ≤ (C_wt * (1 - ρ) ^ (p - 2)) *
                ((C_log * ((1 - ρ) ^ (-δ) * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β))) *
                  u ^ (-q)) :=
              mul_le_mul h1ρ2_bound
                (mul_le_mul_of_nonneg_right hlog_inv (Real.rpow_nonneg hu_pos.le _))
                (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
                  (Real.rpow_nonneg (zero_le_one.trans hlog_u_ge1) _))
                  (Real.rpow_nonneg hu_pos.le _))
                (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
                  (Real.rpow_nonneg h1ρ.le _))
          _ = (C_wt * C_log * (1 - ρ) ^ (p - 2) * (1 - ρ) ^ (-δ) *
                (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β)) * u ^ (-q) := by ring
    have hθ_int_fun : IntegrableOn (fun θ : ℝ ↦ ‖1 - circleMap 0 ρ θ‖ ^ (-q))
        (Ioo (-Real.pi) Real.pi) volume := by
      have hcont_q : ContinuousOn (fun θ : ℝ ↦ ‖1 - circleMap 0 ρ θ‖ ^ (-q))
          (Icc (-Real.pi) Real.pi) :=
        ((continuous_const.sub (continuous_circleMap 0 ρ)).norm.continuousOn).rpow_const
          fun θ _ ↦ Or.inl (by
            have hn : ‖circleMap 0 ρ θ‖ = ρ := by
              rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hρ0.le,
                norm_exp_ofReal_mul_I, mul_one]
            have hge := norm_sub_norm_le (1 : ℂ) (circleMap 0 ρ θ)
            rw [norm_one, hn] at hge; exact (h1ρ.trans_le hge).ne')
      exact (hcont_q.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hθ_lint : ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (circleMap 0 ρ θ) ≤
        ENNReal.ofReal (S_ρ * C_ang * (1 - ρ) ^ (-(q - 1))) := by
      have hmeas_q : Measurable (fun θ : ℝ ↦ ENNReal.ofReal (‖1 - circleMap 0 ρ θ‖ ^ (-q))) :=
        (((continuous_const.sub (continuous_circleMap 0 ρ)).norm.measurable.pow_const
          _).ennreal_ofReal)
      calc ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (circleMap 0 ρ θ)
          ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal S_ρ * ENNReal.ofReal (‖1 - circleMap 0 ρ θ‖ ^ (-q)) :=
            setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun θ hθ ↦
              (hθ_pt θ hθ).trans_eq (ENNReal.ofReal_mul hS_nn))
        _ = ENNReal.ofReal S_ρ *
              ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖1 - circleMap 0 ρ θ‖ ^ (-q)) :=
            lintegral_const_mul _ hmeas_q
        _ = ENNReal.ofReal S_ρ *
              ENNReal.ofReal (∫ θ in Ioo (-Real.pi) Real.pi, ‖1 - circleMap 0 ρ θ‖ ^ (-q)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hθ_int_fun
              (Eventually.of_forall fun θ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        _ ≤ ENNReal.ofReal S_ρ * ENNReal.ofReal (C_ang * (1 - ρ) ^ (-(q - 1))) :=
            mul_le_mul_of_nonneg_left
              (ENNReal.ofReal_le_ofReal (setIntegral_circleMap_norm_one_sub_rpow_neg_le hq hρ0 hρ1))
              bot_le
        _ = ENNReal.ofReal (S_ρ * C_ang * (1 - ρ) ^ (-(q - 1))) := by
            rw [← ENNReal.ofReal_mul hS_nn]
            congr 1; dsimp only [S_ρ]; ring
    have hρ_alg : ρ * (S_ρ * C_ang * (1 - ρ) ^ (-(q - 1))) ≤
        C_tot * ((1 - ρ)⁻¹ * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β)) := by
      have hexp_pow : (1 - ρ) ^ (p - 2) * (1 - ρ) ^ (-δ) * (1 - ρ) ^ (-(q - 1)) =
          (1 - ρ)⁻¹ := by
        rw [← Real.rpow_add h1ρ, ← Real.rpow_add h1ρ, ← Real.rpow_neg_one]
        congr 1; dsimp only [q, δ]; ring
      have h_eq : S_ρ * C_ang * (1 - ρ) ^ (-(q - 1)) =
          C_tot * ((1 - ρ)⁻¹ * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β)) := by
        calc S_ρ * C_ang * (1 - ρ) ^ (-(q - 1))
            = (C_wt * C_log * C_ang) *
                (((1 - ρ) ^ (p - 2) * (1 - ρ) ^ (-δ) * (1 - ρ) ^ (-(q - 1))) *
                  (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β)) := by
                dsimp only [S_ρ]; ring
          _ = C_tot * ((1 - ρ)⁻¹ * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β)) := by
                rw [hexp_pow]
      rw [h_eq]
      exact mul_le_of_le_one_left (mul_nonneg hC_tot.le (mul_nonneg (inv_nonneg.mpr h1ρ.le)
        (Real.rpow_nonneg (zero_le_one.trans hlog_ρ_ge1) _))) hρ1.le
    calc ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (circleMap 0 ρ θ)
        ≤ ENNReal.ofReal ρ * ENNReal.ofReal (S_ρ * C_ang * (1 - ρ) ^ (-(q - 1))) :=
          mul_le_mul_of_nonneg_left hθ_lint bot_le
      _ = ENNReal.ofReal (ρ * (S_ρ * C_ang * (1 - ρ) ^ (-(q - 1)))) :=
          (ENNReal.ofReal_mul hρ0.le).symm
      _ ≤ ENNReal.ofReal (C_tot * ((1 - ρ)⁻¹ * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β))) :=
          ENNReal.ofReal_le_ofReal hρ_alg
      _ = ENNReal.ofReal C_tot *
            ENNReal.ofReal ((1 - ρ)⁻¹ * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β)) :=
          ENNReal.ofReal_mul hC_tot.le
  calc ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (circleMap 0 r θ)
      ≤ ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal C_tot *
          ∫⁻ ρ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - ρ)⁻¹ * (Real.log (2 * Real.exp 1 / (1 - ρ))) ^ (-β))) :=
        mul_le_mul_of_nonneg_left hpolar_le bot_le
    _ < ∞ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_radial_log_kernel_lt_top hβ))

private lemma diskAreaMeasure_measurePreserving_smul {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ℂ ↦ u * z) Complex.diskAreaMeasure Complex.diskAreaMeasure := by
  let L : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z ↦ u * z
      map_add' := fun x y ↦ mul_add u x y
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def, Complex.coe_algebraMap]
        ring
      invFun := fun z ↦ u⁻¹ * z
      left_inv := fun z ↦ by
        have hu0 : u ≠ 0 := by intro h; simp [h] at hu
        simp [hu0]
      right_inv := fun z ↦ by
        have hu0 : u ≠ 0 := by intro h; simp [h] at hu
        simp [hu0]
      norm_map' := fun z ↦ by
        change ‖u * z‖ = ‖z‖
        rw [norm_mul, hu, one_mul] }
  have hmp : MeasurePreserving L volume volume := LinearIsometryEquiv.measurePreserving L
  have hpre : L ⁻¹' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_preimage, mem_ball_zero_iff]
    change ‖u * z‖ < 1 ↔ ‖z‖ < 1
    rw [norm_mul, hu, one_mul]
  have hmp_ball : MeasurePreserving L (volume.restrict (ball (0 : ℂ) 1))
      (volume.restrict (ball (0 : ℂ) 1)) := by
    have h := hmp.restrict_preimage_emb L.toHomeomorph.measurableEmbedding (ball (0 : ℂ) 1)
    rwa [hpre] at h
  refine ⟨L.continuous.measurable, ?_⟩
  change Measure.map L Complex.diskAreaMeasure = Complex.diskAreaMeasure
  rw [Complex.diskAreaMeasure_def,
    Measure.map_smul (ENNReal.ofReal Real.pi⁻¹) L.continuous.measurable.aemeasurable,
    hmp_ball.map_eq]

private lemma integrable_besov_log_test_rotated {p : ℝ} (hp : 1 < p) {c : ℂ} (hc : ‖c‖ = 1) :
    Integrable (fun z : ℂ ↦
      (1 - ‖z‖ ^ 2) ^ (p - 2) *
        (‖1 - c⁻¹ * z‖ ^ (-p) *
          (Real.log (2 * Real.exp 1 / ‖1 - c⁻¹ * z‖)) ^ (-(p + 1) / 2)))
      Complex.diskAreaMeasure := by
  have hcinv : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
  have hmp := diskAreaMeasure_measurePreserving_smul hcinv
  have hint := hmp.integrable_comp_of_integrable (integrable_besov_log_test_kernel hp)
  refine hint.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [norm_mul, hcinv, one_mul]

private lemma deriv_taylorPolynomial_eval {f : ℂ → ℂ} (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
        Polynomial.C ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * Polynomial.X ^ n).derivative =
      ∑ m ∈ Finset.range N,
        Polynomial.C ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (deriv f) 0) * Polynomial.X ^ m := by
  rw [Polynomial.derivative_sum, Finset.sum_range_succ']
  simp only [Polynomial.derivative_C_mul_X_pow, Nat.cast_zero, map_zero, zero_mul, mul_zero,
    add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Nat.add_sub_cancel]
  congr 2
  rw [Nat.factorial_succ, Nat.cast_mul, ← iteratedDeriv_succ']
  push_cast
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp [hm]

private lemma exists_poly_approx_on_closedBall {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖g z - ∑ n ∈ Finset.range (N + 1),
          ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0) * z ^ n‖ ≤ ε ∧
      ‖deriv g z - ∑ m ∈ Finset.range N,
          ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (deriv g) 0) * z ^ m‖ ≤ ε := by
  let R' : ℝ := (1 + R) / 2
  have hR'_gt1 : 1 < R' := by dsimp only [R']; linarith
  have hR'_ltR : R' < R := by dsimp only [R']; linarith
  have hR'_pos : 0 < R' := zero_lt_one.trans hR'_gt1
  have hg' : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) R) :=
    DifferentiableOn.deriv hg isOpen_ball
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
    (hg.continuousOn.mono (closedBall_subset_ball hR'_ltR))
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
    (hg'.continuousOn.mono (closedBall_subset_ball hR'_ltR))
  let M : ℝ := max (max M₁ M₂) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM₁_sphere : ∀ w ∈ sphere (0 : ℂ) R', ‖g w‖ ≤ M := fun w hw ↦
    (hM₁ w (sphere_subset_closedBall hw)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM₂_sphere : ∀ w ∈ sphere (0 : ℂ) R', ‖deriv g w‖ ≤ M := fun w hw ↦
    (hM₂ w (sphere_subset_closedBall hw)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hg_diff_cl : DiffContOnCl ℂ g (ball (0 : ℂ) R') :=
    ⟨hg.mono (ball_subset_ball hR'_ltR.le),
      hg.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR'_ltR))⟩
  have hg'_diff_cl : DiffContOnCl ℂ (deriv g) (ball (0 : ℂ) R') :=
    ⟨hg'.mono (ball_subset_ball hR'_ltR.le),
      hg'.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR'_ltR))⟩
  let q : ℝ := R'⁻¹
  have hq0 : 0 ≤ q := inv_nonneg.mpr hR'_pos.le
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hR'_gt1
  have hcoeff₁ : ∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0‖ ≤ M * q ^ n := fun n ↦ by
    have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR'_pos hg_diff_cl
      hM₁_sphere
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_pow, ← div_eq_mul_inv]
    calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n g 0‖
        ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * M / R' ^ n) := by gcongr
      _ = M / R' ^ n := by field_simp [hfac.ne', (pow_pos hR'_pos n).ne']
  have hcoeff₂ : ∀ m : ℕ, ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m (deriv g) 0‖ ≤ M * q ^ m :=
    fun m ↦ by
      have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR'_pos hg'_diff_cl
        hM₂_sphere
      have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_pow, ← div_eq_mul_inv]
      calc (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m (deriv g) 0‖
          ≤ (m.factorial : ℝ)⁻¹ * (m.factorial * M / R' ^ m) := by gcongr
        _ = M / R' ^ m := by field_simp [hfac.ne', (pow_pos hR'_pos m).ne']
  have hgeom : Summable (fun n : ℕ ↦ M * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left M
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp (tendsto_sum_nat_add (fun n : ℕ ↦ M * q ^ n))
    ε hε).exists
  have htail_le : ∑' n : ℕ, M * q ^ (n + N) ≤ ε := by
    have hnn : 0 ≤ ∑' n : ℕ, M * q ^ (n + N) :=
      tsum_nonneg fun n ↦ mul_nonneg hM_nn (pow_nonneg hq0 _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hN
    exact hN.le
  refine ⟨N, fun z hz ↦ ?_⟩
  have hz_ball : z ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR)
  have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  constructor
  · have hsum := Complex.hasSum_taylorSeries_on_ball hg hz_ball
    have hsum' : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0) * z ^ n)
        (g z) := by
      refine hsum.congr_fun fun n ↦ ?_
      simp only [sub_zero, smul_eq_mul]; ring
    have hsub := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0) * z ^ n) (N + 1)).mpr hsum'
    have hterm_le : ∀ n : ℕ,
        ‖((n + (N + 1)).factorial : ℂ)⁻¹ * iteratedDeriv (n + (N + 1)) g 0 *
          z ^ (n + (N + 1))‖ ≤ M * q ^ (n + (N + 1)) := fun n ↦ by
      rw [norm_mul, norm_pow]
      calc ‖((n + (N + 1)).factorial : ℂ)⁻¹ * iteratedDeriv (n + (N + 1)) g 0‖ *
            ‖z‖ ^ (n + (N + 1))
          ≤ (M * q ^ (n + (N + 1))) * 1 :=
            mul_le_mul (hcoeff₁ (n + (N + 1))) (pow_le_one₀ (norm_nonneg z) hz_norm)
              (pow_nonneg (norm_nonneg z) _) (mul_nonneg hM_nn (pow_nonneg hq0 _))
        _ = M * q ^ (n + (N + 1)) := mul_one _
    have hsumm_norm : Summable (fun n : ℕ ↦
        ‖((n + (N + 1)).factorial : ℂ)⁻¹ * iteratedDeriv (n + (N + 1)) g 0 *
          z ^ (n + (N + 1))‖) :=
      ((summable_nat_add_iff (N + 1)).mpr hgeom).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    rw [← hsub.tsum_eq]
    have htsum_tail : ∑' n : ℕ, M * q ^ (n + (N + 1)) ≤ ∑' n : ℕ, M * q ^ (n + N) :=
      Summable.tsum_le_tsum (fun n ↦ by
        refine mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq0 hq1.le (by omega : n + N ≤ n + (N + 1))) hM_nn)
        ((summable_nat_add_iff (N + 1)).mpr hgeom) ((summable_nat_add_iff N).mpr hgeom)
    exact (norm_tsum_le_tsum_norm hsumm_norm).trans
      ((Summable.tsum_le_tsum hterm_le hsumm_norm ((summable_nat_add_iff (N + 1)).mpr hgeom)).trans
        (htsum_tail.trans htail_le))
  · have hsum := Complex.hasSum_taylorSeries_on_ball hg' hz_ball
    have hsum' : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (deriv g) 0) * z ^ m)
        (deriv g z) := by
      refine hsum.congr_fun fun m ↦ ?_
      simp only [sub_zero, smul_eq_mul]; ring
    have hsub := (hasSum_nat_add_iff' (f := fun m : ℕ ↦
      ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (deriv g) 0) * z ^ m) N).mpr hsum'
    have hterm_le : ∀ m : ℕ,
        ‖((m + N).factorial : ℂ)⁻¹ * iteratedDeriv (m + N) (deriv g) 0 * z ^ (m + N)‖ ≤
          M * q ^ (m + N) := fun m ↦ by
      rw [norm_mul, norm_pow]
      calc ‖((m + N).factorial : ℂ)⁻¹ * iteratedDeriv (m + N) (deriv g) 0‖ * ‖z‖ ^ (m + N)
          ≤ (M * q ^ (m + N)) * 1 :=
            mul_le_mul (hcoeff₂ (m + N)) (pow_le_one₀ (norm_nonneg z) hz_norm)
              (pow_nonneg (norm_nonneg z) _) (mul_nonneg hM_nn (pow_nonneg hq0 _))
        _ = M * q ^ (m + N) := mul_one _
    have hsumm_norm : Summable (fun m : ℕ ↦
        ‖((m + N).factorial : ℂ)⁻¹ * iteratedDeriv (m + N) (deriv g) 0 * z ^ (m + N)‖) :=
      ((summable_nat_add_iff N).mpr hgeom).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    rw [← hsub.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsumm_norm).trans
      ((Summable.tsum_le_tsum hterm_le hsumm_norm ((summable_nat_add_iff N).mpr hgeom)).trans
        htail_le)

/-- For $1 < p < \infty$ and any unimodular boundary point `c : ℂ` (`‖c‖ = 1`), there exist
polynomials `P : ℕ → Polynomial ℂ` and `M ≥ 0` such that `‖ofPolynomial p (P k)‖ ≤ M` for all
`k : ℕ`, while `‖(P k).eval c‖ → ∞` as `k → ∞`. -/
theorem exists_poly_seq_besov_norm_bdd_eval_unbounded {p : ℝ} [Fact (1 < p)] {c : ℂ}
    (hc : ‖c‖ = 1) :
    ∃ (P : ℕ → Polynomial ℂ) (M : ℝ), 0 ≤ M ∧
      (∀ k : ℕ, ‖ofPolynomial p (P k)‖ ≤ M) ∧
      Tendsto (fun k : ℕ ↦ ‖(P k).eval c‖) atTop atTop := by
  have hp : 1 < p := Fact.out
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have hcinv_norm : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
  let α : ℝ := (p - 1) / (2 * p)
  have hα_pos : 0 < α := by positivity
  have hα_lt_one : α < 1 := by dsimp only [α]; rw [div_lt_one (by positivity)]; linarith
  let f : ℂ → ℂ := fun z ↦
    (Complex.log (((4 * Real.exp 1 : ℝ) : ℂ) / (1 - c⁻¹ * z))) ^ (α : ℂ)
  let f' : ℂ → ℂ := fun z ↦
    (α : ℂ) * (Complex.log (((4 * Real.exp 1 : ℝ) : ℂ) / (1 - c⁻¹ * z))) ^ ((α - 1 : ℝ) : ℂ) *
      (c⁻¹ / (1 - c⁻¹ * z))
  have hf_hasDeriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (f' z) z := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hcw : ‖c⁻¹ * z‖ < 1 := by rw [norm_mul, hcinv_norm, one_mul]; exact hz1
    have h1cw_slit : 1 - c⁻¹ * z ∈ Complex.slitPlane := one_sub_mem_slitPlane hcw
    have h1cw_ne : 1 - c⁻¹ * z ≠ 0 := Complex.slitPlane_ne_zero h1cw_slit
    have hdiv_slit : ((4 * Real.exp 1 : ℝ) : ℂ) / (1 - c⁻¹ * z) ∈ Complex.slitPlane :=
      four_exp_div_one_sub_mem_slitPlane hcw
    have hlog_slit : Complex.log (((4 * Real.exp 1 : ℝ) : ℂ) / (1 - c⁻¹ * z)) ∈
        Complex.slitPlane := log_four_exp_div_one_sub_mem_slitPlane hcw
    have hd_sub : HasDerivAt (fun w : ℂ ↦ 1 - c⁻¹ * w) (-c⁻¹) z :=
      ((hasDerivAt_id' z).const_mul c⁻¹).const_sub (1 : ℂ) |>.congr_deriv (by ring)
    have hd_div : HasDerivAt (fun w : ℂ ↦ ((4 * Real.exp 1 : ℝ) : ℂ) / (1 - c⁻¹ * w))
        (((4 * Real.exp 1 : ℝ) : ℂ) * c⁻¹ / (1 - c⁻¹ * z) ^ 2) z := by
      refine ((hasDerivAt_const z ((4 * Real.exp 1 : ℝ) : ℂ)).div hd_sub h1cw_ne).congr_deriv ?_
      ring
    have hd_log : HasDerivAt
        (fun w : ℂ ↦ Complex.log (((4 * Real.exp 1 : ℝ) : ℂ) / (1 - c⁻¹ * w)))
        (c⁻¹ / (1 - c⁻¹ * z)) z := by
      refine (hd_div.clog hdiv_slit).congr_deriv ?_
      have h4e : ((4 * Real.exp 1 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : 0 < 4 * Real.exp 1).ne'
      field_simp [h1cw_ne, h4e]
    have hd_pow := hd_log.cpow_const (c := (α : ℂ)) hlog_slit
    refine hd_pow.congr_deriv ?_
    dsimp only [f']
    push_cast
    ring
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) := fun z hz ↦
    (hf_hasDeriv z hz).differentiableAt.differentiableWithinAt
  have hf_memLp : MemLp (deriv f) (ENNReal.ofReal p)
      (Complex.weightedDiskAreaMeasure (p - 2)) := by
    have hmeas : AEStronglyMeasurable (deriv f) (Complex.weightedDiskAreaMeasure (p - 2)) :=
      Complex.aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        (DifferentiableOn.deriv hf_diff isOpen_ball).continuousOn
    rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le,
      Complex.integrable_weightedDiskAreaMeasure_iff]
    refine ((integrable_besov_log_test_rotated hp hc).const_mul (α ^ p)).mono' ?_ ?_
    · exact Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn
        (((continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun z hz ↦
          Or.inl (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z] : 0 < 1 - ‖z‖ ^ 2).ne').mul
          ((DifferentiableOn.deriv hf_diff isOpen_ball).continuousOn.norm.rpow_const
            fun _ _ ↦ Or.inr hp0.le))
    · filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hcw : ‖c⁻¹ * z‖ < 1 := by rw [norm_mul, hcinv_norm, one_mul]; exact hz1
      have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have h1cw_pos : 0 < ‖1 - c⁻¹ * z‖ := by
        have := norm_sub_norm_le (1 : ℂ) (c⁻¹ * z); rw [norm_one] at this; linarith
      have hlog_ge1 : 1 ≤ Real.log (2 * Real.exp 1 / ‖1 - c⁻¹ * z‖) :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
          ((le_div_iff₀ h1cw_pos).mpr (by
            have := norm_sub_le (1 : ℂ) (c⁻¹ * z)
            rw [norm_one] at this
            nlinarith [Real.exp_pos 1])))
      have hlog_norm_ge : Real.log (2 * Real.exp 1 / ‖1 - c⁻¹ * z‖) ≤
          ‖Complex.log (((4 * Real.exp 1 : ℝ) : ℂ) / (1 - c⁻¹ * z))‖ := by
        have h1 : Real.log (2 * Real.exp 1 / ‖1 - c⁻¹ * z‖) ≤
            Real.log (4 * Real.exp 1 / ‖1 - c⁻¹ * z‖) :=
          Real.log_le_log (div_pos (by positivity) h1cw_pos)
            (div_le_div_of_nonneg_right (by linarith [Real.exp_pos 1]) h1cw_pos.le)
        exact h1.trans (norm_log_four_exp_div_one_sub_ge (c⁻¹ * z))
      have hderiv_norm : ‖deriv f z‖ ≤ α * ‖1 - c⁻¹ * z‖⁻¹ *
          (Real.log (2 * Real.exp 1 / ‖1 - c⁻¹ * z‖)) ^ (α - 1) := by
        rw [(hf_hasDeriv z hz).deriv]
        dsimp only [f']
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg hα_pos.le,
          norm_cpow_real_of_slitPlane (log_four_exp_div_one_sub_mem_slitPlane hcw) (α - 1),
          norm_div, hcinv_norm, one_div]
        have hrpow_le := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hlog_ge1)
          hlog_norm_ge (by linarith : α - 1 ≤ 0)
        calc α * ‖Complex.log (((4 * Real.exp 1 : ℝ) : ℂ) / (1 - c⁻¹ * z))‖ ^ (α - 1) *
              ‖1 - c⁻¹ * z‖⁻¹
            ≤ α * (Real.log (2 * Real.exp 1 / ‖1 - c⁻¹ * z‖)) ^ (α - 1) *
                ‖1 - c⁻¹ * z‖⁻¹ := by gcongr
          _ = α * ‖1 - c⁻¹ * z‖⁻¹ * (Real.log (2 * Real.exp 1 / ‖1 - c⁻¹ * z‖)) ^ (α - 1) := by
              ring
      have hrpow_norm : ‖deriv f z‖ ^ p ≤ α ^ p * (‖1 - c⁻¹ * z‖ ^ (-p) *
          (Real.log (2 * Real.exp 1 / ‖1 - c⁻¹ * z‖)) ^ (-(p + 1) / 2)) := by
        have h_est := Real.rpow_le_rpow (norm_nonneg _) hderiv_norm hp0.le
        rw [Real.mul_rpow (mul_nonneg hα_pos.le (inv_nonneg.mpr h1cw_pos.le))
          (Real.rpow_nonneg (zero_le_one.trans hlog_ge1) _),
          Real.mul_rpow hα_pos.le (inv_nonneg.mpr h1cw_pos.le),
          Real.inv_rpow h1cw_pos.le, ← Real.rpow_neg h1cw_pos.le,
          ← Real.rpow_mul (zero_le_one.trans hlog_ge1)] at h_est
        have hexp : (α - 1) * p = -(p + 1) / 2 := by
          dsimp only [α]; field_simp [hp0.ne']; ring
        rwa [hexp, mul_assoc] at h_est
      rw [smul_eq_mul, Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg h1z2.le _) (Real.rpow_nonneg (norm_nonneg _) _))]
      calc (1 - ‖z‖ ^ 2) ^ (p - 2) * ‖deriv f z‖ ^ p
          ≤ (1 - ‖z‖ ^ 2) ^ (p - 2) * (α ^ p * (‖1 - c⁻¹ * z‖ ^ (-p) *
              (Real.log (2 * Real.exp 1 / ‖1 - c⁻¹ * z‖)) ^ (-(p + 1) / 2))) :=
            mul_le_mul_of_nonneg_left hrpow_norm (Real.rpow_nonneg h1z2.le _)
        _ = α ^ p * ((1 - ‖z‖ ^ 2) ^ (p - 2) * (‖1 - c⁻¹ * z‖ ^ (-p) *
              (Real.log (2 * Real.exp 1 / ‖1 - c⁻¹ * z‖)) ^ (-(p + 1) / 2))) := by ring
  let F : AnalyticBesovSpace p := mkOfDifferentiableOn p f hf_diff hf_memLp
  let r_seq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_pos : ∀ k : ℕ, 0 < r_seq k := fun k ↦ by
    dsimp only [r_seq]
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlt1 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk).mpr (by linarith)
    linarith
  have hr_lt : ∀ k : ℕ, r_seq k < 1 := fun k ↦ by
    dsimp only [r_seq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  let ε₀ : ℝ := min 1 ((p - 1) ^ (1 / p))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos hp1 _)
  have hpoly_k : ∀ k : ℕ, ∃ P_k : Polynomial ℂ,
      ‖ofPolynomial p P_k‖ ≤ ‖F‖ + 1 ∧ ‖P_k.eval c - f ((r_seq k : ℂ) * c)‖ ≤ 1 := fun k ↦ by
    let r : ℝ := r_seq k
    have hr0 : 0 < r := hr_pos k
    have hr1 : r < 1 := hr_lt k
    let R : ℝ := r⁻¹
    have hR : 1 < R := one_lt_inv₀ hr0 |>.mpr hr1
    let g : ℂ → ℂ := fun z ↦ f ((r : ℂ) * z)
    have hg_maps : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball (0 : ℂ) R) (ball (0 : ℂ) 1) :=
      fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr0).trans_eq
          (mul_inv_cancel₀ hr0.ne')
    have hg_maps1 : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
        exact (mul_le_of_le_one_left (norm_nonneg z) hr1.le).trans_lt (mem_ball_zero_iff.mp hz)
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R) :=
      hf_diff.comp ((differentiableOn_const _).mul differentiableOn_id) hg_maps
    have hderiv_g : ∀ z ∈ ball (0 : ℂ) R, deriv g z = (r : ℂ) * deriv f ((r : ℂ) * z) :=
      fun z hz ↦ by
        have hdf := (hf_diff.differentiableAt (isOpen_ball.mem_nhds (hg_maps hz))).hasDerivAt
        have hcomp := hdf.comp z (by simpa using (hasDerivAt_id z).const_mul (r : ℂ))
        exact hcomp.deriv.trans (mul_comm _ _)
    obtain ⟨N, hN⟩ := exists_poly_approx_on_closedBall hR hg_diff hε₀
    let P_k : Polynomial ℂ := ∑ n ∈ Finset.range (N + 1),
      Polynomial.C ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0) * Polynomial.X ^ n
    have hP_eval : ∀ z : ℂ, P_k.eval z = ∑ n ∈ Finset.range (N + 1),
        ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0) * z ^ n := fun z ↦ by
      change (Polynomial.evalRingHom z) P_k = _
      dsimp only [P_k]
      rw [map_sum]
      simp
    have hP'_eval : ∀ z : ℂ, P_k.derivative.eval z = ∑ m ∈ Finset.range N,
        ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (deriv g) 0) * z ^ m := fun z ↦ by
      rw [deriv_taylorPolynomial_eval (f := g) N]
      change (Polynomial.evalRingHom z) _ = _
      rw [map_sum]
      simp
    let Fr : AnalyticBesovSpace p :=
      ofZeroDeriv (f 0) ((r : ℂ) • Complex.DiskWeightedBergmanSpace.radDil p (p - 2)
        r hr0.le hr1.le F.derivBergman)
    have hFr_norm : ‖Fr‖ ≤ ‖F‖ := by
      have h0 : Fr 0 = F 0 := by simp [Fr, F, mem_ball_self zero_lt_one]
      have hd : Fr.derivBergman = (r : ℂ) • Complex.DiskWeightedBergmanSpace.radDil p (p - 2)
          r hr0.le hr1.le F.derivBergman := by simp [Fr]
      rw [norm_eq_add_norm_derivBergman, norm_eq_add_norm_derivBergman, h0, hd, norm_smul,
        Complex.norm_of_nonneg hr0.le]
      have hrad := Complex.DiskWeightedBergmanSpace.norm_radDil_le r hr0.le hr1.le F.derivBergman
      have hmul : r * ‖Complex.DiskWeightedBergmanSpace.radDil p (p - 2) r hr0.le hr1.le
          F.derivBergman‖ ≤ ‖F.derivBergman‖ :=
        (mul_le_of_le_one_left (norm_nonneg _) hr1.le).trans hrad
      linarith
    have hdiff_norm : ‖ofPolynomial p P_k - Fr‖ ≤ 1 := by
      have h0_eq : (ofPolynomial p P_k - Fr) 0 = 0 := by
        have hP0 : P_k.eval 0 = g 0 := by
          rw [hP_eval 0, Finset.sum_range_succ']
          simp [g]
        simp [Fr, hP0, mem_ball_self zero_lt_one, g]
      have h_berg_le : ‖(ofPolynomial p P_k - Fr).derivBergman‖ ≤ 1 := by
        have h_pt : ∀ z ∈ ball (0 : ℂ) 1,
            ‖(ofPolynomial p P_k - Fr).derivBergman z‖ ≤ ε₀ := fun z hz ↦ by
          have hz_cl : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
          have hz_R : z ∈ ball (0 : ℂ) R :=
            mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans hR)
          have hFr_d : Fr.derivBergman z = deriv g z := by
            rw [derivBergman_ofZeroDeriv, Complex.DiskWeightedBergmanSpace.smul_apply,
              Complex.DiskWeightedBergmanSpace.radDil_apply_of_mem _ _ _ _ hz,
              F.derivBergman_apply_of_mem (hg_maps1 hz),
              show deriv F ((r : ℂ) * z) = deriv f ((r : ℂ) * z) from by
                refine Filter.EventuallyEq.deriv_eq ?_
                filter_upwards [isOpen_ball.mem_nhds (hg_maps1 hz)]
                  with w hw using mkOfDifferentiableOn_apply_of_mem p f hf_diff hf_memLp hw]
            exact (hderiv_g z hz_R).symm
          rw [derivBergman_sub, Complex.DiskWeightedBergmanSpace.sub_apply,
            derivBergman_ofPolynomial_apply P_k hz, hFr_d, hP'_eval z, norm_sub_rev]
          exact (hN z hz_cl).2
        have hle := Complex.DiskWeightedBergmanSpace.norm_le_of_forall_mem_ball_norm_le
          (p := p) (α := p - 2) hε₀.le h_pt
        have hrpow_id : ((p - 2 + 1) ^ (-(1 / p))) * (p - 1) ^ (1 / p) = 1 := by
          rw [show p - 2 + 1 = p - 1 by ring, ← Real.rpow_add hp1, neg_add_cancel, Real.rpow_zero]
        calc ‖(ofPolynomial p P_k - Fr).derivBergman‖
            ≤ (p - 2 + 1) ^ (-(1 / p)) * ε₀ := hle
          _ ≤ (p - 2 + 1) ^ (-(1 / p)) * (p - 1) ^ (1 / p) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg (by linarith) _)
          _ = 1 := hrpow_id
      rw [norm_eq_add_norm_derivBergman, h0_eq, norm_zero, zero_add]
      exact h_berg_le
    refine ⟨P_k, ?_, ?_⟩
    · calc ‖ofPolynomial p P_k‖ = ‖(ofPolynomial p P_k - Fr) + Fr‖ := by congr 1; abel
        _ ≤ ‖ofPolynomial p P_k - Fr‖ + ‖Fr‖ := norm_add_le _ _
        _ ≤ 1 + ‖F‖ := add_le_add hdiff_norm hFr_norm
        _ = ‖F‖ + 1 := add_comm _ _
    · rw [norm_sub_rev, hP_eval c]
      exact (hN c (mem_closedBall_zero_iff.mpr hc.le)).1.trans (min_le_left _ _)
  choose P hP_norm hP_eval using hpoly_k
  refine ⟨P, ‖F‖ + 1, by positivity, hP_norm, ?_⟩
  have hf_rad : Tendsto (fun k : ℕ ↦ ‖f ((r_seq k : ℂ) * c)‖) atTop atTop := by
    have h_eq : ∀ k : ℕ, ‖f ((r_seq k : ℂ) * c)‖ =
        (Real.log (4 * Real.exp 1 / (1 - r_seq k))) ^ α := fun k ↦ by
      have hk0 := hr_pos k
      have hk1 := hr_lt k
      have h1rk : 0 < 1 - r_seq k := sub_pos.mpr hk1
      have hcw_eq : c⁻¹ * ((r_seq k : ℂ) * c) = (r_seq k : ℂ) := by
        rw [← mul_assoc, mul_comm c⁻¹ _, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
      have hdiv_eq : ((4 * Real.exp 1 : ℝ) : ℂ) / (1 - (r_seq k : ℂ)) =
          ((4 * Real.exp 1 / (1 - r_seq k) : ℝ) : ℂ) := by push_cast; ring
      have hdiv_pos : 0 < 4 * Real.exp 1 / (1 - r_seq k) := div_pos (by positivity) h1rk
      have hlog_ge1 : 1 ≤ Real.log (4 * Real.exp 1 / (1 - r_seq k)) :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
          ((le_div_iff₀ h1rk).mpr (by nlinarith [Real.exp_pos 1])))
      dsimp only [f]
      rw [hcw_eq, hdiv_eq, ← Complex.ofReal_log hdiv_pos.le,
        ← Complex.ofReal_cpow (zero_le_one.trans hlog_ge1) α,
        Complex.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hlog_ge1) α)]
    simp_rw [h_eq]
    have hr_div : Tendsto (fun k : ℕ ↦ 4 * Real.exp 1 / (1 - r_seq k)) atTop atTop := by
      have h_sub : ∀ k : ℕ, 4 * Real.exp 1 / (1 - r_seq k) = 4 * Real.exp 1 * ((k : ℝ) + 2) :=
        fun k ↦ by
          dsimp only [r_seq]
          rw [sub_sub_cancel, div_eq_mul_inv, one_div, inv_inv]
      simp_rw [h_sub]
      exact Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (tendsto_rpow_atTop hα_pos).comp (Real.tendsto_log_atTop.comp hr_div)
  refine tendsto_atTop_mono (fun k ↦ ?_) (hf_rad.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have htri := norm_sub_norm_le (f ((r_seq k : ℂ) * c)) ((P k).eval c)
  rw [norm_sub_rev] at htri
  linarith [hP_eval k]

end BoundaryDivergence

end AnalyticBesovSpace

end Papers.arxiv_2512_05798
