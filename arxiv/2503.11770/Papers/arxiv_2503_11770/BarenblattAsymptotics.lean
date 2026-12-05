module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djalil Chafaï, Max Fathi, Nikita Simonov,
   "On the cutoff phenomenon for fast diffusion and porous medium equations", arXiv:2503.11770,
   https://arxiv.org/abs/2503.11770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2503_11770.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# High-Dimensional Stirling–Gamma Asymptotics for Barenblatt Profiles

High-dimensional ($d \to \infty$) Stirling and Euler Gamma asymptotics for the second moment and
$L^m$-mass power of full-space and compactly supported Barenblatt profiles from Sections 3 and 4
of Djalil Chafaï, Max Fathi, and Nikita Simonov, *On the cutoff phenomenon for fast diffusion and
porous medium equations* (`arXiv:2503.11770`), proved under standard Lean axioms.
-/

@[expose] public section

public noncomputable section

open Asymptotics Filter Real Topology

namespace Papers.arxiv_2503_11770

/-! ### Stirling's formula on $(0, \infty)$ and Euler Gamma asymptotics -/

/-- Explicit Stirling remainder bound on $(0, \infty)$:
$|\log \Gamma(x) - ((x - 1/2) \log x - x + \log(2\pi)/2)| \le 2 / x$ for all $x > 0$. -/
theorem abs_log_Gamma_sub_stirling_le {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2)| ≤
      2 / x := by
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (x : ℂ)) (δ := Real.pi / 2)
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos)
    (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; linarith [Real.pi_pos])
    (Complex.ofReal_ne_zero.mpr hx.ne')
  have hnorm : ‖(x : ℂ)‖ = x := by simp [Real.norm_of_nonneg hx.le]
  have hgam : ‖Complex.Gamma (x : ℂ)‖ = Real.Gamma x := by
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hx).le]
  rw [hnorm, hgam, Complex.ofReal_re, Complex.ofReal_im, Real.cos_pi_div_two] at hst
  simpa using hst

private theorem tendsto_log_div_atTop :
    Tendsto (fun z : ℝ ↦ Real.log z / z) atTop (𝓝 0) := by
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_rpow_div
  rw [Function.comp_def, Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [Real.log_rpow hz, one_div_mul_eq_div]

private theorem tendsto_mul_rpow_inv {s : ℝ} (hs : 0 < s) :
    Tendsto (fun z : ℝ ↦ (s * z) ^ (1 / z)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun z : ℝ ↦ Real.exp ((Real.log s + Real.log z) / z)) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    refine Real.continuous_exp.continuousAt.tendsto.comp ?_
    simpa [add_div] using (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_log_div_atTop
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [Real.rpow_def_of_pos (mul_pos hs hz), Real.log_mul hs.ne' hz.ne', div_eq_mul_inv, one_div]

private theorem tendsto_div_add_atTop (a b : ℝ) :
    Tendsto (fun d : ℕ ↦ a * (d : ℝ) / ((d : ℝ) + b)) atTop (𝓝 a) := by
  have h1 : Tendsto (fun d : ℕ ↦ a / (1 + b / (d : ℝ))) atTop (𝓝 (a / (1 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (by norm_num)
  rw [add_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]

private theorem rpow_sub_one_inv {x a b : ℝ} (hx : 0 < x) (hab : a + b = 1) :
    (x ^ a)⁻¹ = x ^ b / x := by
  have hpow : x ^ a * x ^ b = x := by rw [← Real.rpow_add hx, hab, Real.rpow_one]
  calc
    (x ^ a)⁻¹ = (x ^ a)⁻¹ * (x ^ a * x ^ b) / x := by rw [hpow, mul_div_cancel_right₀ _ hx.ne']
    _ = x ^ b / x := by
      field_simp [(Real.rpow_pos_of_pos hx a).ne', (Real.rpow_pos_of_pos hx b).ne', hx.ne']

/-- Stirling scaling limit $\Gamma(s z)^{1/z} / z^s \to (s / e)^s$ as $z \to +\infty$ for $s > 0$
(Section 3, line 448). -/
theorem tendsto_Gamma_mul_rpow_inv_div_rpow {s : ℝ} (hs : 0 < s) :
    Tendsto (fun z : ℝ ↦ (Real.Gamma (s * z)) ^ (1 / z) / z ^ s) atTop
      (𝓝 ((s / Real.exp 1) ^ s)) := by
  have herr : Tendsto (fun z : ℝ ↦
      (Real.log (Real.Gamma (s * z)) -
        ((s * z - 1 / 2) * Real.log (s * z) - s * z + Real.log (2 * Real.pi) / 2)) / z)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun z : ℝ ↦ 2 / (s * z ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hs)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hz]
    calc
      |Real.log (Real.Gamma (s * z)) -
          ((s * z - 1 / 2) * Real.log (s * z) - s * z + Real.log (2 * Real.pi) / 2)| / z ≤
          (2 / (s * z)) / z :=
        div_le_div_of_nonneg_right (abs_log_Gamma_sub_stirling_le (mul_pos hs hz)) hz.le
      _ = 2 / (s * z ^ 2) := by field_simp [hs.ne', hz.ne']
  have hlim_exp : Tendsto (fun z : ℝ ↦
      s * Real.log s - s +
        (Real.log (Real.Gamma (s * z)) -
          ((s * z - 1 / 2) * Real.log (s * z) - s * z + Real.log (2 * Real.pi) / 2)) / z -
        (1 / 2) * (Real.log s / z + Real.log z / z) +
        (Real.log (2 * Real.pi) / 2) / z) atTop (𝓝 (s * Real.log s - s)) := by
    have hlog_s : Tendsto (fun z : ℝ ↦ Real.log s / z) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hconst : Tendsto (fun z : ℝ ↦ (Real.log (2 * Real.pi) / 2) / z) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcomb := (((tendsto_const_nhds (x := s * Real.log s - s)).add herr).sub
      ((hlog_s.add tendsto_log_div_atTop).const_mul (1 / 2))).add hconst
    simpa only [add_zero, sub_zero, mul_zero] using hcomb
  have hcomp := Real.continuous_exp.continuousAt.tendsto.comp hlim_exp
  rw [show Real.exp (s * Real.log s - s) = (s / Real.exp 1) ^ s by
    rw [Real.rpow_def_of_pos (div_pos hs (Real.exp_pos 1)),
      Real.log_div hs.ne' (Real.exp_ne_zero 1), Real.log_exp]
    congr 1; ring] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hsz : 0 < s * z := mul_pos hs hz
  rw [Function.comp_apply, Real.rpow_def_of_pos (Real.Gamma_pos_of_pos hsz),
    Real.rpow_def_of_pos hz, ← Real.exp_sub]
  congr 1
  rw [Real.log_mul hs.ne' hz.ne', one_div]
  field_simp [hz.ne']
  ring

/-- Shifted Stirling scaling limit $\Gamma(1 + s z)^{1/z} / z^s \to (s / e)^s$ as $z \to +\infty$
for $s > 0$ (Section 4, line 630). -/
theorem tendsto_Gamma_add_one_mul_rpow_inv_div_rpow {s : ℝ} (hs : 0 < s) :
    Tendsto (fun z : ℝ ↦ (Real.Gamma (1 + s * z)) ^ (1 / z) / z ^ s) atTop
      (𝓝 ((s / Real.exp 1) ^ s)) := by
  have hprod := (tendsto_mul_rpow_inv hs).mul (tendsto_Gamma_mul_rpow_inv_div_rpow hs)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hsz : 0 < s * z := mul_pos hs hz
  rw [add_comm 1 (s * z), Real.Gamma_add_one hsz.ne',
    Real.mul_rpow hsz.le (Real.Gamma_pos_of_pos hsz).le, mul_div_assoc]

/-- Ratio asymptotic $\Gamma(x + t) / (\Gamma(x) x^t) \to 1$ as $x \to +\infty$ for fixed
$t \in \mathbb{R}$ (`\label{lem:fixed.m}`, line 657). -/
theorem tendsto_Gamma_add_div_Gamma_mul_rpow (t : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.Gamma (x + t) / (Real.Gamma x * x ^ t)) atTop (𝓝 1) := by
  have herr1 : Tendsto (fun x : ℝ ↦
      Real.log (Real.Gamma (x + t)) -
        ((x + t - 1 / 2) * Real.log (x + t) - (x + t) + Real.log (2 * Real.pi) / 2))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ 2 / (x + t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop (-t)] with x hx
    exact abs_log_Gamma_sub_stirling_le (neg_lt_iff_pos_add.mp hx)
  have herr2 : Tendsto (fun x : ℝ ↦
      Real.log (Real.Gamma x) -
        ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ 2 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact abs_log_Gamma_sub_stirling_le hx
  have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log (1 + t / x)) atTop (𝓝 0) := by
    rw [← Real.log_one]
    refine (Real.continuousAt_log one_ne_zero).tendsto.comp ?_
    have h : Tendsto (fun x : ℝ ↦ (1 : ℝ) + t / x) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rwa [add_zero] at h
  have hmain : Tendsto (fun x : ℝ ↦
      (x * Real.log (1 + t / x) - t) + (t - 1 / 2) * Real.log (1 + t / x) +
        (Real.log (Real.Gamma (x + t)) -
          ((x + t - 1 / 2) * Real.log (x + t) - (x + t) + Real.log (2 * Real.pi) / 2)) -
        (Real.log (Real.Gamma x) -
          ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2))) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_mul_log_one_add_div_atTop t).sub_const t).add
      (hlog_ratio.const_mul (t - 1 / 2))
    simpa only [sub_self, mul_zero, add_zero, sub_zero] using (h1.add herr1).sub herr2
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hmain
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-t))] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxt : 0 < x + t := neg_lt_iff_pos_add.mp (lt_of_le_of_lt (le_max_right _ _) hx)
  have h1t : 0 < 1 + t / x := by
    rw [show 1 + t / x = (x + t) / x by field_simp [hx0.ne']]; exact div_pos hxt hx0
  have hlog_add : Real.log (x + t) = Real.log x + Real.log (1 + t / x) := by
    rw [← Real.log_mul hx0.ne' h1t.ne']; congr 1; field_simp [hx0.ne']
  dsimp only [Function.comp_apply]
  rw [show (x * Real.log (1 + t / x) - t) + (t - 1 / 2) * Real.log (1 + t / x) +
        (Real.log (Real.Gamma (x + t)) -
          ((x + t - 1 / 2) * Real.log (x + t) - (x + t) + Real.log (2 * Real.pi) / 2)) -
        (Real.log (Real.Gamma x) -
          ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2)) =
      Real.log (Real.Gamma (x + t)) - (Real.log (Real.Gamma x) + t * Real.log x) by
      rw [hlog_add]; ring,
    Real.exp_sub, Real.exp_add, Real.exp_log (Real.Gamma_pos_of_pos hxt),
    Real.exp_log (Real.Gamma_pos_of_pos hx0), Real.rpow_def_of_pos hx0, mul_comm t]

/-! ### Fast diffusion closed-form moments and $d \to \infty$ asymptotics (`\label{le:Bm<1}`) -/

/-- Closed-form second moment $M_2 = \int_{\mathbb{R}^d} |x|^2 B(x)\,\mathrm{d}x$ of the full-space
Barenblatt profile along constant $\alpha > 1/2$ (`\eqref{eq:Momentsfast}`). -/
def fdeSecondMomentFormula (d : ℕ) (α : ℝ) : ℝ :=
  (Real.pi ^ (2 * α - 1) / (((2 * α - 1) / (2 * (α * ((d : ℝ) - 2) + 1))) ^ (2 * α))) *
    (Real.Gamma ((d : ℝ) / (2 * (2 * α - 1))) /
      Real.Gamma ((d : ℝ) * α / (2 * α - 1))) ^ (2 * (2 * α - 1) / (d : ℝ)) *
    ((d : ℝ) * (2 * α - 1) / ((d : ℝ) + 2 - 4 * α))

theorem fdeSecondMomentFormula_def (d : ℕ) (α : ℝ) :
    fdeSecondMomentFormula d α =
      (Real.pi ^ (2 * α - 1) / (((2 * α - 1) / (2 * (α * ((d : ℝ) - 2) + 1))) ^ (2 * α))) *
        (Real.Gamma ((d : ℝ) / (2 * (2 * α - 1))) /
          Real.Gamma ((d : ℝ) * α / (2 * α - 1))) ^ (2 * (2 * α - 1) / (d : ℝ)) *
        ((d : ℝ) * (2 * α - 1) / ((d : ℝ) + 2 - 4 * α)) := rfl

/-- Closed-form $L^m$-mass power $N_m = \int_{\mathbb{R}^d} B(x)^m\,\mathrm{d}x$ of the full-space
Barenblatt profile along constant $\alpha > 1/2$ (`\eqref{eq:Bmnorm}`). -/
def fdeMassPowFormula (d : ℕ) (α : ℝ) : ℝ :=
  (Real.pi / ((2 * α - 1) / (2 * (α * ((d : ℝ) - 2) + 1)))) ^ (2 * α - 1) *
    (Real.Gamma ((d : ℝ) / (2 * (2 * α - 1))) /
      Real.Gamma ((d : ℝ) * α / (2 * α - 1))) ^ (2 * (2 * α - 1) / (d : ℝ)) *
    ((2 * α * ((d : ℝ) - 2) + 2) / ((d : ℝ) + 2 - 4 * α))

theorem fdeMassPowFormula_def (d : ℕ) (α : ℝ) :
    fdeMassPowFormula d α =
      (Real.pi / ((2 * α - 1) / (2 * (α * ((d : ℝ) - 2) + 1)))) ^ (2 * α - 1) *
        (Real.Gamma ((d : ℝ) / (2 * (2 * α - 1))) /
          Real.Gamma ((d : ℝ) * α / (2 * α - 1))) ^ (2 * (2 * α - 1) / (d : ℝ)) *
        ((2 * α * ((d : ℝ) - 2) + 2) / ((d : ℝ) + 2 - 4 * α)) := rfl

private theorem rpow_two_mul_alpha {x α : ℝ} (hx : 0 < x) :
    x ^ (2 * α) = x ^ (2 * α - 1) * x := by
  calc
    x ^ (2 * α) = x ^ ((2 * α - 1) + 1) := by congr 1; ring
    _ = x ^ (2 * α - 1) * x := by rw [Real.rpow_add hx, Real.rpow_one]

private theorem fdeSecondMomentFormula_eq_dim_mul_fdeMassPowFormula {d : ℕ} {α : ℝ}
    (hα : 1 / 2 < α) (hd : 2 ≤ d) :
    fdeSecondMomentFormula d α = (d : ℝ) * fdeMassPowFormula d α := by
  have hα0 : 0 < α := by linarith
  have hβ : 0 < 2 * α - 1 := by linarith
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < α * ((d : ℝ) - 2) + 1 := by nlinarith
  set b := (2 * α - 1) / (2 * (α * ((d : ℝ) - 2) + 1))
  have hb : 0 < b := div_pos hβ (by positivity)
  rw [fdeSecondMomentFormula_def, fdeMassPowFormula_def]
  change (Real.pi ^ (2 * α - 1) / b ^ (2 * α)) * _ * _ =
    (d : ℝ) * ((Real.pi / b) ^ (2 * α - 1) * _ * _)
  rw [Real.div_rpow Real.pi_pos.le hb.le, rpow_two_mul_alpha hb,
    show 2 * α * ((d : ℝ) - 2) + 2 = (2 * α - 1) / b by
      dsimp only [b]; field_simp [hden_pos.ne', hβ.ne']]
  field_simp [hb.ne', (Real.rpow_pos_of_pos hb (2 * α - 1)).ne']

private theorem tendsto_b_scale_rpow {α β : ℝ} (hα0 : 0 < α) (hβ : 0 < β) :
    Tendsto (fun d : ℕ ↦ (2 * (α * ((d : ℝ) - 2) + 1) / (β * (d : ℝ))) ^ (2 * α))
      atTop (𝓝 ((2 * α / β) ^ (2 * α))) := by
  have hdiv := (((tendsto_div_add_atTop (1 : ℝ) ((1 - 2 * α) / α)).inv₀ one_ne_zero).mul_const
    (2 * α / β)).rpow_const (p := 2 * α) (Or.inl (by rw [inv_one, one_mul]; positivity))
  rw [inv_one, one_mul] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with d hd
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnum : 0 < (d : ℝ) * α + (1 - 2 * α) := by nlinarith
  congr 1
  rw [inv_div, show (d : ℝ) + (1 - 2 * α) / α = ((d : ℝ) * α + (1 - 2 * α)) / α by
    field_simp [hα0.ne']]
  field_simp [hα0.ne', hβ.ne', hd0.ne']
  ring

/-- High-dimensional second-moment asymptotic `\eqref{eq:M2sim}` (left):
$M_2 / d \to (2\pi e)^{2\alpha - 1}$ as $d \to \infty$ for fixed $\alpha > 1/2$. -/
theorem tendsto_fdeSecondMomentFormula_div_dim {α : ℝ} (hα : 1 / 2 < α) :
    Tendsto (fun d : ℕ ↦ fdeSecondMomentFormula d α / (d : ℝ)) atTop
      (𝓝 ((2 * Real.pi * Real.exp 1) ^ (2 * α - 1))) := by
  have hα0 : 0 < α := by linarith
  have hβ : 0 < 2 * α - 1 := by linarith
  set β := 2 * α - 1
  have hz_tendsto : Tendsto (fun d : ℕ ↦ (d : ℝ) / (2 * β)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  have hgam_comb : Tendsto (fun d : ℕ ↦
      (d : ℝ) ^ β *
        (Real.Gamma ((d : ℝ) / (2 * β)) / Real.Gamma ((d : ℝ) * α / β)) ^ (2 * β / (d : ℝ)))
      atTop (𝓝 ((2 * β) ^ β * ((1 / Real.exp 1) ^ (1 : ℝ) / (2 * α / Real.exp 1) ^ (2 * α)))) := by
    have hq := (((tendsto_Gamma_mul_rpow_inv_div_rpow zero_lt_one).comp hz_tendsto).div
      ((tendsto_Gamma_mul_rpow_inv_div_rpow (by positivity : 0 < 2 * α)).comp hz_tendsto)
      (Real.rpow_pos_of_pos (div_pos (by positivity) (Real.exp_pos 1)) (2 * α)).ne').const_mul
      ((2 * β) ^ β)
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    set z := (d : ℝ) / (2 * β)
    have hz0 : 0 < z := div_pos hd0 (by positivity)
    simp only [Pi.div_apply, Function.comp_apply, one_mul]
    rw [show 1 / z = 2 * β / (d : ℝ) by dsimp only [z]; field_simp [hd0.ne', hβ.ne'],
      show 2 * α * z = (d : ℝ) * α / β by dsimp only [z]; field_simp [hd0.ne', hβ.ne'],
      Real.div_rpow (Real.Gamma_pos_of_pos (div_pos hd0 (by positivity))).le
        (Real.Gamma_pos_of_pos (div_pos (mul_pos hd0 hα0) hβ)).le,
      Real.rpow_one, rpow_two_mul_alpha hz0, show (2 * α - 1 : ℝ) = β from rfl,
      show (d : ℝ) = 2 * β * z by dsimp only [z]; field_simp [hβ.ne'],
      Real.mul_rpow (by positivity) hz0.le]
    field_simp [hz0.ne', (Real.rpow_pos_of_pos hz0 β).ne',
      (Real.Gamma_pos_of_pos (div_pos (mul_pos hd0 hα0) hβ)).ne']
  have hall := ((tendsto_const_nhds (x := Real.pi ^ β)).mul
    (tendsto_b_scale_rpow hα0 hβ)).mul (hgam_comb.mul (tendsto_div_add_atTop β (2 - 4 * α)))
  rw [show Real.pi ^ β * (2 * α / β) ^ (2 * α) *
      ((2 * β) ^ β * ((1 / Real.exp 1) ^ (1 : ℝ) / (2 * α / Real.exp 1) ^ (2 * α)) * β) =
      (2 * Real.pi * Real.exp 1) ^ (2 * α - 1) by
    rw [show (2 * α - 1 : ℝ) = β from rfl,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (Real.exp_pos 1).le,
      Real.mul_rpow two_pos.le Real.pi_pos.le, Real.rpow_one,
      Real.div_rpow (by positivity) hβ.le, Real.div_rpow (by positivity) (Real.exp_pos 1).le,
      Real.mul_rpow two_pos.le hβ.le, rpow_two_mul_alpha hβ, rpow_two_mul_alpha (Real.exp_pos 1),
      show (2 * α - 1 : ℝ) = β from rfl]
    field_simp [hβ.ne', Real.exp_ne_zero 1, (Real.rpow_pos_of_pos hβ β).ne',
      (Real.rpow_pos_of_pos (by positivity : 0 < 2 * α) (2 * α)).ne',
      (Real.rpow_pos_of_pos (Real.exp_pos 1) β).ne']] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (4 * α) + 2)] with d hd
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < α * ((d : ℝ) - 2) + 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
    nlinarith
  rw [fdeSecondMomentFormula_def]
  change _ = (Real.pi ^ β / ((β / (2 * (α * ((d : ℝ) - 2) + 1))) ^ (2 * α))) *
      (Real.Gamma ((d : ℝ) / (2 * β)) / Real.Gamma ((d : ℝ) * α / β)) ^ (2 * β / (d : ℝ)) *
      ((d : ℝ) * β / ((d : ℝ) + 2 - 4 * α)) / (d : ℝ)
  rw [Real.div_rpow hβ.le (by positivity),
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hβ.le hd0.le,
    rpow_two_mul_alpha hd0, show (2 * α - 1 : ℝ) = β from rfl,
    show (d : ℝ) + 2 - 4 * α = (d : ℝ) + (2 - 4 * α) by ring]
  field_simp [hd0.ne', hβ.ne', (Real.rpow_pos_of_pos hd0 β).ne',
    (Real.rpow_pos_of_pos hβ (2 * α)).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < 2 * (α * ((d : ℝ) - 2) + 1)) (2 * α)).ne']

/-- High-dimensional $L^m$-mass power asymptotic `\eqref{eq:M2sim}` (right):
$N_m \to (2\pi e)^{2\alpha - 1}$ as $d \to \infty$ for fixed $\alpha > 1/2$. -/
theorem tendsto_fdeMassPowFormula {α : ℝ} (hα : 1 / 2 < α) :
    Tendsto (fun d : ℕ ↦ fdeMassPowFormula d α) atTop
      (𝓝 ((2 * Real.pi * Real.exp 1) ^ (2 * α - 1))) := by
  refine (tendsto_fdeSecondMomentFormula_div_dim hα).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  rw [fdeSecondMomentFormula_eq_dim_mul_fdeMassPowFormula hα hd,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Boundedness of the difference $M_2 - d N_m = O_{d \to \infty}(1)$ (`\eqref{difference-fde}`). -/
theorem isBigO_fdeSecondMomentFormula_sub_dim_mul {α : ℝ} (hα : 1 / 2 < α) :
    (fun d : ℕ ↦ fdeSecondMomentFormula d α - (d : ℝ) * fdeMassPowFormula d α) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine (isBigO_zero (fun _ : ℕ ↦ (1 : ℝ)) atTop).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with d hd
  rw [fdeSecondMomentFormula_eq_dim_mul_fdeMassPowFormula hα hd, sub_self]

/-! ### Porous medium fixed-$\alpha$ closed-form moments and asymptotics (`\label{le:Bm>1}`) -/

/-- Closed-form second moment $M_2 = \int_{\mathbb{R}^d} |x|^2 B(x)\,\mathrm{d}x$ of the compactly
supported Barenblatt profile along constant $0 < \alpha < 1/2$ (`\eqref{m2-pme}`). -/
def pmeSecondMomentFormula (d : ℕ) (α : ℝ) : ℝ :=
  Real.pi ^ (-(1 - 2 * α)) *
    (((1 - 2 * α) / (2 * (α * ((d : ℝ) - 2) + 1))) ^ (-2 * α)) *
    (Real.Gamma (1 + (d : ℝ) / (2 * (1 - 2 * α))) /
      Real.Gamma (1 + (d : ℝ) * α / (1 - 2 * α))) ^ (2 * (1 - 2 * α) / (d : ℝ)) *
    ((1 - 2 * α) * (d : ℝ) / ((d : ℝ) + 2 * (1 - 2 * α)))

theorem pmeSecondMomentFormula_def (d : ℕ) (α : ℝ) :
    pmeSecondMomentFormula d α =
      Real.pi ^ (-(1 - 2 * α)) *
        (((1 - 2 * α) / (2 * (α * ((d : ℝ) - 2) + 1))) ^ (-2 * α)) *
        (Real.Gamma (1 + (d : ℝ) / (2 * (1 - 2 * α))) /
          Real.Gamma (1 + (d : ℝ) * α / (1 - 2 * α))) ^ (2 * (1 - 2 * α) / (d : ℝ)) *
        ((1 - 2 * α) * (d : ℝ) / ((d : ℝ) + 2 * (1 - 2 * α))) := rfl

/-- Closed-form $L^m$-mass power $N_m = \int_{\mathbb{R}^d} B(x)^m\,\mathrm{d}x$ of the compactly
supported Barenblatt profile along constant $0 < \alpha < 1/2$ (`\eqref{nm-pme}`). -/
def pmeMassPowFormula (d : ℕ) (α : ℝ) : ℝ :=
  (((1 - 2 * α) / (2 * (α * ((d : ℝ) - 2) + 1))) / Real.pi) ^ (1 - 2 * α) *
    (Real.Gamma (1 + (d : ℝ) / (2 * (1 - 2 * α))) /
      Real.Gamma (1 + (d : ℝ) * α / (1 - 2 * α))) ^ (2 * (1 - 2 * α) / (d : ℝ)) *
    ((2 * (d : ℝ) * α + 2 * (1 - 2 * α)) / ((d : ℝ) + 2 * (1 - 2 * α)))

theorem pmeMassPowFormula_def (d : ℕ) (α : ℝ) :
    pmeMassPowFormula d α =
      (((1 - 2 * α) / (2 * (α * ((d : ℝ) - 2) + 1))) / Real.pi) ^ (1 - 2 * α) *
        (Real.Gamma (1 + (d : ℝ) / (2 * (1 - 2 * α))) /
          Real.Gamma (1 + (d : ℝ) * α / (1 - 2 * α))) ^ (2 * (1 - 2 * α) / (d : ℝ)) *
        ((2 * (d : ℝ) * α + 2 * (1 - 2 * α)) / ((d : ℝ) + 2 * (1 - 2 * α))) := rfl

private theorem pmeSecondMomentFormula_eq_dim_mul_pmeMassPowFormula {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα : α < 1 / 2) (hd : 2 ≤ d) :
    pmeSecondMomentFormula d α = (d : ℝ) * pmeMassPowFormula d α := by
  have hβ : 0 < 1 - 2 * α := by linarith
  set β := 1 - 2 * α
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < α * ((d : ℝ) - 2) + 1 := by nlinarith
  set b := β / (2 * (α * ((d : ℝ) - 2) + 1))
  have hb : 0 < b := div_pos hβ (by positivity)
  rw [pmeSecondMomentFormula_def, pmeMassPowFormula_def]
  change Real.pi ^ (-β) * (b ^ (-2 * α)) * _ * _ = (d : ℝ) * ((b / Real.pi) ^ β * _ * _)
  rw [Real.div_rpow hb.le Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le,
    neg_mul, Real.rpow_neg hb.le,
    rpow_sub_one_inv hb (show 2 * α + β = 1 by dsimp only [β]; ring),
    show 2 * (d : ℝ) * α + 2 * β = β / b by
      dsimp only [b]; field_simp [hden_pos.ne', hβ.ne']; dsimp only [β]; ring]
  field_simp [hb.ne', (Real.rpow_pos_of_pos Real.pi_pos β).ne']
  ring

/-- High-dimensional second-moment asymptotic `\eqref{limit-alpha-constant-pme}` (left):
$M_2 / d \to 1 / (2\pi e)^{1 - 2\alpha}$ as $d \to \infty$ for fixed $0 < \alpha < 1/2$. -/
theorem tendsto_pmeSecondMomentFormula_div_dim {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) :
    Tendsto (fun d : ℕ ↦ pmeSecondMomentFormula d α / (d : ℝ)) atTop
      (𝓝 (1 / (2 * Real.pi * Real.exp 1) ^ (1 - 2 * α))) := by
  have hβ : 0 < 1 - 2 * α := by linarith
  set β := 1 - 2 * α
  have hz_tendsto : Tendsto (fun d : ℕ ↦ (d : ℝ) / (2 * β)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  have hgam_comb : Tendsto (fun d : ℕ ↦
      (d : ℝ) ^ (-β) *
        (Real.Gamma (1 + (d : ℝ) / (2 * β)) / Real.Gamma (1 + (d : ℝ) * α / β)) ^
          (2 * β / (d : ℝ)))
      atTop
      (𝓝 ((2 * β) ^ (-β) * ((1 / Real.exp 1) ^ (1 : ℝ) / (2 * α / Real.exp 1) ^ (2 * α)))) := by
    have hq := (((tendsto_Gamma_add_one_mul_rpow_inv_div_rpow zero_lt_one).comp hz_tendsto).div
      ((tendsto_Gamma_add_one_mul_rpow_inv_div_rpow (by positivity : 0 < 2 * α)).comp hz_tendsto)
      (Real.rpow_pos_of_pos (div_pos (by positivity) (Real.exp_pos 1)) (2 * α)).ne').const_mul
      ((2 * β) ^ (-β))
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    set z := (d : ℝ) / (2 * β)
    have hz0 : 0 < z := div_pos hd0 (by positivity)
    simp only [Pi.div_apply, Function.comp_apply, one_mul]
    rw [show 1 / z = 2 * β / (d : ℝ) by dsimp only [z]; field_simp [hd0.ne', hβ.ne'],
      show 2 * α * z = (d : ℝ) * α / β by dsimp only [z]; field_simp [hd0.ne', hβ.ne'],
      Real.div_rpow (Real.Gamma_pos_of_pos (by positivity)).le
        (Real.Gamma_pos_of_pos (by positivity)).le,
      Real.rpow_one, Real.rpow_neg hd0.le, div_eq_mul_inv _ (z ^ (2 * α)),
      rpow_sub_one_inv hz0 (show 2 * α + β = 1 by dsimp only [β]; ring),
      show (d : ℝ) = 2 * β * z by dsimp only [z]; field_simp [hβ.ne'],
      Real.mul_rpow (by positivity) hz0.le]
    field_simp [hz0.ne', (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + (d : ℝ) * α / β)).ne']
    rw [← Real.rpow_add (by positivity : 0 < 2 * β), neg_add_cancel, Real.rpow_zero]
  have hall := ((tendsto_const_nhds (x := Real.pi ^ (-β))).mul
    (tendsto_b_scale_rpow hα0 hβ)).mul (hgam_comb.mul (tendsto_div_add_atTop β (2 * β)))
  rw [show Real.pi ^ (-β) * (2 * α / β) ^ (2 * α) *
      ((2 * β) ^ (-β) * ((1 / Real.exp 1) ^ (1 : ℝ) / (2 * α / Real.exp 1) ^ (2 * α)) * β) =
      1 / (2 * Real.pi * Real.exp 1) ^ (1 - 2 * α) by
    have hab : 2 * α + β = 1 := by dsimp only [β]; ring
    rw [show (1 - 2 * α : ℝ) = β from rfl,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (Real.exp_pos 1).le,
      Real.mul_rpow two_pos.le Real.pi_pos.le, Real.rpow_one, Real.rpow_neg Real.pi_pos.le,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * β), Real.div_rpow (by positivity) hβ.le,
      Real.div_rpow (by positivity) (Real.exp_pos 1).le, Real.mul_rpow two_pos.le hβ.le,
      div_eq_mul_inv ((2 * α) ^ (2 * α)), div_eq_mul_inv ((2 * α) ^ (2 * α)),
      rpow_sub_one_inv hβ hab, rpow_sub_one_inv (Real.exp_pos 1) hab]
    field_simp [hβ.ne', Real.exp_ne_zero 1, (Real.rpow_pos_of_pos hβ β).ne',
      (Real.rpow_pos_of_pos Real.pi_pos β).ne', (Real.rpow_pos_of_pos (Real.exp_pos 1) β).ne',
      (Real.rpow_pos_of_pos (by positivity : 0 < 2 * α) (2 * α)).ne']] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < α * ((d : ℝ) - 2) + 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  rw [pmeSecondMomentFormula_def]
  change _ = Real.pi ^ (-β) * ((β / (2 * (α * ((d : ℝ) - 2) + 1))) ^ (-2 * α)) *
      (Real.Gamma (1 + (d : ℝ) / (2 * β)) / Real.Gamma (1 + (d : ℝ) * α / β)) ^
        (2 * β / (d : ℝ)) *
      (β * (d : ℝ) / ((d : ℝ) + 2 * β)) / (d : ℝ)
  rw [neg_mul, Real.rpow_neg (div_nonneg hβ.le (by positivity)),
    ← Real.inv_rpow (div_nonneg hβ.le (by positivity)), inv_div,
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hβ.le hd0.le,
    Real.div_rpow (by positivity) (by positivity),
    Real.div_rpow (by positivity) hβ.le, Real.rpow_neg hd0.le]
  calc
    Real.pi ^ (-β) * ((2 * (α * ((d : ℝ) - 2) + 1)) ^ (2 * α) / (β ^ (2 * α) * (d : ℝ) ^ (2 * α))) *
        (((d : ℝ) ^ β)⁻¹ *
          (Real.Gamma (1 + (d : ℝ) / (2 * β)) ^ (2 * β / (d : ℝ)) /
            Real.Gamma (1 + (d : ℝ) * α / β) ^ (2 * β / (d : ℝ))) *
          (β * (d : ℝ) / ((d : ℝ) + 2 * β))) =
      Real.pi ^ (-β) * ((2 * (α * ((d : ℝ) - 2) + 1)) ^ (2 * α) / β ^ (2 * α)) *
        (Real.Gamma (1 + (d : ℝ) / (2 * β)) ^ (2 * β / (d : ℝ)) /
          Real.Gamma (1 + (d : ℝ) * α / β) ^ (2 * β / (d : ℝ))) *
        (β * (d : ℝ) / ((d : ℝ) + 2 * β)) / ((d : ℝ) ^ (2 * α) * (d : ℝ) ^ β) := by
      field_simp [(by positivity : 0 < β ^ (2 * α)).ne',
        (by positivity : 0 < (d : ℝ) ^ (2 * α)).ne', (by positivity : 0 < (d : ℝ) ^ β).ne']
    _ = _ := by
      rw [← Real.rpow_add hd0, show 2 * α + β = 1 by dsimp only [β]; ring, Real.rpow_one]

/-- High-dimensional $L^m$-mass power asymptotic `\eqref{limit-alpha-constant-pme}` (right):
$N_m \to 1 / (2\pi e)^{1 - 2\alpha}$ as $d \to \infty$ for fixed $0 < \alpha < 1/2$. -/
theorem tendsto_pmeMassPowFormula {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) :
    Tendsto (fun d : ℕ ↦ pmeMassPowFormula d α) atTop
      (𝓝 (1 / (2 * Real.pi * Real.exp 1) ^ (1 - 2 * α))) := by
  refine (tendsto_pmeSecondMomentFormula_div_dim hα0 hα).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  rw [pmeSecondMomentFormula_eq_dim_mul_pmeMassPowFormula hα0 hα hd,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Boundedness of the difference $M_2 - d N_m = O_{d \to \infty}(1)$ (`\eqref{difference-pme}`). -/
theorem isBigO_pmeSecondMomentFormula_sub_dim_mul {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) :
    (fun d : ℕ ↦ pmeSecondMomentFormula d α - (d : ℝ) * pmeMassPowFormula d α) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine (isBigO_zero (fun _ : ℕ ↦ (1 : ℝ)) atTop).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with d hd
  rw [pmeSecondMomentFormula_eq_dim_mul_pmeMassPowFormula hα0 hα hd, sub_self]

/-! ### Porous medium fixed-$m$ asymptotics (`\label{lem:fixed.m}`) -/

private lemma pmeFixedExp_params {m : ℝ} (hm : 1 < m) :
    0 < m - 1 ∧ 0 < m ∧ 0 < 1 / (m - 1) ∧ 0 < (m - 1) / (2 * m) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := zero_lt_one.trans hm
  exact ⟨hm1, hm0, div_pos zero_lt_one hm1, div_pos hm1 (mul_pos two_pos hm0)⟩

/-- High-dimensional asymptotic of the normalizing constant $c / d \to b / (2\pi e)$ as
$d \to \infty$ for fixed $m > 1$, $p = 1 / (m - 1)$, $b = (m - 1) / (2m)$
(`\label{lem:fixed.m}`). -/
theorem tendsto_compactBarenblattConst_div_dim {m : ℝ} (hm : 1 < m) :
    Tendsto (fun d : ℕ ↦ compactBarenblattConst d (1 / (m - 1)) ((m - 1) / (2 * m)) / (d : ℝ))
      atTop (𝓝 (((m - 1) / (2 * m)) / (2 * Real.pi * Real.exp 1))) := by
  obtain ⟨_, _, hp, hb⟩ := pmeFixedExp_params hm
  set p := 1 / (m - 1); set b := (m - 1) / (2 * m)
  have hz_tendsto : Tendsto (fun d : ℕ ↦ (d : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  have hq_tendsto : Tendsto (fun d : ℕ ↦ (d : ℝ) / (2 * p + (d : ℝ))) atTop (𝓝 1) := by
    simpa only [one_mul, add_comm (2 * p)] using tendsto_div_add_atTop (1 : ℝ) (2 * p)
  have hexp_zero : Tendsto (fun d : ℕ ↦ 2 / (2 * p + (d : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop (2 * p) tendsto_natCast_atTop_atTop)
  have hf_zfac : Tendsto (fun d : ℕ ↦
      ((d : ℝ) / 2) ^ (-2 * p / (2 * p + (d : ℝ))) * (1 / 2)) atTop (𝓝 (1 * (1 / 2))) := by
    refine (((tendsto_rpow_div_mul_add (-2 * p) 2 (2 * p) (by norm_num)).comp
      hz_tendsto).mul_const (1 / 2)).congr' ?_
    filter_upwards with d; simp only [Function.comp_apply]; congr 2; ring
  have hall :=
    ((((tendsto_const_nhds.rpow hq_tendsto (Or.inl (div_pos hb Real.pi_pos).ne')).mul
      (tendsto_const_nhds.rpow hexp_zero.neg
        (Or.inl (Real.Gamma_pos_of_pos (by positivity : 0 < p + 1)).ne'))).mul
      (((tendsto_Gamma_add_div_Gamma_mul_rpow (p + 1)).comp hz_tendsto).rpow
        hexp_zero (Or.inl one_ne_zero) |>.mul
        ((tendsto_rpow_div.comp hz_tendsto).rpow (hq_tendsto.const_mul (p + 1))
          (Or.inl one_ne_zero)))).mul hf_zfac).mul
      (((tendsto_Gamma_mul_rpow_inv_div_rpow zero_lt_one).comp hz_tendsto).rpow hq_tendsto
        (Or.inl (Real.rpow_pos_of_pos (div_pos zero_lt_one (Real.exp_pos 1)) 1).ne'))
  simp only [Real.rpow_one, Real.one_rpow, neg_zero, Real.rpow_zero, one_mul, mul_one] at hall
  rw [show (b / Real.pi) * (1 / 2) * (1 / Real.exp 1) =
      ((m - 1) / (2 * m)) / (2 * Real.pi * Real.exp 1) by dsimp only [b]; ring] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set z := (d : ℝ) / 2
  have hz0 : 0 < z := div_pos hd0 two_pos
  have h2pd : 2 * p + (d : ℝ) ≠ 0 := by positivity
  rw [compactBarenblattConst_of_ne h2pd]
  change _ = (b ^ z * Real.Gamma (p + 1 + z) / (Real.pi ^ z * Real.Gamma (p + 1))) ^
      (2 / (2 * p + (d : ℝ))) / (d : ℝ)
  have hbase_eq : b ^ z * Real.Gamma (p + 1 + z) / (Real.pi ^ z * Real.Gamma (p + 1)) =
      (b / Real.pi) ^ z * (Real.Gamma (p + 1))⁻¹ *
        (Real.Gamma (z + (p + 1)) / (Real.Gamma z * z ^ (p + 1))) *
        z ^ (p + 1) * Real.Gamma z := by
    rw [Real.div_rpow hb.le Real.pi_pos.le, add_comm (p + 1) z]
    field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < p + 1)).ne',
      (Real.Gamma_pos_of_pos hz0).ne', (Real.rpow_pos_of_pos hz0 (p + 1)).ne',
      (Real.rpow_pos_of_pos Real.pi_pos z).ne']
  have he : 2 / (2 * p + (d : ℝ)) = (1 / z) * ((d : ℝ) / (2 * p + (d : ℝ))) := by
    dsimp only [z]; field_simp [hd0.ne', h2pd]
  rw [hbase_eq,
    Real.mul_rpow (by positivity) (Real.Gamma_pos_of_pos hz0).le,
    Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hz0 (p + 1)).le,
    Real.mul_rpow (by positivity) (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (mul_nonneg (Real.Gamma_pos_of_pos hz0).le (Real.rpow_nonneg hz0.le (p + 1)))),
    Real.mul_rpow (Real.rpow_nonneg (div_nonneg hb.le Real.pi_pos.le) z)
      (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le),
    ← Real.rpow_mul (div_nonneg hb.le Real.pi_pos.le),
    Real.inv_rpow (Real.Gamma_pos_of_pos (by positivity : 0 < p + 1)).le,
    Real.rpow_neg (Real.Gamma_pos_of_pos (by positivity : 0 < p + 1)).le,
    ← Real.rpow_mul hz0.le, he, Real.rpow_mul (Real.Gamma_pos_of_pos hz0).le,
    show z * ((1 / z) * ((d : ℝ) / (2 * p + (d : ℝ)))) = (d : ℝ) / (2 * p + (d : ℝ)) by
      field_simp [hz0.ne', h2pd],
    show (p + 1) * ((1 / z) * ((d : ℝ) / (2 * p + (d : ℝ)))) =
      (1 / z) * ((p + 1) * ((d : ℝ) / (2 * p + (d : ℝ)))) by ring,
    Real.rpow_mul hz0.le]
  have h3 : ((Real.Gamma z) ^ (1 / z)) ^ ((d : ℝ) / (2 * p + (d : ℝ))) / (d : ℝ) =
      (z ^ (-2 * p / (2 * p + (d : ℝ))) * (1 / 2)) *
        (((Real.Gamma z) ^ (1 / z) / z) ^ ((d : ℝ) / (2 * p + (d : ℝ)))) := by
    rw [Real.div_rpow (Real.rpow_nonneg (Real.Gamma_pos_of_pos hz0).le (1 / z)) hz0.le,
      show z ^ (-2 * p / (2 * p + (d : ℝ))) = z ^ ((d : ℝ) / (2 * p + (d : ℝ))) / z by
        rw [← show ((d : ℝ) / (2 * p + (d : ℝ))) - 1 = -2 * p / (2 * p + (d : ℝ)) by
          field_simp [h2pd]; ring, Real.rpow_sub hz0, Real.rpow_one],
      show (d : ℝ) = 2 * z by dsimp only [z]; ring]
    field_simp [hz0.ne', (Real.rpow_pos_of_pos hz0 ((d : ℝ) / (2 * p + (d : ℝ)))).ne']
  dsimp only [Function.comp_apply]
  rw [div_eq_mul_inv _ (d : ℝ), mul_assoc _ _ ((d : ℝ)⁻¹), ← div_eq_mul_inv _ (d : ℝ), h3]
  dsimp only [z]
  ring

/-- Closed-form second moment $M_2 = \int_{\mathbb{R}^d} |x|^2 B(x)\,\mathrm{d}x$ of the compactly
supported Barenblatt profile for fixed $m > 1$ (`\eqref{eq:CBac}` at $a = 2$). -/
def pmeFixedExpSecondMoment (d : ℕ) (m : ℝ) : ℝ :=
  let p := 1 / (m - 1)
  let b := (m - 1) / (2 * m)
  (Real.Gamma (p + 1 + (d : ℝ) / 2) /
      (Real.pi ^ ((d : ℝ) / 2) * b ^ p * Real.Gamma (p + 1))) ^ (2 / ((d : ℝ) + 2 * p)) *
    (Real.Gamma (p + 1 + (d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 2) / 2) /
      (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (p + 1 + ((d : ℝ) + 2) / 2)))

theorem pmeFixedExpSecondMoment_def (d : ℕ) (m : ℝ) :
    pmeFixedExpSecondMoment d m =
      let p := 1 / (m - 1)
      let b := (m - 1) / (2 * m)
      (Real.Gamma (p + 1 + (d : ℝ) / 2) /
          (Real.pi ^ ((d : ℝ) / 2) * b ^ p * Real.Gamma (p + 1))) ^ (2 / ((d : ℝ) + 2 * p)) *
        (Real.Gamma (p + 1 + (d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 2) / 2) /
          (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (p + 1 + ((d : ℝ) + 2) / 2))) := rfl

/-- High-dimensional second-moment asymptotic $M_2 / d \to 1 / (2\pi e)$ as $d \to \infty$
for fixed $m > 1$ (`\label{lem:fixed.m}`). -/
theorem tendsto_pmeFixedExpSecondMoment_div_dim {m : ℝ} (hm : 1 < m) :
    Tendsto (fun d : ℕ ↦ pmeFixedExpSecondMoment d m / (d : ℝ)) atTop
      (𝓝 (1 / (2 * Real.pi * Real.exp 1))) := by
  obtain ⟨_, _, hp, hb⟩ := pmeFixedExp_params hm
  set p := 1 / (m - 1); set b := (m - 1) / (2 * m)
  have hall := ((tendsto_compactBarenblattConst_div_dim hm).const_mul b⁻¹).mul
    (by simpa only [one_mul] using tendsto_div_add_atTop (1 : ℝ) (2 * p + 2))
  rw [show b⁻¹ * (b / (2 * Real.pi * Real.exp 1)) * 1 = 1 / (2 * Real.pi * Real.exp 1) by
    field_simp [hb.ne']] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h2pd : 2 * p + (d : ℝ) ≠ 0 := by positivity
  rw [pmeFixedExpSecondMoment_def]
  dsimp only
  rw [compactBarenblattConst_of_ne h2pd]
  change b⁻¹ * ((b ^ ((d : ℝ) / 2) * Real.Gamma (p + 1 + (d : ℝ) / 2) /
      (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p + 1))) ^ (2 / (2 * p + (d : ℝ))) / (d : ℝ)) *
      ((d : ℝ) / ((d : ℝ) + (2 * p + 2))) =
    (Real.Gamma (p + 1 + (d : ℝ) / 2) /
      (Real.pi ^ ((d : ℝ) / 2) * b ^ p * Real.Gamma (p + 1))) ^ (2 / ((d : ℝ) + 2 * p)) *
      (Real.Gamma (p + 1 + (d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 2) / 2) /
        (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (p + 1 + ((d : ℝ) + 2) / 2))) / (d : ℝ)
  have hbase_id : Real.Gamma (p + 1 + (d : ℝ) / 2) /
      (Real.pi ^ ((d : ℝ) / 2) * b ^ p * Real.Gamma (p + 1)) =
      b ^ (-(2 * p + (d : ℝ)) / 2) *
        (b ^ ((d : ℝ) / 2) * Real.Gamma (p + 1 + (d : ℝ) / 2) /
          (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p + 1))) := by
    rw [show b ^ (-(2 * p + (d : ℝ)) / 2) *
          (b ^ ((d : ℝ) / 2) * Real.Gamma (p + 1 + (d : ℝ) / 2) /
            (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p + 1))) =
        (b ^ (-(2 * p + (d : ℝ)) / 2) * b ^ ((d : ℝ) / 2)) *
          Real.Gamma (p + 1 + (d : ℝ) / 2) /
          (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p + 1)) by ring,
      ← Real.rpow_add hb, show -(2 * p + (d : ℝ)) / 2 + (d : ℝ) / 2 = -p by ring,
      Real.rpow_neg hb.le]
    field_simp [(Real.rpow_pos_of_pos hb p).ne',
      (Real.rpow_pos_of_pos Real.pi_pos ((d : ℝ) / 2)).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < p + 1)).ne']
  rw [hbase_id, Real.mul_rpow (Real.rpow_nonneg hb.le _) (by positivity), ← Real.rpow_mul hb.le,
    add_comm (d : ℝ) (2 * p),
    show (-(2 * p + (d : ℝ)) / 2) * (2 / (2 * p + (d : ℝ))) = -1 by field_simp [h2pd],
    Real.rpow_neg_one,
    show Real.Gamma (p + 1 + (d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 2) / 2) /
        (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (p + 1 + ((d : ℝ) + 2) / 2)) =
      (d : ℝ) / ((d : ℝ) + (2 * p + 2)) by
      rw [show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring,
        show p + 1 + ((d : ℝ) / 2 + 1) = (p + 1 + (d : ℝ) / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity : (d : ℝ) / 2 ≠ 0),
        Real.Gamma_add_one (by positivity : p + 1 + (d : ℝ) / 2 ≠ 0)]
      field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2)).ne',
        (Real.Gamma_pos_of_pos (by positivity : 0 < p + 1 + (d : ℝ) / 2)).ne']
      ring]
  field_simp [hd0.ne', (show (d : ℝ) + (2 * p + 2) ≠ 0 by positivity)]

/-- Closed-form $L^m$-mass power $N_m = \int_{\mathbb{R}^d} B(x)^m\,\mathrm{d}x$ of the compactly
supported Barenblatt profile for fixed $m > 1$ (`\eqref{eq:Bmpme}`). -/
def pmeFixedExpMassPow (d : ℕ) (m : ℝ) : ℝ :=
  let p := 1 / (m - 1)
  let b := (m - 1) / (2 * m)
  (Real.Gamma (p + 1 + (d : ℝ) / 2) / Real.Gamma (p * m + 1 + (d : ℝ) / 2)) *
    (Real.Gamma (p * m + 1) / Real.Gamma (p + 1)) *
    ((b ^ ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) *
      (Real.Gamma (p + 1 + (d : ℝ) / 2) / Real.Gamma (p + 1))) ^
      (2 * p * (m - 1) / (2 * p + (d : ℝ)))

theorem pmeFixedExpMassPow_def (d : ℕ) (m : ℝ) :
    pmeFixedExpMassPow d m =
      let p := 1 / (m - 1)
      let b := (m - 1) / (2 * m)
      (Real.Gamma (p + 1 + (d : ℝ) / 2) / Real.Gamma (p * m + 1 + (d : ℝ) / 2)) *
        (Real.Gamma (p * m + 1) / Real.Gamma (p + 1)) *
        ((b ^ ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) *
          (Real.Gamma (p + 1 + (d : ℝ) / 2) / Real.Gamma (p + 1))) ^
          (2 * p * (m - 1) / (2 * p + (d : ℝ))) := rfl

/-- High-dimensional $L^m$-mass power asymptotic $N_m \to 1 / (2\pi e)$ as $d \to \infty$
for fixed $m > 1$ (`\label{lem:fixed.m}`). -/
theorem tendsto_pmeFixedExpMassPow {m : ℝ} (hm : 1 < m) :
    Tendsto (fun d : ℕ ↦ pmeFixedExpMassPow d m) atTop
      (𝓝 (1 / (2 * Real.pi * Real.exp 1))) := by
  obtain ⟨hm1, hm0, hp, hb⟩ := pmeFixedExp_params hm
  set p := 1 / (m - 1); set b := (m - 1) / (2 * m)
  have hall := (tendsto_div_add_atTop (2 * (p + 1)) (2 * p + 2)).mul
    (tendsto_compactBarenblattConst_div_dim hm)
  rw [show 2 * (p + 1) * (b / (2 * Real.pi * Real.exp 1)) = 1 / (2 * Real.pi * Real.exp 1) by
    dsimp only [p, b]; field_simp [hm1.ne', hm0.ne']; linarith] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h2pd : 2 * p + (d : ℝ) ≠ 0 := by positivity
  rw [pmeFixedExpMassPow_def]
  dsimp only
  rw [compactBarenblattConst_of_ne h2pd]
  change (2 * (p + 1) * (d : ℝ) / ((d : ℝ) + (2 * p + 2))) *
      ((b ^ ((d : ℝ) / 2) * Real.Gamma (p + 1 + (d : ℝ) / 2) /
        (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p + 1))) ^ (2 / (2 * p + (d : ℝ))) / (d : ℝ)) =
    (Real.Gamma (p + 1 + (d : ℝ) / 2) / Real.Gamma (p * m + 1 + (d : ℝ) / 2)) *
      (Real.Gamma (p * m + 1) / Real.Gamma (p + 1)) *
      ((b ^ ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) *
        (Real.Gamma (p + 1 + (d : ℝ) / 2) / Real.Gamma (p + 1))) ^
        (2 * p * (m - 1) / (2 * p + (d : ℝ)))
  rw [show p * m = p + 1 by dsimp only [p]; field_simp [hm1.ne']; linarith,
    show 2 * p * (m - 1) = 2 by dsimp only [p]; field_simp [hm1.ne'],
    add_assoc (p + 1) 1 ((d : ℝ) / 2), add_comm 1 ((d : ℝ) / 2),
    ← add_assoc (p + 1) ((d : ℝ) / 2) 1,
    Real.Gamma_add_one (by positivity : p + 1 + (d : ℝ) / 2 ≠ 0),
    Real.Gamma_add_one (by positivity : p + 1 ≠ 0),
    show (b ^ ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) *
        (Real.Gamma (p + 1 + (d : ℝ) / 2) / Real.Gamma (p + 1)) =
      b ^ ((d : ℝ) / 2) * Real.Gamma (p + 1 + (d : ℝ) / 2) /
        (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p + 1)) by ring]
  field_simp [hd0.ne', (show (d : ℝ) + (2 * p + 2) ≠ 0 by positivity),
    (Real.Gamma_pos_of_pos (by positivity : 0 < p + 1 + (d : ℝ) / 2)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < p + 1)).ne']
  ring

end Papers.arxiv_2503_11770
end
