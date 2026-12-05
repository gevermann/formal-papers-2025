module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Grünwald, Wouter M. Koolen,
   "Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient",
   arXiv:2502.04208, https://arxiv.org/abs/2502.04208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Probability.Distributions.NoncentralT.PDF

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polar Density Identity and Exponential-Radial Moments for Noncentral Student-`t`

This module establishes the bounded angle reparameterization `noncentralTPsi`, the
exponential-radial moment integral `noncentralTRadialMoment`, the polar integral representation
of the noncentral Student-`t` Lebesgue density `TauCeti.Probability.noncentralTPDFReal`, and the
spherical nuisance-factor cancellation identity of Bhowmik and King (2007) under standard Lean
axioms.

Given positive degrees of freedom `ν > 0` and real noncentrality `lam`, changing variables from the
chi-squared mixing coordinate `v > 0` to the polar radius `r = √(v * (1 + t ^ 2 / ν))` expresses
`noncentralTPDFReal ν lam t` as the product of a noncentrality-free geometric factor and
`noncentralTRadialMoment ν θ = ∫ r in Set.Ioi 0, r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r)` evaluated at
`θ = lam * noncentralTPsi ν t`, where `noncentralTPsi ν t = t / √(ν + t ^ 2)`. Consequently, all
`t`-dependent prefactors cancel from the likelihood ratio
`noncentralTPDFReal ν lamPlus t / noncentralTPDFReal ν lam₀ t`, and its boundary limits as
`t → ±∞` are computed in closed form.

## Main declarations

* `Papers.«arxiv-2502.04208».noncentralTPsi`,
  `Papers.«arxiv-2502.04208».strictMono_noncentralTPsi`,
  `Papers.«arxiv-2502.04208».abs_noncentralTPsi_lt_one`,
  `Papers.«arxiv-2502.04208».tendsto_noncentralTPsi_atTop`,
  `Papers.«arxiv-2502.04208».tendsto_noncentralTPsi_atBot`
* `Papers.«arxiv-2502.04208».noncentralTRadialMoment`,
  `Papers.«arxiv-2502.04208».integrableOn_noncentralTRadialMoment_integrand`,
  `Papers.«arxiv-2502.04208».noncentralTRadialMoment_pos`,
  `Papers.«arxiv-2502.04208».hasDerivAt_noncentralTRadialMoment_of_gt_neg_one`,
  `Papers.«arxiv-2502.04208».noncentralTRadialMoment_zero`
* `Papers.«arxiv-2502.04208».noncentralTPDFReal_eq_radialMoment`,
  `Papers.«arxiv-2502.04208».bhowmikKingPrefactor`,
  `Papers.«arxiv-2502.04208».bhowmikKingPrefactor_mul_noncentralTPDFReal`,
  `Papers.«arxiv-2502.04208».noncentralTPDFReal_zero_noncentrality`,
  `Papers.«arxiv-2502.04208».noncentralTPDFReal_div_eq_radialMoment`,
  `Papers.«arxiv-2502.04208».noncentralTPDFReal_div_studentTPDFReal`,
  `Papers.«arxiv-2502.04208».tendsto_noncentralTPDFReal_div_atTop`,
  `Papers.«arxiv-2502.04208».tendsto_noncentralTPDFReal_div_atBot`

## Source correspondence

* `\label{ex:t2}` and `\label{eq:t-test}` (scale-invariant `t`-test likelihood ratio):
  `noncentralTPDFReal_div_eq_radialMoment`, `noncentralTPDFReal_div_studentTPDFReal`,
  `noncentralTPDFReal_zero_noncentrality`.
* `\label{eq:linreg}` and Bhowmik–King spherical linear-regression factorization:
  `noncentralTPDFReal_eq_radialMoment`, `bhowmikKingPrefactor`, `bhowmikKingPrefactor_pos`,
  `bhowmikKingPrefactor_mul_noncentralTPDFReal`.
* Rademacher sub-Gaussian boundary limits and closed-form radial moments:
  `tendsto_noncentralTPsi_atTop`, `tendsto_noncentralTPsi_atBot`,
  `tendsto_noncentralTPDFReal_div_atTop`, `tendsto_noncentralTPDFReal_div_atBot`,
  `noncentralTRadialMoment_zero`, `hasDerivAt_noncentralTRadialMoment_of_gt_neg_one`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_04208

/-! ### Bounded Angle Reparameterization `noncentralTPsi` -/

/-- Bounded angle reparameterization `ψ_ν(t) = t / √(ν + t ^ 2)` mapping `ℝ` strictly monotonically
onto `(-1, 1)` for `ν > 0`. -/
def noncentralTPsi (ν t : ℝ) : ℝ :=
  t / √(ν + t ^ 2)

/-- Definitional unfolding of `noncentralTPsi`. -/
theorem noncentralTPsi_def (ν t : ℝ) : noncentralTPsi ν t = t / √(ν + t ^ 2) := rfl

/-- At `t = 0`, the angle map `noncentralTPsi ν` vanishes. -/
@[simp, grind =]
theorem noncentralTPsi_zero (ν : ℝ) : noncentralTPsi ν 0 = 0 := by
  simp [noncentralTPsi]

/-- The angle map `noncentralTPsi ν` is odd in `t`. -/
@[simp, grind =]
theorem noncentralTPsi_neg (ν t : ℝ) : noncentralTPsi ν (-t) = -noncentralTPsi ν t := by
  simp [noncentralTPsi, neg_div]

/-- Measurability of `noncentralTPsi ν` in `t`. -/
@[fun_prop]
theorem measurable_noncentralTPsi (ν : ℝ) : Measurable (noncentralTPsi ν) := by
  unfold noncentralTPsi
  fun_prop

/-- Joint measurability of `noncentralTPsi` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_noncentralTPsi : Measurable (Function.uncurry noncentralTPsi) := by
  change Measurable fun p : ℝ × ℝ ↦ p.2 / √(p.1 + p.2 ^ 2)
  fun_prop

/-- Continuity of `noncentralTPsi ν` for `0 < ν`. -/
theorem continuous_noncentralTPsi {ν : ℝ} (hν : 0 < ν) : Continuous (noncentralTPsi ν) := by
  unfold noncentralTPsi
  refine continuous_id.div (Continuous.sqrt (by fun_prop)) fun t ↦ ?_
  exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- Exact derivative `ν / √(ν + t ^ 2) ^ 3` of `noncentralTPsi ν` at every `t : ℝ` for `0 < ν`. -/
theorem hasDerivAt_noncentralTPsi {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    HasDerivAt (noncentralTPsi ν) (ν / √(ν + t ^ 2) ^ 3) t := by
  have hpos : 0 < ν + t ^ 2 := by positivity
  have hsqrt_pos : 0 < √(ν + t ^ 2) := Real.sqrt_pos.2 hpos
  have hquad : HasDerivAt (fun x : ℝ ↦ ν + x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add ν
  have hsqrt : HasDerivAt (fun x : ℝ ↦ √(ν + x ^ 2)) (t / √(ν + t ^ 2)) t := by
    simp_rw [Real.sqrt_eq_rpow]
    refine (hquad.rpow_const (Or.inl hpos.ne')).congr_deriv ?_
    have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    field_simp [hsqrt_pos.ne']
  have hdiv := (hasDerivAt_id t).div hsqrt hsqrt_pos.ne'
  refine hdiv.congr_deriv ?_
  have hsq : √(ν + t ^ 2) ^ 2 = ν + t ^ 2 := Real.sq_sqrt hpos.le
  calc
    (1 * √(ν + t ^ 2) - id t * (t / √(ν + t ^ 2))) / √(ν + t ^ 2) ^ 2 =
        (√(ν + t ^ 2) ^ 2 - t ^ 2) / √(ν + t ^ 2) ^ 3 := by
      simp only [id_eq]; field_simp [hsqrt_pos.ne']
    _ = ν / √(ν + t ^ 2) ^ 3 := by rw [hsq]; ring

/-- For `0 < ν`, the angle map `noncentralTPsi ν` is strictly increasing on `ℝ`. -/
theorem strictMono_noncentralTPsi {ν : ℝ} (hν : 0 < ν) : StrictMono (noncentralTPsi ν) := by
  refine strictMono_of_deriv_pos (f := noncentralTPsi ν) fun t ↦ ?_
  rw [(hasDerivAt_noncentralTPsi hν t).deriv]
  have hsqrt_pos : 0 < √(ν + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- Algebraic complement identity `1 - ψ_ν(t) ^ 2 = ν / (ν + t ^ 2)` for `0 < ν`. -/
theorem one_sub_noncentralTPsi_sq {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    1 - noncentralTPsi ν t ^ 2 = ν / (ν + t ^ 2) := by
  have hpos : 0 < ν + t ^ 2 := by positivity
  rw [noncentralTPsi_def, div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

/-- For `0 < ν`, `|noncentralTPsi ν t| < 1` for every `t : ℝ`. -/
theorem abs_noncentralTPsi_lt_one {ν : ℝ} (hν : 0 < ν) (t : ℝ) : |noncentralTPsi ν t| < 1 := by
  have hpos : 0 < ν + t ^ 2 := by positivity
  have hsqrt_pos : 0 < √(ν + t ^ 2) := Real.sqrt_pos.2 hpos
  rw [noncentralTPsi_def, abs_div, abs_of_pos hsqrt_pos, div_lt_one hsqrt_pos,
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)

/-- As `t → +∞`, `noncentralTPsi ν t` converges to `1` when `0 < ν`. -/
theorem tendsto_noncentralTPsi_atTop {ν : ℝ} (hν : 0 < ν) :
    Tendsto (noncentralTPsi ν) atTop (𝓝 1) := by
  have heq : noncentralTPsi ν =ᶠ[atTop] fun t : ℝ ↦ (√(ν * (t ^ 2)⁻¹ + 1))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hfactor : ν + t ^ 2 = t ^ 2 * (ν * (t ^ 2)⁻¹ + 1) := by field_simp [ht.ne']
    rw [noncentralTPsi_def, hfactor, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    field_simp [ht.ne']
  refine Tendsto.congr' heq.symm ?_
  have hinv_zero : Tendsto (fun t : ℝ ↦ ν * (t ^ 2)⁻¹ + 1) atTop (𝓝 (ν * 0 + 1)) :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop.const_mul ν).add_const 1
  simpa using (hinv_zero.sqrt).inv₀ (by norm_num)

/-- As `t → -∞`, `noncentralTPsi ν t` converges to `-1` when `0 < ν`. -/
theorem tendsto_noncentralTPsi_atBot {ν : ℝ} (hν : 0 < ν) :
    Tendsto (noncentralTPsi ν) atBot (𝓝 (-1)) := by
  have h := (tendsto_noncentralTPsi_atTop hν).comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, noncentralTPsi_neg, tendsto_neg_iff, neg_neg] using h.neg

/-! ### Exponential-Radial Moment `noncentralTRadialMoment` -/

/-- Radial moment integral `M_ν(θ) = ∫_{r > 0} r ^ ν exp(-r ^ 2 / 2 + θ r) dr`. -/
def noncentralTRadialMoment (ν θ : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r)

/-- Definitional unfolding of `noncentralTRadialMoment`. -/
theorem noncentralTRadialMoment_def (ν θ : ℝ) :
    noncentralTRadialMoment ν θ = ∫ r in Ioi (0 : ℝ), r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r) := rfl

private lemma exp_arg_le_quarter_sq (θ r : ℝ) : -r ^ 2 / 2 + θ * r ≤ -r ^ 2 / 4 + θ ^ 2 := by
  have hsq : 0 ≤ (r / 2 - θ) ^ 2 := sq_nonneg (r / 2 - θ)
  linarith

private lemma integrableOn_rpow_mul_exp_neg_quarter_sq {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun r : ℝ ↦ r ^ α * Real.exp (-r ^ 2 / 4)) (Ioi (0 : ℝ)) := by
  have hs : 0 < (α + 1) / 2 := by linarith
  have hgamma := Real.GammaIntegral_convergent hs
  have hscale :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-((4 : ℝ)⁻¹ * u)) *
        ((4 : ℝ)⁻¹ * u) ^ ((α + 1) / 2 - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ ((α + 1) / 2 - 1)) 0 (a := (4 : ℝ)⁻¹)
      (by positivity)).2 (by simpa only [mul_zero] using hgamma)
  have hrpow :
      IntegrableOn
        (fun r : ℝ ↦ r ^ ((2 : ℝ) - 1) •
          (Real.exp (-((4 : ℝ)⁻¹ * r ^ 2)) * ((4 : ℝ)⁻¹ * r ^ 2) ^ ((α - 1) / 2)))
        (Ioi 0) := by
    rw [show (α + 1) / 2 - 1 = (α - 1) / 2 by ring] at hscale
    simpa only [Real.rpow_two] using
      (integrableOn_Ioi_comp_rpow_iff'
        (fun u : ℝ ↦ Real.exp (-((4 : ℝ)⁻¹ * u)) * ((4 : ℝ)⁻¹ * u) ^ ((α - 1) / 2))
        (p := 2) (by norm_num)).2 hscale
  refine IntegrableOn.congr_fun (hrpow.const_mul ((4 : ℝ) ^ ((α - 1) / 2))) (fun r hr ↦ ?_)
    measurableSet_Ioi
  rw [mem_Ioi] at hr
  have hr1 : r ^ ((2 : ℝ) - 1) = r := by norm_num
  have hr2 : ((4 : ℝ)⁻¹ * r ^ 2) ^ ((α - 1) / 2) = r ^ (α - 1) / (4 : ℝ) ^ ((α - 1) / 2) := by
    rw [← div_eq_inv_mul, Real.div_rpow (sq_nonneg r) (by norm_num), ← Real.rpow_two,
      ← Real.rpow_mul hr.le]
    congr 2; ring
  have hr3 : r * r ^ (α - 1) = r ^ α := by
    calc
      r * r ^ (α - 1) = r ^ (1 : ℝ) * r ^ (α - 1) := by rw [Real.rpow_one]
      _ = r ^ α := by rw [← Real.rpow_add hr]; congr 1; ring
  have hexp4 : Real.exp (-((4 : ℝ)⁻¹ * r ^ 2)) = Real.exp (-r ^ 2 / 4) := by congr 1; ring
  have h4ne : (4 : ℝ) ^ ((α - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [smul_eq_mul, hr1, hr2, hexp4]
  calc
    (4 : ℝ) ^ ((α - 1) / 2) * (r * (Real.exp (-r ^ 2 / 4) *
        (r ^ (α - 1) / (4 : ℝ) ^ ((α - 1) / 2)))) =
        (r * r ^ (α - 1)) * Real.exp (-r ^ 2 / 4) *
          ((4 : ℝ) ^ ((α - 1) / 2) / (4 : ℝ) ^ ((α - 1) / 2)) := by ring
    _ = r ^ α * Real.exp (-r ^ 2 / 4) := by rw [hr3, div_self h4ne, mul_one]

/-- For every `α > -1` and `θ : ℝ`, `r ↦ r ^ α * exp(-r ^ 2 / 2 + θ * r)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_noncentralTRadialMoment_integrand {α : ℝ} (hα : -1 < α) (θ : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ α * Real.exp (-r ^ 2 / 2 + θ * r)) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun r : ℝ ↦ Real.exp (θ ^ 2) * (r ^ α * Real.exp (-r ^ 2 / 4)))
      (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_quarter_sq hα).const_mul (Real.exp (θ ^ 2))
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ α * Real.exp (-r ^ 2 / 2 + θ * r))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (ContinuousOn.aestronglyMeasurable
      ((continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.1 hr).ne').mul
        (Continuous.continuousOn (by fun_prop))) measurableSet_Ioi)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [mem_Ioi] at hr
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    r ^ α * Real.exp (-r ^ 2 / 2 + θ * r) ≤ r ^ α * Real.exp (-r ^ 2 / 4 + θ ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (exp_arg_le_quarter_sq θ r))
        (Real.rpow_nonneg hr.le α)
    _ = Real.exp (θ ^ 2) * (r ^ α * Real.exp (-r ^ 2 / 4)) := by rw [Real.exp_add]; ring

private lemma not_integrableOn_noncentralTRadialMoment_of_le_neg_one {ν : ℝ} (hν : ν ≤ -1)
    (θ : ℝ) :
    ¬ IntegrableOn (fun r : ℝ ↦ r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r)) (Ioi (0 : ℝ)) := by
  intro hint
  have hsub : IntegrableOn (fun r : ℝ ↦ r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r)) (Ioo 0 1) :=
    hint.mono_set Ioo_subset_Ioi_self
  have hlow : IntegrableOn (fun r : ℝ ↦ Real.exp (-1 / 2 - |θ|) * r ^ ν) (Ioo (0 : ℝ) 1) := by
    refine hsub.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦ Or.inl hr.1.ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr0 : 0 < r := hr.1
      have hr1 : r < 1 := hr.2
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : r ^ 2 ≤ 1 := by nlinarith
      have hθr : -|θ| ≤ θ * r := by
        have h1 : -(|θ| * r) ≤ θ * r := neg_le_iff_add_nonneg.2 (by
          have := neg_abs_le θ; nlinarith [abs_nonneg θ])
        have h2 : |θ| * r ≤ |θ| := mul_le_of_le_one_right (abs_nonneg θ) hr1.le
        linarith
      calc
        Real.exp (-1 / 2 - |θ|) * r ^ ν = r ^ ν * Real.exp (-1 / 2 - |θ|) := mul_comm _ _
        _ ≤ r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
            (Real.rpow_nonneg hr0.le ν)
  have hrpow : IntegrableOn (fun r : ℝ ↦ r ^ ν) (Ioo (0 : ℝ) 1) := by
    have hmul : IntegrableOn
        (fun r : ℝ ↦ (Real.exp (-1 / 2 - |θ|))⁻¹ * (Real.exp (-1 / 2 - |θ|) * r ^ ν))
        (Ioo (0 : ℝ) 1) := hlow.const_mul (Real.exp (-1 / 2 - |θ|))⁻¹
    refine hmul.congr_fun (fun r _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  exact not_lt_of_ge hν ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hrpow)

/-- Below the integrability threshold `ν ≤ -1`, `noncentralTRadialMoment ν θ` vanishes by Bochner
totalization. -/
@[simp]
theorem noncentralTRadialMoment_of_le_neg_one {ν : ℝ} (hν : ν ≤ -1) (θ : ℝ) :
    noncentralTRadialMoment ν θ = 0 :=
  integral_undef (not_integrableOn_noncentralTRadialMoment_of_le_neg_one hν θ)

/-- Nonnegativity of `noncentralTRadialMoment ν θ` for all parameters `ν, θ : ℝ`. -/
theorem noncentralTRadialMoment_nonneg (ν θ : ℝ) : 0 ≤ noncentralTRadialMoment ν θ := by
  refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
  rw [mem_Ioi] at hr
  positivity

/-- For `ν > -1` and every `θ : ℝ`, `0 < noncentralTRadialMoment ν θ`. -/
theorem noncentralTRadialMoment_pos {ν : ℝ} (hν : -1 < ν) (θ : ℝ) :
    0 < noncentralTRadialMoment ν θ := by
  rw [noncentralTRadialMoment_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp :
        (Function.support fun r : ℝ ↦ r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r)) ∩ Ioi 0 = Ioi 0 := by
      ext r
      simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
      intro hr
      exact (mul_pos (Real.rpow_pos_of_pos hr ν) (Real.exp_pos _)).ne'
    rw [hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [mem_Ioi] at hr
    positivity
  · exact integrableOn_noncentralTRadialMoment_integrand hν θ

/-- Differentiation under the integral sign for `noncentralTRadialMoment ν` for any `ν > -1`. -/
theorem hasDerivAt_noncentralTRadialMoment_of_gt_neg_one {ν : ℝ} (hν : -1 < ν) (θ : ℝ) :
    HasDerivAt (noncentralTRadialMoment ν) (noncentralTRadialMoment (ν + 1) θ) θ := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun u r ↦ r ^ ν * Real.exp (-r ^ 2 / 2 + u * r)
  let F' : ℝ → ℝ → ℝ := fun u r ↦ r ^ (ν + 1) * Real.exp (-r ^ 2 / 2 + u * r)
  let bound : ℝ → ℝ := fun r ↦ r ^ (ν + 1) * Real.exp (-r ^ 2 / 2 + (|θ| + 1) * r)
  have hs : Ioo (θ - 1) (θ + 1) ∈ 𝓝 θ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ u in 𝓝 θ, AEStronglyMeasurable (F u) μ :=
    Eventually.of_forall fun u ↦
      (integrableOn_noncentralTRadialMoment_integrand hν u).aestronglyMeasurable
  have hF_int : Integrable (F θ) μ := integrableOn_noncentralTRadialMoment_integrand hν θ
  have hν1 : -1 < ν + 1 := by linarith
  have hF'_meas : AEStronglyMeasurable (F' θ) μ :=
    (integrableOn_noncentralTRadialMoment_integrand hν1 θ).aestronglyMeasurable
  have h_bound : ∀ᵐ r ∂μ, ∀ u ∈ Ioo (θ - 1) (θ + 1), ‖F' u r‖ ≤ bound r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr u hu
    rw [mem_Ioi] at hr
    rw [Real.norm_of_nonneg (by dsimp [F']; positivity)]
    dsimp [F', bound]
    have hu_le : u ≤ |θ| + 1 := by linarith [le_abs_self θ, hu.2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hr.le (ν + 1))
    linarith [mul_le_mul_of_nonneg_right hu_le hr.le]
  have hbound_int : Integrable bound μ :=
    integrableOn_noncentralTRadialMoment_integrand hν1 (|θ| + 1)
  have h_diff : ∀ᵐ r ∂μ, ∀ u ∈ Ioo (θ - 1) (θ + 1), HasDerivAt (F · r) (F' u r) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr u _
    rw [mem_Ioi] at hr
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-r ^ 2 / 2 + x * r))
        (Real.exp (-r ^ 2 / 2 + u * r) * r) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -r ^ 2 / 2 + x * r) r u := by
        simpa using ((hasDerivAt_id u).mul_const r).const_add (-r ^ 2 / 2)
      exact hlin.exp
    refine (hexp.const_mul (r ^ ν)).congr_deriv ?_
    dsimp [F']
    rw [Real.rpow_add_one hr.ne']
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
    hbound_int h_diff).2

/-- Continuity of `noncentralTRadialMoment ν` in `θ` for every `ν : ℝ`. -/
@[fun_prop]
theorem continuous_noncentralTRadialMoment (ν : ℝ) : Continuous (noncentralTRadialMoment ν) := by
  rcases le_or_gt ν (-1) with hν | hν
  · rw [funext (noncentralTRadialMoment_of_le_neg_one hν)]
    exact continuous_const
  · exact continuous_iff_continuousAt.2 fun θ ↦
      (hasDerivAt_noncentralTRadialMoment_of_gt_neg_one hν θ).continuousAt

/-- Measurability of `noncentralTRadialMoment ν` in `θ`. -/
@[fun_prop]
theorem measurable_noncentralTRadialMoment (ν : ℝ) : Measurable (noncentralTRadialMoment ν) :=
  (continuous_noncentralTRadialMoment ν).measurable

/-- Joint measurability of `noncentralTRadialMoment` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_noncentralTRadialMoment :
    Measurable (Function.uncurry noncentralTRadialMoment) := by
  have hsm : StronglyMeasurable
      (Function.uncurry fun (p : ℝ × ℝ) (r : ℝ) ↦
        r ^ p.1 * Real.exp (-r ^ 2 / 2 + p.2 * r)) :=
    (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      q.2 ^ q.1.1 * Real.exp (-q.2 ^ 2 / 2 + q.1.2 * q.2)).stronglyMeasurable
  exact (hsm.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- Closed-form Gamma value `M_ν(0) = 2 ^ ((ν - 1) / 2) * Γ((ν + 1) / 2)` for `ν > -1`. -/
theorem noncentralTRadialMoment_zero {ν : ℝ} (hν : -1 < ν) :
    noncentralTRadialMoment ν 0 = 2 ^ ((ν - 1) / 2) * Real.Gamma ((ν + 1) / 2) := by
  have ha : 0 < (ν + 1) / 2 := by linarith
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (ν + 1) / 2) (r := 1 / 2) ha
    one_half_pos
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ u ^ ((ν + 1) / 2 - 1) * Real.exp (-(1 / 2 * u))) (p := 2) two_pos
  have hlhs :
      ∫ r in Ioi (0 : ℝ),
          (2 * r ^ ((2 : ℝ) - 1)) •
            ((r ^ (2 : ℝ)) ^ ((ν + 1) / 2 - 1) * Real.exp (-(1 / 2 * r ^ (2 : ℝ)))) =
        2 * noncentralTRadialMoment ν 0 := by
    rw [noncentralTRadialMoment_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [mem_Ioi] at hr
    have hr1 : r ^ ((2 : ℝ) - 1) = r := by norm_num
    have hr2 : (r ^ (2 : ℝ)) ^ ((ν + 1) / 2 - 1) = r ^ (ν - 1) := by
      rw [← Real.rpow_mul hr.le]; congr 1; ring
    have hr3 : r * r ^ (ν - 1) = r ^ ν := by
      calc
        r * r ^ (ν - 1) = r ^ (1 : ℝ) * r ^ (ν - 1) := by rw [Real.rpow_one]
        _ = r ^ ν := by rw [← Real.rpow_add hr]; congr 1; ring
    have hexp2 : Real.exp (-(1 / 2 * r ^ (2 : ℝ))) = Real.exp (-r ^ 2 / 2) := by
      rw [Real.rpow_two]; congr 1; ring
    rw [smul_eq_mul, hr1, hr2, hexp2, zero_mul, add_zero]
    calc
      2 * r * (r ^ (ν - 1) * Real.exp (-r ^ 2 / 2)) =
          2 * ((r * r ^ (ν - 1)) * Real.exp (-r ^ 2 / 2)) := by ring
      _ = 2 * (r ^ ν * Real.exp (-r ^ 2 / 2)) := by rw [hr3]
  have hrhs : (1 / (1 / 2 : ℝ)) ^ ((ν + 1) / 2) = 2 * (2 : ℝ) ^ ((ν - 1) / 2) := by
    have h12 : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
    rw [h12, show (ν + 1) / 2 = 1 + (ν - 1) / 2 by ring, Real.rpow_add two_pos, Real.rpow_one]
  rw [hrhs] at hgamma
  linarith [hlhs.symm.trans (hsub.trans hgamma)]

/-! ### Polar Integral Representation & Bhowmik–King Prefactor Identity -/

/-- **Polar integral representation of the noncentral Student-`t` density.**
For `0 < ν` and all `lam, t : ℝ`, `noncentralTPDFReal ν lam t` factors into a geometric Student-`t`
prefactor, the Gaussian norm factor `exp(-lam ^ 2 / 2)`, and `noncentralTRadialMoment ν` evaluated
at `lam * noncentralTPsi ν t`. -/
theorem noncentralTPDFReal_eq_radialMoment {ν : ℝ} (hν : 0 < ν) (lam t : ℝ) :
    noncentralTPDFReal ν lam t =
      (2 * Real.pi ^ (ν / 2) / (√ν * Real.Gamma (ν / 2))) *
        (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2) *
        (2 * Real.pi) ^ (-(ν + 1) / 2) *
        Real.exp (-lam ^ 2 / 2) *
        noncentralTRadialMoment ν (lam * noncentralTPsi ν t) := by
  let g : ℝ → ℝ := fun v ↦ √(v / ν) * gaussianPDFReal 0 1 (t * √(v / ν) - lam)
  have hstep1 : noncentralTPDFReal ν lam t = ∫ v, chiSquaredPDFReal ν v * g v := by
    rw [noncentralTPDFReal_def, chiSquaredMeasure_eq_withDensity hν,
      integral_withDensity_eq_integral_toReal_smul (measurable_chiSquaredPDF ν)
        (ae_of_all _ fun v ↦ by rw [chiSquaredPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [chiSquaredPDF_eq_ofReal, ENNReal.toReal_ofReal (chiSquaredPDFReal_nonneg hν.le v),
      smul_eq_mul]
  have hstep2 :
      ∫ v, chiSquaredPDFReal ν v * g v = ∫ v in Ioi (0 : ℝ), chiSquaredPDFReal ν v * g v := by
    rw [← integral_Ici_eq_integral_Ioi]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_
    rw [mem_Ici, not_le] at hv
    simp [chiSquaredPDFReal_of_neg hv]
  let c : ℝ := 1 + t ^ 2 / ν
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hb_pos : 0 < √c := Real.sqrt_pos.2 hc_pos
  have hc_eq : c = (ν + t ^ 2) / ν := by dsimp [c]; field_simp [hν.ne']
  have hb_psi : t / (√ν * √c) = noncentralTPsi ν t := by
    rw [hc_eq, Real.sqrt_div (by positivity : 0 ≤ ν + t ^ 2),
      mul_div_cancel₀ _ (Real.sqrt_pos.2 hν).ne', noncentralTPsi_def]
  let constA : ℝ := (2 ^ (ν / 2) * Real.Gamma (ν / 2) * √ν * √(2 * Real.pi))⁻¹ *
    Real.exp (-lam ^ 2 / 2)
  have hstep3 :
      ∫ v in Ioi (0 : ℝ), chiSquaredPDFReal ν v * g v =
        2 * constA *
          ∫ u in Ioi (0 : ℝ),
            u ^ ν * Real.exp (-(√c * u) ^ 2 / 2 + lam * noncentralTPsi ν t * (√c * u)) := by
    rw [← integral_comp_rpow_Ioi_of_pos (p := 2) two_pos, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [mem_Ioi] at hu
    rw [chiSquaredPDFReal_of_nonneg (by positivity)]
    dsimp only [g, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, Real.rpow_two]
    have hsqrt_u : √(u ^ 2 / ν) = u / √ν := by
      rw [Real.sqrt_div (sq_nonneg u), Real.sqrt_sq hu.le]
    have hrpow_u : u ^ ((2 : ℝ) - 1) * (u ^ 2) ^ (ν / 2 - 1) * (u / √ν) = u ^ ν / √ν := by
      have h1' : u ^ ((2 : ℝ) - 1) = u := by norm_num
      have h2 : (u ^ 2) ^ (ν / 2 - 1) = u ^ (ν - 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hu.le]; congr 1; ring
      have h3 : u * u ^ (ν - 2) * u = u ^ ν := by
        calc
          u * u ^ (ν - 2) * u = u ^ (1 : ℝ) * u ^ (ν - 2) * u ^ (1 : ℝ) := by simp
          _ = u ^ ν := by rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
      rw [h1', h2]
      calc
        u * u ^ (ν - 2) * (u / √ν) = (u * u ^ (ν - 2) * u) / √ν := by ring
        _ = u ^ ν / √ν := by rw [h3]
    have hexp_u :
        Real.exp (-u ^ 2 / 2) * Real.exp (-(t * (u / √ν) - lam) ^ 2 / 2) =
          Real.exp (-lam ^ 2 / 2) *
            Real.exp (-(√c * u) ^ 2 / 2 + lam * noncentralTPsi ν t * (√c * u)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hcsq : (√c * u) ^ 2 = c * u ^ 2 := by rw [mul_pow, Real.sq_sqrt hc_pos.le]
      have hpsi_u : noncentralTPsi ν t * (√c * u) = t * (u / √ν) := by
        rw [← hb_psi]; field_simp [(Real.sqrt_pos.2 hν).ne', hb_pos.ne']
      rw [hcsq, mul_assoc lam, hpsi_u]
      dsimp only [c]
      field_simp [hν.ne', (Real.sqrt_pos.2 hν).ne']
      ring_nf
      rw [Real.sq_sqrt hν.le]
      ring
    rw [hsqrt_u]
    calc
      2 * u ^ ((2 : ℝ) - 1) *
          ((u ^ 2) ^ (ν / 2 - 1) * Real.exp (-u ^ 2 / 2) / (2 ^ (ν / 2) * Real.Gamma (ν / 2)) *
            (u / √ν * ((√(2 * Real.pi))⁻¹ * Real.exp (-(t * (u / √ν) - lam) ^ 2 / 2)))) =
          2 * (u ^ ((2 : ℝ) - 1) * (u ^ 2) ^ (ν / 2 - 1) * (u / √ν)) *
            (2 ^ (ν / 2) * Real.Gamma (ν / 2) * √(2 * Real.pi))⁻¹ *
            (Real.exp (-u ^ 2 / 2) * Real.exp (-(t * (u / √ν) - lam) ^ 2 / 2)) := by ring
      _ = 2 * constA * (u ^ ν *
            Real.exp (-(√c * u) ^ 2 / 2 + lam * noncentralTPsi ν t * (√c * u))) := by
        rw [hrpow_u, hexp_u]
        dsimp only [constA]
        field_simp [(Real.sqrt_pos.2 hν).ne']
  have hstep4 :
      ∫ u in Ioi (0 : ℝ),
          u ^ ν * Real.exp (-(√c * u) ^ 2 / 2 + lam * noncentralTPsi ν t * (√c * u)) =
        c ^ (-(ν + 1) / 2) * noncentralTRadialMoment ν (lam * noncentralTPsi ν t) := by
    have hcongr :
        ∫ u in Ioi (0 : ℝ),
            u ^ ν * Real.exp (-(√c * u) ^ 2 / 2 + lam * noncentralTPsi ν t * (√c * u)) =
          (√c) ^ (-ν) * ∫ u in Ioi (0 : ℝ),
            (√c * u) ^ ν * Real.exp (-(√c * u) ^ 2 / 2 + lam * noncentralTPsi ν t * (√c * u)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [mem_Ioi] at hu
      have hc0 : (√c) ^ (-ν) * (√c) ^ ν = 1 := by
        rw [← Real.rpow_add hb_pos, neg_add_cancel, Real.rpow_zero]
      calc
        u ^ ν * Real.exp (-(√c * u) ^ 2 / 2 + lam * noncentralTPsi ν t * (√c * u)) =
            ((√c) ^ (-ν) * (√c) ^ ν) * u ^ ν *
              Real.exp (-(√c * u) ^ 2 / 2 + lam * noncentralTPsi ν t * (√c * u)) := by
          rw [hc0, one_mul]
        _ = (√c) ^ (-ν) * ((√c * u) ^ ν *
              Real.exp (-(√c * u) ^ 2 / 2 + lam * noncentralTPsi ν t * (√c * u))) := by
          rw [Real.mul_rpow hb_pos.le hu.le]; ring
    rw [hcongr,
      integral_comp_mul_left_Ioi
        (fun r : ℝ ↦ r ^ ν * Real.exp (-r ^ 2 / 2 + lam * noncentralTPsi ν t * r)) 0 hb_pos,
      mul_zero, smul_eq_mul, ← mul_assoc, ← noncentralTRadialMoment_def]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (c ^ (1 / 2 : ℝ)), ← Real.rpow_mul hc_pos.le,
      ← Real.rpow_mul hc_pos.le, ← Real.rpow_add hc_pos]
    congr 1; ring
  rw [hstep1, hstep2, hstep3, hstep4]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hpref :
      2 * constA =
        (2 * Real.pi ^ (ν / 2) / (√ν * Real.Gamma (ν / 2))) *
          (2 * Real.pi) ^ (-(ν + 1) / 2) * Real.exp (-lam ^ 2 / 2) := by
    have hsplit :
        (2 * Real.pi) ^ (-(ν + 1) / 2) =
          (2 ^ (ν / 2) * Real.pi ^ (ν / 2) * √(2 * Real.pi))⁻¹ := by
      rw [show -(ν + 1) / 2 = -(ν / 2 + 1 / 2) by ring, Real.rpow_neg h2pi_pos.le,
        Real.rpow_add h2pi_pos, Real.mul_rpow zero_le_two Real.pi_pos.le, ← Real.sqrt_eq_rpow]
    rw [hsplit]
    dsimp only [constA]
    have hpi_ne : Real.pi ^ (ν / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have h2_ne : (2 : ℝ) ^ (ν / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hgam_ne : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hν)).ne'
    have hnu_ne : √ν ≠ 0 := (Real.sqrt_pos.2 hν).ne'
    have hrt_ne : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 h2pi_pos).ne'
    field_simp
  rw [hpref]
  dsimp only [c]
  ring

/-- Noncentrality-independent Bhowmik–King spherical prefactor
`q(ν, t) = (1 / 2) * π ^ (-ν / 2) * √ν * Γ(ν / 2) * (1 + t ^ 2 / ν) ^ ((ν + 1) / 2)`. -/
def bhowmikKingPrefactor (ν t : ℝ) : ℝ :=
  (1 / 2) * Real.pi ^ (-ν / 2) * √ν * Real.Gamma (ν / 2) * (1 + t ^ 2 / ν) ^ ((ν + 1) / 2)

/-- Definitional unfolding of `bhowmikKingPrefactor`. -/
theorem bhowmikKingPrefactor_def (ν t : ℝ) :
    bhowmikKingPrefactor ν t =
      (1 / 2) * Real.pi ^ (-ν / 2) * √ν * Real.Gamma (ν / 2) * (1 + t ^ 2 / ν) ^ ((ν + 1) / 2) :=
  rfl

/-- Strict positivity of `bhowmikKingPrefactor ν t` for `0 < ν`. -/
theorem bhowmikKingPrefactor_pos {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    0 < bhowmikKingPrefactor ν t := by
  rw [bhowmikKingPrefactor_def]
  have h1 : 0 < 1 + t ^ 2 / ν := by positivity
  positivity

/-- Measurability of `bhowmikKingPrefactor ν` in `t`. -/
@[fun_prop]
theorem measurable_bhowmikKingPrefactor (ν : ℝ) : Measurable (bhowmikKingPrefactor ν) := by
  unfold bhowmikKingPrefactor
  fun_prop

/-- Continuity of `bhowmikKingPrefactor ν` in `t` for `0 < ν`. -/
theorem continuous_bhowmikKingPrefactor {ν : ℝ} (hν : 0 < ν) :
    Continuous (bhowmikKingPrefactor ν) := by
  unfold bhowmikKingPrefactor
  refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl ?_)
  positivity

/-- **Bhowmik–King spherical prefactor cancellation identity.**
Multiplying `noncentralTPDFReal ν lam t` by `bhowmikKingPrefactor ν t` cancels all `t`-dependent
prefactors, leaving `(2π) ^ (-(ν + 1) / 2) * exp(-lam ^ 2 / 2) * M_ν(lam * ψ_ν(t))`. -/
theorem bhowmikKingPrefactor_mul_noncentralTPDFReal {ν : ℝ} (hν : 0 < ν) (lam t : ℝ) :
    bhowmikKingPrefactor ν t * noncentralTPDFReal ν lam t =
      (2 * Real.pi) ^ (-(ν + 1) / 2) * Real.exp (-lam ^ 2 / 2) *
        noncentralTRadialMoment ν (lam * noncentralTPsi ν t) := by
  rw [noncentralTPDFReal_eq_radialMoment hν lam t, bhowmikKingPrefactor_def]
  have hpi : Real.pi ^ (-ν / 2) * Real.pi ^ (ν / 2) = 1 := by
    rw [← Real.rpow_add Real.pi_pos]; ring_nf; exact Real.rpow_zero _
  have hc_pos : 0 < 1 + t ^ 2 / ν := by positivity
  have hc : (1 + t ^ 2 / ν) ^ ((ν + 1) / 2) * (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2) = 1 := by
    rw [← Real.rpow_add hc_pos]; ring_nf; exact Real.rpow_zero _
  have hnu_ne : √ν ≠ 0 := (Real.sqrt_pos.2 hν).ne'
  have hgam_ne : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hν)).ne'
  have hcancel :
      (1 / 2) * Real.pi ^ (-ν / 2) * √ν * Real.Gamma (ν / 2) *
          (1 + t ^ 2 / ν) ^ ((ν + 1) / 2) *
          ((2 * Real.pi ^ (ν / 2) / (√ν * Real.Gamma (ν / 2))) *
            (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2)) = 1 := by
    calc
      (1 / 2) * Real.pi ^ (-ν / 2) * √ν * Real.Gamma (ν / 2) *
          (1 + t ^ 2 / ν) ^ ((ν + 1) / 2) *
          ((2 * Real.pi ^ (ν / 2) / (√ν * Real.Gamma (ν / 2))) *
            (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2)) =
          (Real.pi ^ (-ν / 2) * Real.pi ^ (ν / 2)) *
            ((1 + t ^ 2 / ν) ^ ((ν + 1) / 2) * (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2)) *
            ((√ν * Real.Gamma (ν / 2)) / (√ν * Real.Gamma (ν / 2))) := by ring
      _ = 1 := by rw [hpi, hc, div_self (mul_ne_zero hnu_ne hgam_ne)]; ring
  calc
    (1 / 2) * Real.pi ^ (-ν / 2) * √ν * Real.Gamma (ν / 2) *
        (1 + t ^ 2 / ν) ^ ((ν + 1) / 2) *
        (2 * Real.pi ^ (ν / 2) / (√ν * Real.Gamma (ν / 2)) *
          (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2) * (2 * Real.pi) ^ (-(ν + 1) / 2) *
          Real.exp (-lam ^ 2 / 2) * noncentralTRadialMoment ν (lam * noncentralTPsi ν t)) =
        ((1 / 2) * Real.pi ^ (-ν / 2) * √ν * Real.Gamma (ν / 2) *
          (1 + t ^ 2 / ν) ^ ((ν + 1) / 2) *
          ((2 * Real.pi ^ (ν / 2) / (√ν * Real.Gamma (ν / 2))) *
            (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2))) *
          ((2 * Real.pi) ^ (-(ν + 1) / 2) * Real.exp (-lam ^ 2 / 2) *
            noncentralTRadialMoment ν (lam * noncentralTPsi ν t)) := by ring
    _ = (2 * Real.pi) ^ (-(ν + 1) / 2) * Real.exp (-lam ^ 2 / 2) *
          noncentralTRadialMoment ν (lam * noncentralTPsi ν t) := by rw [hcancel, one_mul]

/-- Continuity of `noncentralTPDFReal ν lam` on `ℝ` for `0 < ν`. -/
theorem continuous_noncentralTPDFReal {ν : ℝ} (hν : 0 < ν) (lam : ℝ) :
    Continuous (noncentralTPDFReal ν lam) := by
  have heq : noncentralTPDFReal ν lam = fun t ↦
      (2 * Real.pi ^ (ν / 2) / (√ν * Real.Gamma (ν / 2))) *
        (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2) *
        (2 * Real.pi) ^ (-(ν + 1) / 2) *
        Real.exp (-lam ^ 2 / 2) *
        noncentralTRadialMoment ν (lam * noncentralTPsi ν t) :=
    funext (noncentralTPDFReal_eq_radialMoment hν lam)
  rw [heq]
  have h1 : Continuous fun t : ℝ ↦ (1 + t ^ 2 / ν) ^ (-(ν + 1) / 2) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  have h2 : Continuous fun t : ℝ ↦ noncentralTRadialMoment ν (lam * noncentralTPsi ν t) :=
    (continuous_noncentralTRadialMoment ν).comp
      (continuous_const.mul (continuous_noncentralTPsi hν))
  exact (((continuous_const.mul h1).mul continuous_const).mul continuous_const).mul h2

/-- At zero noncentrality (`lam = 0`), `noncentralTPDFReal ν 0` coincides pointwise with the
central Student-`t` density `studentTPDFReal ν` for `0 < ν`. -/
@[simp]
theorem noncentralTPDFReal_zero_noncentrality {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    noncentralTPDFReal ν 0 t = studentTPDFReal ν t := by
  rw [noncentralTPDFReal_eq_radialMoment hν 0 t, studentTPDFReal_of_pos hν t]
  simp only [neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, mul_one, zero_mul,
    noncentralTRadialMoment_zero (by linarith : -1 < ν)]
  have hpow2 :
      2 * Real.pi ^ (ν / 2) * (2 * Real.pi) ^ (-(ν + 1) / 2) * 2 ^ ((ν - 1) / 2) =
        (√Real.pi)⁻¹ := by
    rw [Real.mul_rpow zero_le_two Real.pi_pos.le]
    have h2 : 2 * (2 : ℝ) ^ (-(ν + 1) / 2) * 2 ^ ((ν - 1) / 2) = 1 := by
      calc
        2 * (2 : ℝ) ^ (-(ν + 1) / 2) * 2 ^ ((ν - 1) / 2) =
            (2 : ℝ) ^ (1 : ℝ) * 2 ^ (-(ν + 1) / 2) * 2 ^ ((ν - 1) / 2) := by simp
        _ = 1 := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; ring_nf; exact Real.rpow_zero _
    have hpi : Real.pi ^ (ν / 2) * Real.pi ^ (-(ν + 1) / 2) = (√Real.pi)⁻¹ := by
      rw [← Real.rpow_add Real.pi_pos, show ν / 2 + -(ν + 1) / 2 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow]
    calc
      2 * Real.pi ^ (ν / 2) * (2 ^ (-(ν + 1) / 2) * Real.pi ^ (-(ν + 1) / 2)) *
          2 ^ ((ν - 1) / 2) =
          (2 * 2 ^ (-(ν + 1) / 2) * 2 ^ ((ν - 1) / 2)) *
            (Real.pi ^ (ν / 2) * Real.pi ^ (-(ν + 1) / 2)) := by ring
      _ = (√Real.pi)⁻¹ := by rw [h2, hpi, one_mul]
  have hsqrt_nupi : √(ν * Real.pi) = √ν * √Real.pi := Real.sqrt_mul hν.le Real.pi
  have hexp_eq : -(ν + 1) / 2 = -((ν + 1) / 2) := by ring
  rw [hsqrt_nupi, hexp_eq]
  have hnu_ne : √ν ≠ 0 := (Real.sqrt_pos.2 hν).ne'
  have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hgam_ne : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hν)).ne'
  calc
    2 * Real.pi ^ (ν / 2) / (√ν * Real.Gamma (ν / 2)) * (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) *
        (2 * Real.pi) ^ (-((ν + 1) / 2)) *
        (2 ^ ((ν - 1) / 2) * Real.Gamma ((ν + 1) / 2)) =
        (2 * Real.pi ^ (ν / 2) * (2 * Real.pi) ^ (-(ν + 1) / 2) * 2 ^ ((ν - 1) / 2)) *
          (Real.Gamma ((ν + 1) / 2) / (√ν * Real.Gamma (ν / 2)) *
            (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2))) := by rw [hexp_eq]; ring
    _ = Real.Gamma ((ν + 1) / 2) / (√ν * √Real.pi * Real.Gamma (ν / 2)) *
          (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) := by rw [hpow2]; field_simp

/-- **Exact likelihood-ratio cancellation formula.**
For `0 < ν` and all `lam₀, lamPlus, t : ℝ`, all `t`-dependent Student prefactors cancel from the
noncentral-`t` density ratio, leaving only the ratio of `noncentralTRadialMoment ν` values. -/
theorem noncentralTPDFReal_div_eq_radialMoment {ν : ℝ} (hν : 0 < ν) (lam₀ lamPlus t : ℝ) :
    noncentralTPDFReal ν lamPlus t / noncentralTPDFReal ν lam₀ t =
      Real.exp (-(lamPlus ^ 2 - lam₀ ^ 2) / 2) *
        (noncentralTRadialMoment ν (lamPlus * noncentralTPsi ν t) /
          noncentralTRadialMoment ν (lam₀ * noncentralTPsi ν t)) := by
  have hq : bhowmikKingPrefactor ν t ≠ 0 := (bhowmikKingPrefactor_pos hν t).ne'
  have h2pi : (2 * Real.pi) ^ (-(ν + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [← mul_div_mul_left (noncentralTPDFReal ν lamPlus t) (noncentralTPDFReal ν lam₀ t) hq,
    bhowmikKingPrefactor_mul_noncentralTPDFReal hν lamPlus t,
    bhowmikKingPrefactor_mul_noncentralTPDFReal hν lam₀ t,
    mul_assoc ((2 * Real.pi) ^ (-(ν + 1) / 2)),
    mul_assoc ((2 * Real.pi) ^ (-(ν + 1) / 2)),
    mul_div_mul_left _ _ h2pi, mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- Specialization of the noncentral-`t` likelihood ratio at central baseline `lam₀ = 0`. -/
theorem noncentralTPDFReal_div_studentTPDFReal {ν : ℝ} (hν : 0 < ν) (lamPlus t : ℝ) :
    noncentralTPDFReal ν lamPlus t / studentTPDFReal ν t =
      Real.exp (-lamPlus ^ 2 / 2) *
        (noncentralTRadialMoment ν (lamPlus * noncentralTPsi ν t) /
          noncentralTRadialMoment ν 0) := by
  rw [← noncentralTPDFReal_zero_noncentrality hν t, noncentralTPDFReal_div_eq_radialMoment hν 0]
  simp

/-- Asymptotic limit of the noncentral-`t` likelihood ratio as `t → +∞` (`ψ_ν(t) → 1`). -/
theorem tendsto_noncentralTPDFReal_div_atTop {ν : ℝ} (hν : 0 < ν) (lam₀ lamPlus : ℝ) :
    Tendsto (fun t ↦ noncentralTPDFReal ν lamPlus t / noncentralTPDFReal ν lam₀ t) atTop
      (𝓝 (Real.exp (-(lamPlus ^ 2 - lam₀ ^ 2) / 2) *
        (noncentralTRadialMoment ν lamPlus / noncentralTRadialMoment ν lam₀))) := by
  simp_rw [noncentralTPDFReal_div_eq_radialMoment hν lam₀ lamPlus]
  have hnum : Tendsto (fun t ↦ noncentralTRadialMoment ν (lamPlus * noncentralTPsi ν t)) atTop
      (𝓝 (noncentralTRadialMoment ν lamPlus)) := by
    simpa only [Function.comp_def, mul_one] using
      (continuous_noncentralTRadialMoment ν).continuousAt.tendsto.comp
        ((tendsto_noncentralTPsi_atTop hν).const_mul lamPlus)
  have hden : Tendsto (fun t ↦ noncentralTRadialMoment ν (lam₀ * noncentralTPsi ν t)) atTop
      (𝓝 (noncentralTRadialMoment ν lam₀)) := by
    simpa only [Function.comp_def, mul_one] using
      (continuous_noncentralTRadialMoment ν).continuousAt.tendsto.comp
        ((tendsto_noncentralTPsi_atTop hν).const_mul lam₀)
  exact (hnum.div hden (noncentralTRadialMoment_pos (by linarith) lam₀).ne').const_mul _

/-- Asymptotic limit of the noncentral-`t` likelihood ratio as `t → -∞` (`ψ_ν(t) → -1`). -/
theorem tendsto_noncentralTPDFReal_div_atBot {ν : ℝ} (hν : 0 < ν) (lam₀ lamPlus : ℝ) :
    Tendsto (fun t ↦ noncentralTPDFReal ν lamPlus t / noncentralTPDFReal ν lam₀ t) atBot
      (𝓝 (Real.exp (-(lamPlus ^ 2 - lam₀ ^ 2) / 2) *
        (noncentralTRadialMoment ν (-lamPlus) / noncentralTRadialMoment ν (-lam₀)))) := by
  simp_rw [noncentralTPDFReal_div_eq_radialMoment hν lam₀ lamPlus]
  have hnum : Tendsto (fun t ↦ noncentralTRadialMoment ν (lamPlus * noncentralTPsi ν t)) atBot
      (𝓝 (noncentralTRadialMoment ν (-lamPlus))) := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (continuous_noncentralTRadialMoment ν).continuousAt.tendsto.comp
        ((tendsto_noncentralTPsi_atBot hν).const_mul lamPlus)
  have hden : Tendsto (fun t ↦ noncentralTRadialMoment ν (lam₀ * noncentralTPsi ν t)) atBot
      (𝓝 (noncentralTRadialMoment ν (-lam₀))) := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (continuous_noncentralTRadialMoment ν).continuousAt.tendsto.comp
        ((tendsto_noncentralTPsi_atBot hν).const_mul lam₀)
  exact (hnum.div hden (noncentralTRadialMoment_pos (by linarith) (-lam₀)).ne').const_mul _

end Papers.arxiv_2502_04208
