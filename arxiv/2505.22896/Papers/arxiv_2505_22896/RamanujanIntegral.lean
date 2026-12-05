module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. D. George, C. Vignat, "Exploring
   Integration by Differentiation", arXiv:2505.22896, https://arxiv.org/abs/2505.22896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.JumpCalculus
public import PaperLib.Analysis.Complex.SokhotskiLimit
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2505_22896.LaplaceFourier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Applications: Dirichlet Sine Integral and Ramanujan's Integral

Formalizes Section 2 of R. D. George and C. Vignat, "Exploring Integration by Differentiation"
(`arXiv:2505.22896`, `paper2.tex:141-300`):

1. **Dirichlet sine integral** (`paper2.tex:145-188`): `∫_0^∞ sin(x)/x dx = π / 2`, Kempf et al.'s
   `Complex.log` shift proof (`1 < y`), Laplace regularization `arctan(1/y) = π/2 - arctan y`
   (`y > 0`), its `y → 0⁺` limit, and the alternative evaluation via `-Im log(y - i)`.
2. **Ramanujan's integral `I_{n,p}`** (`paper2.tex:194-299`): convergence, Berndt's recurrence,
   exact midpoint-Heaviside sum via `Real.balancedHeaviside` (`n : ℕ, p : ℝ`), right-continuous
   `heavisideStep` coincidence off jump points, jump-point counterexamples (`p = ±1/2`,
   non-integrability for `n < 0`), Ramanujan's Gamma formula `\eqref{Inp}` (`n : ℕ, p : ℤ`), and
   the Schwartz Fourier–Heaviside justification.

## Main declarations

* `Papers.«arxiv-2505.22896».dirichlet_integral_eq_pi_div_two`,
  `Papers.«arxiv-2505.22896».dirichlet_sineIntegral_eq_pi_div_two`
* `Papers.«arxiv-2505.22896».pseudoDiffOp_clog_shift_I`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_clog_shift_neg_I`,
  `Papers.«arxiv-2505.22896».kempf_dirichlet_pseudoDiffOp_clog`,
  `Papers.«arxiv-2505.22896».clog_sub_clog_div_two_I_eq_arctan_inv`,
  `Papers.«arxiv-2505.22896».clog_sub_clog_div_two_I_eq_pi_div_two_sub_arctan`,
  `Papers.«arxiv-2505.22896».integral_Ioi_sin_div_mul_exp_neg`,
  `Papers.«arxiv-2505.22896».tendsto_clog_sub_clog_div_two_I_nhdsGT_zero`,
  `Papers.«arxiv-2505.22896».tendsto_integral_Ioi_sin_div_mul_exp_neg_nhdsGT_zero`
* `Papers.«arxiv-2505.22896».integral_Ioi_cexp_neg_mul_sub_I`,
  `Papers.«arxiv-2505.22896».integral_Ioi_sin_mul_exp_neg`,
  `Papers.«arxiv-2505.22896».hasDerivAt_neg_im_clog_sub_I`,
  `Papers.«arxiv-2505.22896».neg_im_clog_sub_I_eq_integral_Ioi`,
  `Papers.«arxiv-2505.22896».neg_im_clog_neg_I`
* `Papers.«arxiv-2505.22896».ramanujanIntegral`,
  `Papers.«arxiv-2505.22896».tendsto_ramanujanIntegral`,
  `Papers.«arxiv-2505.22896».ramanujanIntegral_succ`,
  `Papers.«arxiv-2505.22896».ramanujanIntegral_eq_balancedHeaviside_sum`,
  `Papers.«arxiv-2505.22896».ramanujanIntegral_eq_heavisideStep_sum_of_ne_zero`,
  `Papers.«arxiv-2505.22896».not_ramanujanIntegral_eq_heavisideStep_at_half`,
  `Papers.«arxiv-2505.22896».not_ramanujanIntegral_eq_heavisideStep_at_neg_half`,
  `Papers.«arxiv-2505.22896».not_intervalIntegrable_sin_inv_div`,
  `Papers.«arxiv-2505.22896».ramanujanIntegral_int_eq_gamma`
* `Papers.«arxiv-2505.22896».heavisideShift`,
  `Papers.«arxiv-2505.22896».schwartz_fourier_dirac_heaviside_pairing`,
  `Papers.«arxiv-2505.22896».ramanujan_schwartz_fourier_heaviside`,
  `Papers.«arxiv-2505.22896».integral_ramanujanIntegral_mul_schwartz`

## Source correspondence

* `paper2.tex` Section 2 (`L141-300`), `\label{Inp}` (`L203`).

## Formalization notes

* `paper2.tex:228-231` defines `H(0) = 1`, which fails at the half-integer jump points
  `p = k - n - 1/2` (`not_ramanujanIntegral_eq_heavisideStep_at_half`,
  `not_ramanujanIntegral_eq_heavisideStep_at_neg_half`); repaired via `Real.balancedHeaviside`
  (`H(0) = 1/2`).
* `paper2.tex:197, 219` states `n` is an integer, whereas `n ≥ 0` is required for convergence
  near `0` (`not_intervalIntegrable_sin_inv_div`).
-/

public section

namespace Papers.arxiv_2505_22896

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal FourierTransform LineDeriv NNReal Nat Real SchwartzMap

/-! ### Section 2.1: Classic Dirichlet trigonometric integral -/

section DirichletIntegral

/-- **Dirichlet sine integral** (`paper2.tex:148`): `∫_0^R sin(x)/x dx → π / 2` as `R → ∞`. -/
theorem dirichlet_integral_eq_pi_div_two :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x / x) atTop (𝓝 (Real.pi / 2)) :=
  TauCeti.Contour.tendsto_integral_sin_div_atTop

/-- `Real.sineIntegral` variant of the Dirichlet sine integral. -/
theorem dirichlet_sineIntegral_eq_pi_div_two :
    Tendsto Real.sineIntegral atTop (𝓝 (Real.pi / 2)) :=
  Real.tendsto_sineIntegral_atTop

private lemma hasFPowerSeriesOnBall_clog_of_one_lt {y : ℝ} (hy : 1 < y) :
    ∃ (R : ℝ≥0) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      1 < (R : ℝ) ∧ HasFPowerSeriesOnBall Complex.log p (y : ℂ) R := by
  let R : ℝ≥0 := ⟨(1 + y) / 2, by positivity⟩
  have hR1 : (1 : ℝ) < R := by change 1 < (1 + y) / 2; linarith
  have hRy : (R : ℝ) < y := by change (1 + y) / 2 < y; linarith
  refine ⟨R, cauchyPowerSeries Complex.log (y : ℂ) R, hR1,
    DifferentiableOn.hasFPowerSeriesOnBall (fun z hz ↦ ?_) (lt_trans zero_lt_one hR1)⟩
  have hre : 0 < z.re := by
    have hnorm : ‖z - (y : ℂ)‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hsub : (y : ℝ) - z.re ≤ ‖z - (y : ℂ)‖ := by
      have := Complex.abs_re_le_norm ((y : ℂ) - z); rw [norm_sub_rev] at this
      simpa [Complex.sub_re, Complex.ofReal_re] using (le_abs_self _).trans this
    linarith
  exact (Complex.differentiableAt_log
    (by rw [Complex.slitPlane_eq_union]; exact Or.inl hre)).differentiableWithinAt

private lemma mem_eball_zero_of_norm_eq_one (a : ℂ) (ha : ‖a‖ = 1) {R : ℝ≥0} (hR : 1 < (R : ℝ)) :
    a ∈ Metric.eball (0 : ℂ) R := by
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
  exact_mod_cast (by simpa [ha] using hR : (‖a‖ : ℝ) < R)

/-- Kempf et al.'s exponential shift on `Complex.log` (`paper2.tex:161`):
for `1 < y`, `e^{-i ∂_y} log(y) = log(y - i)`. -/
theorem pseudoDiffOp_clog_shift_I {y : ℝ} (hy : 1 < y) :
    pseudoDiffOp (fun n : ℕ ↦ Complex.I ^ n / (n ! : ℂ)) Complex.log (y : ℂ) =
      Complex.log ((y : ℂ) - Complex.I) := by
  obtain ⟨R, p, hR1, hp⟩ := hasFPowerSeriesOnBall_clog_of_one_lt hy
  exact pseudoDiffOp_cexp_shift hp (mem_eball_zero_of_norm_eq_one (-Complex.I) (by simp) hR1)

/-- Kempf et al.'s exponential shift on `Complex.log` with `-i` (`paper2.tex:161`):
for `1 < y`, `e^{+i ∂_y} log(y) = log(y + i)`. -/
theorem pseudoDiffOp_clog_shift_neg_I {y : ℝ} (hy : 1 < y) :
    pseudoDiffOp (fun n : ℕ ↦ (-Complex.I) ^ n / (n ! : ℂ)) Complex.log (y : ℂ) =
      Complex.log ((y : ℂ) + Complex.I) := by
  obtain ⟨R, p, hR1, hp⟩ := hasFPowerSeriesOnBall_clog_of_one_lt hy
  simpa [sub_neg_eq_add] using
    pseudoDiffOp_cexp_shift hp (mem_eball_zero_of_norm_eq_one (-(-Complex.I)) (by simp) hR1)

/-- Combined Kempf et al. operator evaluation (`paper2.tex:161-162`) for `1 < y`. -/
theorem kempf_dirichlet_pseudoDiffOp_clog {y : ℝ} (hy : 1 < y) :
    (-1 / (2 * Complex.I)) *
        (pseudoDiffOp (fun n : ℕ ↦ Complex.I ^ n / (n ! : ℂ)) Complex.log (y : ℂ) -
          pseudoDiffOp (fun n : ℕ ↦ (-Complex.I) ^ n / (n ! : ℂ)) Complex.log (y : ℂ)) =
      (Complex.log ((y : ℂ) + Complex.I) - Complex.log ((y : ℂ) - Complex.I)) /
        (2 * Complex.I) := by
  rw [pseudoDiffOp_clog_shift_I hy, pseudoDiffOp_clog_shift_neg_I hy]; ring

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz; exact hz.false
  have hmem := Real.arcsin_mem_Icc (z.im / ‖z‖)
  rw [← Complex.arg_of_re_nonneg hz.le] at hmem
  have hcos : Real.cos z.arg ≠ 0 := by
    rw [Complex.cos_arg hz0]; exact div_ne_zero hz.ne' (norm_ne_zero_iff.mpr hz0)
  have hlt1 : -(Real.pi / 2) < z.arg := lt_of_le_of_ne hmem.1 fun h ↦
    hcos (by rw [← h, Real.cos_neg, Real.cos_pi_div_two])
  have hlt2 : z.arg < Real.pi / 2 := lt_of_le_of_ne hmem.2 fun h ↦
    hcos (by rw [h, Real.cos_pi_div_two])
  exact (Real.arctan_eq_of_tan_eq (Complex.tan_arg z) ⟨hlt1, hlt2⟩).symm

/-- For all `y > 0`, `(log(y + i) - log(y - i)) / (2i) = arctan(1 / y)`. -/
theorem clog_sub_clog_div_two_I_eq_arctan_inv {y : ℝ} (hy : 0 < y) :
    (Complex.log ((y : ℂ) + Complex.I) - Complex.log ((y : ℂ) - Complex.I)) /
        (2 * Complex.I) =
      ((Real.arctan (1 / y) : ℝ) : ℂ) := by
  have hnorm : ‖(y : ℂ) - Complex.I‖ = ‖(y : ℂ) + Complex.I‖ := by
    rw [show (y : ℂ) - Complex.I = starRingEnd ℂ ((y : ℂ) + Complex.I) by
      simp [sub_eq_add_neg], Complex.norm_conj]
  have harg1 : ((y : ℂ) + Complex.I).arg = Real.arctan (1 / y) := by
    simpa [one_div] using arg_eq_arctan_of_re_pos (z := (y : ℂ) + Complex.I) (by simpa using hy)
  have harg2 : ((y : ℂ) - Complex.I).arg = -Real.arctan (1 / y) := by
    simpa [neg_div, Real.arctan_neg, one_div] using
      arg_eq_arctan_of_re_pos (z := (y : ℂ) - Complex.I) (by simpa using hy)
  have hdiff : Complex.log ((y : ℂ) + Complex.I) - Complex.log ((y : ℂ) - Complex.I) =
      ((2 * Real.arctan (1 / y) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.log, Complex.log, hnorm, harg1, harg2]; push_cast; ring
  rw [hdiff]; field_simp [(by simp : (2 * Complex.I : ℂ) ≠ 0)]; push_cast; ring

/-- For all `y > 0`, `(log(y + i) - log(y - i)) / (2i) = π / 2 - arctan y`. -/
theorem clog_sub_clog_div_two_I_eq_pi_div_two_sub_arctan {y : ℝ} (hy : 0 < y) :
    (Complex.log ((y : ℂ) + Complex.I) - Complex.log ((y : ℂ) - Complex.I)) /
        (2 * Complex.I) =
      ((Real.pi / 2 - Real.arctan y : ℝ) : ℂ) := by
  rw [clog_sub_clog_div_two_I_eq_arctan_inv hy, one_div, Real.arctan_inv_of_pos hy]

private lemma integrableOn_sin_div_mul_exp_neg {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x : ℝ ↦ (Real.sin x / x) * Real.exp (-(x * y))) (Ioi 0) := by
  have hexp : IntegrableOn (fun x : ℝ ↦ Real.exp (-(y * x))) (Ioi 0) := by
    simpa [pow_zero, one_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hy
  refine hexp.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hbound : |Real.sin x / x| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.mpr (mem_Ioi.mp hx).ne')]; exact Real.abs_sin_le_abs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm x y]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hbound

private lemma hasDerivAt_integral_Ioi_sin_div_mul_exp_neg {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ ∫ x in Ioi (0 : ℝ), (Real.sin x / x) * Real.exp (-(x * u)))
      (-((1 + y ^ 2)⁻¹)) y := by
  let ε : ℝ := y / 2
  have hball : Metric.ball y ε ∈ 𝓝 y :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))
  have hpos : ∀ u ∈ Metric.ball y ε, y / 2 < u := fun u hu ↦ by
    linarith [(abs_lt.mp (by simpa [Real.dist_eq, ε] using hu : |u - y| < y / 2)).1]
  have hF_meas : ∀ᶠ u in 𝓝 y, AEStronglyMeasurable
      (fun x : ℝ ↦ (Real.sin x / x) * Real.exp (-(x * u))) (volume.restrict (Ioi 0)) := by
    filter_upwards [hball] with u hu
    exact (integrableOn_sin_div_mul_exp_neg
      (lt_trans (half_pos hy) (hpos u hu))).aestronglyMeasurable
  have hB_int : Integrable (fun x : ℝ ↦ Real.exp (-((y / 2) * x))) (volume.restrict (Ioi 0)) := by
    simpa [IntegrableOn, pow_zero, one_mul] using
      TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (half_pos hy)
  have h_bound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ u ∈ Metric.ball y ε,
      ‖-(Real.sin x * Real.exp (-(x * u)))‖ ≤ Real.exp (-((y / 2) * x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hu
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one x)).trans
      (Real.exp_le_exp.mpr (by nlinarith [(mem_Ioi.mp hx).le, hpos u hu]))
  have h_diff : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ u ∈ Metric.ball y ε,
      HasDerivAt (fun t : ℝ ↦ (Real.sin x / x) * Real.exp (-(x * t)))
        (-(Real.sin x * Real.exp (-(x * u)))) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u _
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(x * t))) (Real.exp (-(x * u)) * (-x)) u := by
      simpa [neg_mul] using ((hasDerivAt_id u).const_mul x).neg.exp
    convert hd.const_mul (Real.sin x / x) using 1; field_simp [(mem_Ioi.mp hx).ne']
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas
    (integrableOn_sin_div_mul_exp_neg hy) (by fun_prop) h_bound hB_int h_diff
  have hval : ∫ x in Ioi (0 : ℝ), -(Real.sin x * Real.exp (-(x * y))) = -((1 + y ^ 2)⁻¹) := by
    rw [integral_neg, show (fun x : ℝ ↦ Real.sin x * Real.exp (-(x * y))) =
      fun x ↦ Real.exp (-(x * y)) * Real.sin x from funext fun x ↦ mul_comm _ _,
      TauCeti.integral_Ioi_exp_neg_mul_mul_sin hy, one_div]
  simpa only [hval] using hd_int.2

/-- Exact Laplace regularization of the Dirichlet integral for all `y > 0`:
`∫_0^∞ (sin x / x) e^{-x y} dx = arctan (1 / y)`. -/
theorem integral_Ioi_sin_div_mul_exp_neg {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioi (0 : ℝ), (Real.sin x / x) * Real.exp (-(x * y)) = Real.arctan (1 / y) := by
  let F : ℝ → ℝ := fun u ↦ ∫ x in Ioi (0 : ℝ), (Real.sin x / x) * Real.exp (-(x * u))
  let G : ℝ → ℝ := fun u ↦ Real.pi / 2 - Real.arctan u
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ F t - G t) 0 u := fun u hu ↦ by
    have h2 : HasDerivAt (fun t ↦ Real.pi / 2 - Real.arctan t) (-((1 + u ^ 2)⁻¹)) u := by
      convert (hasDerivAt_const u (Real.pi / 2)).sub (Real.hasDerivAt_arctan' u) using 1
      ring
    convert (hasDerivAt_integral_Ioi_sin_div_mul_exp_neg hu).sub h2 using 1
    ring
  have hconst : ∀ u ∈ Ioi (0 : ℝ), F u - G u = F y - G y := fun u hu ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderiv t ht).deriv) hu hy
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    calc ‖F u‖ ≤ ∫ x in Ioi (0 : ℝ), ‖(Real.sin x / x) * Real.exp (-(x * u))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(u * x)) := by
          refine setIntegral_mono_on (integrableOn_sin_div_mul_exp_neg hu).norm
            (by simpa [pow_zero, one_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hu)
            measurableSet_Ioi fun x hx ↦ ?_
          have hbound : |Real.sin x / x| ≤ 1 := by
            rw [abs_div, div_le_one (abs_pos.mpr (mem_Ioi.mp hx).ne')]; exact Real.abs_sin_le_abs
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm x u]
          exact mul_le_of_le_one_left (Real.exp_pos _).le hbound
      _ = u⁻¹ := by simpa [pow_zero, one_mul] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hu
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    simpa [G, sub_self] using (tendsto_const_nhds (x := Real.pi / 2)).sub
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  have hev : (fun u ↦ F u - G u) =ᶠ[atTop] fun _ ↦ F y - G y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; exact hconst u hu
  have h0lim : Tendsto (fun _ : ℝ ↦ F y - G y) atTop (𝓝 0) :=
    (by simpa only [sub_zero] using hF_lim.sub hG_lim :
      Tendsto (fun u ↦ F u - G u) atTop (𝓝 0)).congr' hev
  have hfy : F y = G y := sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h0lim)
  change F y = Real.arctan (1 / y)
  rw [hfy]; simp only [G, one_div, Real.arctan_inv_of_pos hy]

private lemma tendsto_pi_div_two_sub_arctan_nhdsGT_zero :
    Tendsto (fun y : ℝ ↦ Real.pi / 2 - Real.arctan y) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have h : Tendsto Real.arctan (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_arctan.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := Real.pi / 2)).sub h

/-- Right-hand limit `lim_{y → 0⁺} (log(y + i) - log(y - i)) / (2i) = π / 2` (`paper2.tex:166`). -/
theorem tendsto_clog_sub_clog_div_two_I_nhdsGT_zero :
    Tendsto
      (fun y : ℝ ↦ (Complex.log ((y : ℂ) + Complex.I) - Complex.log ((y : ℂ) - Complex.I)) /
        (2 * Complex.I))
      (𝓝[>] 0) (𝓝 ((Real.pi / 2 : ℝ) : ℂ)) := by
  refine ((Complex.continuous_ofReal.tendsto _).comp
    tendsto_pi_div_two_sub_arctan_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (clog_sub_clog_div_two_I_eq_pi_div_two_sub_arctan (mem_Ioi.mp hy)).symm

/-- Right-hand limit `lim_{y → 0⁺} ∫_0^∞ (sin x / x) e^{-xy} dx = π / 2` (`paper2.tex:155-167`). -/
theorem tendsto_integral_Ioi_sin_div_mul_exp_neg_nhdsGT_zero :
    Tendsto (fun y : ℝ ↦ ∫ x in Ioi (0 : ℝ), (Real.sin x / x) * Real.exp (-(x * y)))
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  refine tendsto_pi_div_two_sub_arctan_nhdsGT_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : 0 < y := mem_Ioi.mp hy
  rw [← Real.arctan_inv_of_pos hy0, ← one_div]
  exact (integral_Ioi_sin_div_mul_exp_neg hy0).symm

/-- Alternative evaluation (`paper2.tex:177-178`):
for `y > 0`, `∫_0^∞ e^{-x(y - i)} dx = (y - i)⁻¹`. -/
theorem integral_Ioi_cexp_neg_mul_sub_I {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioi (0 : ℝ), Complex.exp (-(x * ((y : ℂ) - Complex.I))) = ((y : ℂ) - Complex.I)⁻¹ := by
  let w : ℂ := (y : ℂ) - Complex.I
  have hw0 : w ≠ 0 := by intro h; have := congr_arg Complex.re h; simp [w] at this; linarith
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -w⁻¹ * Complex.exp (-(t * w))) (Complex.exp (-(x * w))) x :=
    fun x _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) * w)) (-w) x := by
        simpa [one_mul] using ((hasDerivAt_id x).ofReal_comp.mul_const w).fun_neg
      convert (hd1.cexp).const_mul (-w⁻¹) using 1
      field_simp [hw0]
  have hexp : IntegrableOn (fun x : ℝ ↦ Real.exp (-(y * x))) (Ioi 0) := by
    simpa [pow_zero, one_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hy
  have hint : IntegrableOn (fun x : ℝ ↦ Complex.exp (-(x * w))) (Ioi 0) := by
    refine hexp.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Complex.norm_exp, show (-(x * w)).re = -(y * x) by simp [w]; ring]
  have htend : Tendsto (fun t : ℝ ↦ -w⁻¹ * Complex.exp (-(t * w))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero,
      show (fun t : ℝ ↦ ‖-w⁻¹ * Complex.exp (-(t * w))‖) =
          fun t : ℝ ↦ ‖w⁻¹‖ * Real.exp (-(y * t)) by
        ext t
        rw [norm_mul, norm_neg, Complex.norm_exp,
          show (-(t * w)).re = -(y * t) by simp [w]; ring]]
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hy))).const_mul ‖w⁻¹‖
  simpa [w] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

/-- Alternative evaluation (`paper2.tex:175-179`):
for `y > 0`, `∫_0^∞ sin(x) e^{-xy} dx = Im((y - i)⁻¹) = (1 + y^2)⁻¹`. -/
theorem integral_Ioi_sin_mul_exp_neg {y : ℝ} (hy : 0 < y) :
    (∫ x in Ioi (0 : ℝ), Real.sin x * Real.exp (-(x * y))) =
        Complex.im (((y : ℂ) - Complex.I)⁻¹) ∧
      Complex.im (((y : ℂ) - Complex.I)⁻¹) = (1 + y ^ 2)⁻¹ := by
  have him : Complex.im (((y : ℂ) - Complex.I)⁻¹) = (1 + y ^ 2)⁻¹ := by
    rw [Complex.inv_im, Complex.normSq_apply]; simp; ring
  have heq : (fun x : ℝ ↦ Real.sin x * Real.exp (-(x * y))) =
      fun x : ℝ ↦ Real.exp (-(x * y)) * Real.sin x := funext fun x ↦ mul_comm _ _
  rw [heq, TauCeti.integral_Ioi_exp_neg_mul_mul_sin hy, one_div]
  exact ⟨him.symm, him⟩

/-- Derivative in the alternative approach (`paper2.tex:182`):
for `y > 0`, `d/dy (-Im log(y - i)) = -(1 + y^2)⁻¹`. -/
theorem hasDerivAt_neg_im_clog_sub_I {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ -Complex.im (Complex.log ((t : ℂ) - Complex.I)))
      (-((1 + y ^ 2)⁻¹)) y := by
  have hslit : (y : ℂ) - Complex.I ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union]; exact Or.inl (by simpa using hy)
  have hsub : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - Complex.I) 1 y := by
    simpa using (hasDerivAt_id y).ofReal_comp.sub_const Complex.I
  have hval : Complex.im (1 / ((y : ℂ) - Complex.I)) = (1 + y ^ 2)⁻¹ := by
    rw [one_div, (integral_Ioi_sin_mul_exp_neg hy).2]
  have hd_c : HasDerivAt (fun t : ℝ ↦ Complex.log ((t : ℂ) - Complex.I))
      (1 / ((y : ℂ) - Complex.I)) y := by
    simpa using hsub.clog_real hslit
  rw [hasDerivAt_iff_tendsto_slope] at hd_c ⊢
  have him : Tendsto (fun t : ℝ ↦ -(slope (fun s : ℝ ↦ Complex.log ((s : ℂ) - Complex.I)) y t).im)
      (𝓝[≠] y) (𝓝 (-(1 / ((y : ℂ) - Complex.I)).im)) :=
    (Complex.continuous_im.continuousAt.tendsto.comp hd_c).neg
  rw [hval] at him
  refine him.congr fun t ↦ ?_
  rw [slope_def_module, slope_def_module, smul_eq_mul, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]
  ring

/-- Alternative approach identity (`paper2.tex:182-184`):
for `y > 0`, `-Im log(y - i) = ∫_0^∞ (sin x / x) e^{-xy} dx`. -/
theorem neg_im_clog_sub_I_eq_integral_Ioi {y : ℝ} (hy : 0 < y) :
    -Complex.im (Complex.log ((y : ℂ) - Complex.I)) =
      ∫ x in Ioi (0 : ℝ), (Real.sin x / x) * Real.exp (-(x * y)) := by
  have harg : ((y : ℂ) - Complex.I).arg = -Real.arctan (1 / y) := by
    simpa [neg_div, Real.arctan_neg, one_div] using
      arg_eq_arctan_of_re_pos (z := (y : ℂ) - Complex.I) (by simpa using hy)
  rw [Complex.log_im, harg, neg_neg, integral_Ioi_sin_div_mul_exp_neg hy]

/-- Evaluation at `y = 0` (`paper2.tex:183-184`): `-Im log(-i) = π / 2`. -/
theorem neg_im_clog_neg_I : -Complex.im (Complex.log (-Complex.I)) = Real.pi / 2 := by
  simp [Complex.log_neg_I]

end DirichletIntegral

/-! ### Section 2.2: Ramanujan's integral `I_{n,p}` -/

section RamanujanIntegral

/-- Ramanujan's integral (`paper2.tex:199`):
`I_{n,p} = lim_{R → ∞} ∫_0^R (sin^{2n+1}(x) / x) cos(2 p x) dx`. -/
noncomputable def ramanujanIntegral (n : ℕ) (p : ℝ) : ℝ :=
  limUnder atTop
    (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x ^ (2 * n + 1) / x * Real.cos (2 * p * x))

theorem ramanujanIntegral_def :
    ramanujanIntegral = fun (n : ℕ) (p : ℝ) ↦ limUnder atTop
      (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x ^ (2 * n + 1) / x * Real.cos (2 * p * x)) := by rfl

@[simp]
theorem ramanujanIntegral_apply (n : ℕ) (p : ℝ) :
    ramanujanIntegral n p = limUnder atTop
      (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x ^ (2 * n + 1) / x * Real.cos (2 * p * x)) := by rfl

theorem balancedHeaviside_eq_heavisideStep_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Real.balancedHeaviside x = heavisideStep x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Real.balancedHeaviside_of_neg h, heavisideStep_of_neg h]
  · rw [Real.balancedHeaviside_of_pos h, heavisideStep_of_nonneg h.le]

private lemma intervalIntegrable_ramanujanIntegrand (n : ℕ) (p a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.sin x ^ (2 * n + 1) / x * Real.cos (2 * p * x))
      volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_mul]
  have h1 : |Real.sin x ^ (2 * n + 1) / x| ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [abs_div, abs_pow, pow_succ, mul_div_assoc]
      calc |Real.sin x| ^ (2 * n) * (|Real.sin x| / |x|)
          ≤ 1 ^ (2 * n) * 1 := by
            gcongr
            · exact Real.abs_sin_le_one x
            · exact (div_le_one (abs_pos.mpr hx)).mpr Real.abs_sin_le_abs
        _ = 1 := by norm_num
  exact (mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma intervalIntegrable_sin_mul_div_freq (a c d : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.sin (a * x) / x) volume c d := by
  refine (intervalIntegrable_const (c := |a|)).mono_fun
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  by_cases hx : x = 0
  · simp [hx]
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]; exact Real.abs_sin_le_abs.trans_eq (abs_mul a x)

private lemma tendsto_integral_sin_mul_div_all (a : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin (a * x) / x) atTop
      (𝓝 (if 0 < a then Real.pi / 2 else if a = 0 then 0 else -(Real.pi / 2))) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [ite_eq_right (not_lt.mpr ha.le), ite_eq_right ha.ne]
    refine (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop
      (neg_pos.mpr ha)).neg.congr fun R ↦ ?_
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [neg_mul, Real.sin_neg, neg_div]
  · simp
  · rw [ite_eq_left ha]; exact TauCeti.Contour.tendsto_integral_sin_mul_div_atTop ha

private lemma one_half_mul_sin_lim_eq_balancedHeaviside (a : ℝ) :
    (if 0 < a then Real.pi / 2 else if a = 0 then 0 else -(Real.pi / 2)) =
      Real.pi * (Real.balancedHeaviside a - 1 / 2) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [ite_eq_right (not_lt.mpr ha.le), ite_eq_right ha.ne, Real.balancedHeaviside_of_neg ha]
    ring
  · simp
  · rw [ite_eq_left ha, Real.balancedHeaviside_of_pos ha]; ring

/-- Base case `n = 0` (`paper2.tex:218-235`): convergence and midpoint-Heaviside evaluation of
`∫_0^R (sin x / x) cos(2 p x) dx` for all `p : ℝ`. -/
theorem tendsto_integral_sin_div_mul_cos_atTop (p : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x / x * Real.cos (2 * p * x)) atTop
      (𝓝 ((Real.pi / 2) *
        (Real.balancedHeaviside (p + 1 / 2) - Real.balancedHeaviside (p - 1 / 2)))) := by
  have hcomb := ((tendsto_integral_sin_mul_div_all (1 + 2 * p)).add
    (tendsto_integral_sin_mul_div_all (1 - 2 * p))).const_mul (1 / 2 : ℝ)
  have h1 : Real.balancedHeaviside (1 + 2 * p) = Real.balancedHeaviside (p + 1 / 2) := by
    rw [show 1 + 2 * p = 2 * (p + 1 / 2) by ring, Real.balancedHeaviside_mul_pos_left two_pos]
  have h2 : Real.balancedHeaviside (1 - 2 * p) = 1 - Real.balancedHeaviside (p - 1 / 2) := by
    rw [show 1 - 2 * p = -(2 * (p - 1 / 2)) by ring]
    linarith [Real.balancedHeaviside_add_neg (2 * (p - 1 / 2)),
      Real.balancedHeaviside_mul_pos_left two_pos (p - 1 / 2)]
  have hlim : (1 / 2 : ℝ) *
      ((if 0 < 1 + 2 * p then Real.pi / 2 else if 1 + 2 * p = 0 then 0 else -(Real.pi / 2)) +
        (if 0 < 1 - 2 * p then Real.pi / 2 else if 1 - 2 * p = 0 then 0 else -(Real.pi / 2))) =
      (Real.pi / 2) *
        (Real.balancedHeaviside (p + 1 / 2) - Real.balancedHeaviside (p - 1 / 2)) := by
    rw [one_half_mul_sin_lim_eq_balancedHeaviside (1 + 2 * p),
      one_half_mul_sin_lim_eq_balancedHeaviside (1 - 2 * p), h1, h2]
    ring
  rw [hlim] at hcomb
  refine hcomb.congr fun R ↦ ?_
  rw [← intervalIntegral.integral_add (intervalIntegrable_sin_mul_div_freq (1 + 2 * p) 0 R)
    (intervalIntegrable_sin_mul_div_freq (1 - 2 * p) 0 R), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have htrig : Real.sin ((1 + 2 * p) * x) + Real.sin ((1 - 2 * p) * x) =
      2 * (Real.sin x * Real.cos (2 * p * x)) := by
    rw [show (1 + 2 * p) * x = x + 2 * p * x by ring,
      show (1 - 2 * p) * x = x - 2 * p * x by ring, Real.sin_add, Real.sin_sub]; ring
  calc (1 / 2 : ℝ) * (Real.sin ((1 + 2 * p) * x) / x + Real.sin ((1 - 2 * p) * x) / x)
      = (Real.sin ((1 + 2 * p) * x) + Real.sin ((1 - 2 * p) * x)) / (2 * x) := by ring
    _ = 2 * (Real.sin x * Real.cos (2 * p * x)) / (2 * x) := by rw [htrig]
    _ = Real.sin x / x * Real.cos (2 * p * x) := by ring

private lemma ramanujanIntegrand_step (n : ℕ) (p R : ℝ) :
    ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, Real.sin x ^ (2 * n + 1) / x * Real.cos (2 * p * x)) -
      (1 / 4 : ℝ) *
        (∫ x in (0 : ℝ)..R, Real.sin x ^ (2 * n + 1) / x * Real.cos (2 * (p + 1) * x))) -
      (1 / 4 : ℝ) *
        (∫ x in (0 : ℝ)..R, Real.sin x ^ (2 * n + 1) / x * Real.cos (2 * (p - 1) * x)) =
      ∫ x in (0 : ℝ)..R, Real.sin x ^ (2 * (n + 1) + 1) / x * Real.cos (2 * p * x) := by
  have hi0 := intervalIntegrable_ramanujanIntegrand n p 0 R
  have hip := intervalIntegrable_ramanujanIntegrand n (p + 1) 0 R
  have him := intervalIntegrable_ramanujanIntegrand n (p - 1) 0 R
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi0.const_mul _) (hip.const_mul _),
    ← intervalIntegral.integral_sub ((hi0.const_mul _).sub (hip.const_mul _)) (him.const_mul _)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hcos : Real.cos (2 * (p + 1) * x) + Real.cos (2 * (p - 1) * x) =
      2 * Real.cos (2 * p * x) * Real.cos (2 * x) := by
    rw [show 2 * (p + 1) * x = 2 * p * x + 2 * x by ring,
      show 2 * (p - 1) * x = 2 * p * x - 2 * x by ring, Real.cos_add, Real.cos_sub]; ring
  have hsin2 : Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  have hpow : Real.sin x ^ (2 * (n + 1) + 1) = Real.sin x ^ (2 * n + 1) * Real.sin x ^ 2 := by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add]
  calc (1 / 2) * (Real.sin x ^ (2 * n + 1) / x * Real.cos (2 * p * x)) -
        (1 / 4) * (Real.sin x ^ (2 * n + 1) / x * Real.cos (2 * (p + 1) * x)) -
        (1 / 4) * (Real.sin x ^ (2 * n + 1) / x * Real.cos (2 * (p - 1) * x))
      = (Real.sin x ^ (2 * n + 1) / x) * ((1 / 2) * Real.cos (2 * p * x) -
          (1 / 4) * (Real.cos (2 * (p + 1) * x) + Real.cos (2 * (p - 1) * x))) := by ring
    _ = (Real.sin x ^ (2 * n + 1) / x) *
          ((1 / 2) * Real.cos (2 * p * x) -
            (1 / 4) * (2 * Real.cos (2 * p * x) * Real.cos (2 * x))) := by rw [hcos]
    _ = (Real.sin x ^ (2 * n + 1) * ((1 - Real.cos (2 * x)) / 2)) / x *
          Real.cos (2 * p * x) := by ring
    _ = Real.sin x ^ (2 * (n + 1) + 1) / x * Real.cos (2 * p * x) := by rw [← hsin2, ← hpow]

/-- Convergence of `ramanujanIntegral n p` for all `n : ℕ` and `p : ℝ`. -/
theorem tendsto_ramanujanIntegral (n : ℕ) (p : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x ^ (2 * n + 1) / x * Real.cos (2 * p * x))
      atTop (𝓝 (ramanujanIntegral n p)) := by
  suffices h : ∃ L : ℝ, Tendsto
      (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x ^ (2 * n + 1) / x * Real.cos (2 * p * x))
      atTop (𝓝 L) by
    obtain ⟨L, hL⟩ := h; rwa [ramanujanIntegral_apply, hL.limUnder_eq]
  induction n generalizing p with
  | zero => exact ⟨_, (tendsto_integral_sin_div_mul_cos_atTop p).congr fun R ↦ by simp⟩
  | succ n ih =>
    obtain ⟨_, hL0⟩ := ih p; obtain ⟨_, hLp⟩ := ih (p + 1); obtain ⟨_, hLm⟩ := ih (p - 1)
    exact ⟨_, (((hL0.const_mul (1 / 2 : ℝ)).sub (hLp.const_mul (1 / 4 : ℝ))).sub
      (hLm.const_mul (1 / 4 : ℝ))).congr fun R ↦ ramanujanIntegrand_step n p R⟩

/-- Base case value of `ramanujanIntegral 0 p`. -/
theorem ramanujanIntegral_zero (p : ℝ) :
    ramanujanIntegral 0 p =
      (Real.pi / 2) *
        (Real.balancedHeaviside (p + 1 / 2) - Real.balancedHeaviside (p - 1 / 2)) :=
  tendsto_nhds_unique (by simpa using tendsto_ramanujanIntegral 0 p)
    (tendsto_integral_sin_div_mul_cos_atTop p)

/-- Berndt's recurrence (`paper2.tex:214`) for all `n : ℕ` and `p : ℝ`. -/
theorem ramanujanIntegral_succ (n : ℕ) (p : ℝ) :
    ramanujanIntegral (n + 1) p =
      (1 / 2) * ramanujanIntegral n p - (1 / 4) * ramanujanIntegral n (p + 1) -
        (1 / 4) * ramanujanIntegral n (p - 1) :=
  tendsto_nhds_unique (tendsto_ramanujanIntegral (n + 1) p) <|
    ((((tendsto_ramanujanIntegral n p).const_mul (1 / 2 : ℝ)).sub
      ((tendsto_ramanujanIntegral n (p + 1)).const_mul (1 / 4 : ℝ))).sub
      ((tendsto_ramanujanIntegral n (p - 1)).const_mul (1 / 4 : ℝ))).congr fun R ↦
        ramanujanIntegrand_step n p R

private lemma sum_choose_succ_eq (N : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (N + 2), (Nat.choose (N + 1) j : ℝ) * g j =
      ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * g j +
        ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * g (j + 1) := by
  rw [Finset.sum_range_succ']; simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsplit : ∑ j ∈ Finset.range (N + 1), (Nat.choose (N + 1) (j + 1) : ℝ) * g (j + 1) =
      ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * g (j + 1) +
        ∑ j ∈ Finset.range (N + 1), (Nat.choose N (j + 1) : ℝ) * g (j + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add]; ring
  have hshift : g 0 + ∑ j ∈ Finset.range (N + 1), (Nat.choose N (j + 1) : ℝ) * g (j + 1) =
      ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * g j := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N), Nat.cast_zero,
      zero_mul, add_zero]
    symm; rw [Finset.sum_range_succ']; simp [Nat.choose_zero_right]; ring
  rw [hsplit]; linarith

private lemma sum_choose_add_two_eq (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * f j =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * f j +
        2 * ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * f (j + 1) +
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * f (j + 2) := by
  rw [sum_choose_succ_eq (m + 1) f, sum_choose_succ_eq m f,
    sum_choose_succ_eq m (fun j ↦ f (j + 1))]; ring

/-- Exact midpoint-Heaviside evaluation of `I_{n,p}` for all `n : ℕ` and `p : ℝ`
(`paper2.tex:224, 282`, using `Real.balancedHeaviside` so the jump discontinuities hold too). -/
theorem ramanujanIntegral_eq_balancedHeaviside_sum (n : ℕ) (p : ℝ) :
    ramanujanIntegral n p =
      ((-1 : ℝ) ^ n * Real.pi / (2 : ℝ) ^ (2 * n + 1)) *
        ∑ k ∈ Finset.range (2 * n + 2),
          (Nat.choose (2 * n + 1) k : ℝ) * (-1 : ℝ) ^ k *
            Real.balancedHeaviside (p + n + 1 / 2 - k) := by
  induction n generalizing p with
  | zero =>
    rw [ramanujanIntegral_zero, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, pow_zero, pow_one, mul_one, mul_neg_one, Nat.cast_zero, add_zero, sub_zero,
      one_mul]
    rw [show p + 1 / 2 - (1 : ℝ) = p - 1 / 2 by ring]; ring
  | succ n ih =>
    rw [ramanujanIntegral_succ, ih p, ih (p + 1), ih (p - 1)]
    let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * Real.balancedHeaviside (p + (n : ℝ) + 3 / 2 - j)
    have hs0 : ∑ k ∈ Finset.range (2 * n + 2),
        (Nat.choose (2 * n + 1) k : ℝ) * (-1 : ℝ) ^ k *
          Real.balancedHeaviside (p + n + 1 / 2 - k) =
        -∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℝ) * f (k + 1) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [f, pow_succ', Nat.cast_add, Nat.cast_one]
      rw [show p + (n : ℝ) + 3 / 2 - ((k : ℝ) + 1) = p + (n : ℝ) + 1 / 2 - k by ring]; ring
    have hsp : ∑ k ∈ Finset.range (2 * n + 2),
        (Nat.choose (2 * n + 1) k : ℝ) * (-1 : ℝ) ^ k *
          Real.balancedHeaviside (p + 1 + n + 1 / 2 - k) =
        ∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℝ) * f k :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp only [f]
        rw [show p + 1 + (n : ℝ) + 1 / 2 - k = p + (n : ℝ) + 3 / 2 - k by ring]; ring
    have hsm : ∑ k ∈ Finset.range (2 * n + 2),
        (Nat.choose (2 * n + 1) k : ℝ) * (-1 : ℝ) ^ k *
          Real.balancedHeaviside (p - 1 + n + 1 / 2 - k) =
        ∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℝ) * f (k + 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [f, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one, Nat.cast_add,
        Nat.cast_ofNat]
      rw [show p + (n : ℝ) + 3 / 2 - ((k : ℝ) + 2) = p - 1 + (n : ℝ) + 1 / 2 - k by ring]; ring
    have htarget : ∑ k ∈ Finset.range (2 * (n + 1) + 2),
        (Nat.choose (2 * (n + 1) + 1) k : ℝ) * (-1 : ℝ) ^ k *
          Real.balancedHeaviside (p + ↑(n + 1) + 1 / 2 - k) =
        ∑ k ∈ Finset.range (2 * n + 4), (Nat.choose (2 * n + 3) k : ℝ) * f k := by
      rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring, show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [f]
        rw [show p + ((n + 1 : ℕ) : ℝ) + 1 / 2 - k = p + (n : ℝ) + 3 / 2 - k by push_cast; ring]
        ring
    rw [hs0, hsp, hsm, htarget, sum_choose_add_two_eq (2 * n + 1) f,
      show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add, pow_succ']; ring

/-- Away from the jump points `p = k - n - 1/2`, the right-continuous Heaviside formula of
`paper2.tex:224-232` holds verbatim. -/
theorem ramanujanIntegral_eq_heavisideStep_sum_of_ne_zero {n : ℕ} {p : ℝ}
    (hp : ∀ k ∈ Finset.range (2 * n + 2), p + (n : ℝ) + 1 / 2 - k ≠ 0) :
    ramanujanIntegral n p =
      ((-1 : ℝ) ^ n * Real.pi / (2 : ℝ) ^ (2 * n + 1)) *
        ∑ k ∈ Finset.range (2 * n + 2),
          (Nat.choose (2 * n + 1) k : ℝ) * (-1 : ℝ) ^ k * heavisideStep (p + n + 1 / 2 - k) := by
  rw [ramanujanIntegral_eq_balancedHeaviside_sum]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [balancedHeaviside_eq_heavisideStep_of_ne_zero (hp k hk)]

/-- For every integer `p : ℤ`, no half-integer jump occurs, so the right-continuous Heaviside
formula holds unconditionally (`paper2.tex:224-234`). -/
theorem ramanujanIntegral_int_eq_heavisideStep_sum (n : ℕ) (p : ℤ) :
    ramanujanIntegral n (p : ℝ) =
      ((-1 : ℝ) ^ n * Real.pi / (2 : ℝ) ^ (2 * n + 1)) *
        ∑ k ∈ Finset.range (2 * n + 2),
          (Nat.choose (2 * n + 1) k : ℝ) * (-1 : ℝ) ^ k *
            heavisideStep ((p : ℝ) + n + 1 / 2 - k) := by
  refine ramanujanIntegral_eq_heavisideStep_sum_of_ne_zero fun k _ hzero ↦ ?_
  have hint : 2 * (p + (n : ℤ) - k) + 1 = 0 := by
    exact_mod_cast (by push_cast; linarith : ((2 * (p + (n : ℤ) - k) + 1 : ℤ) : ℝ) = 0)
  omega

/-- Counterexample (`paper2.tex:224-232`): at `n = 0, p = 1/2`, `I_{0, 1/2} = π/4`,
whereas right-continuous `heavisideStep` (`H(0) = 1`) produces `0 ≠ π/4`. -/
theorem not_ramanujanIntegral_eq_heavisideStep_at_half :
    ramanujanIntegral 0 (1 / 2) = Real.pi / 4 ∧
      ((Real.pi / 2) *
          (heavisideStep ((1 / 2 : ℝ) + 1 / 2) - heavisideStep ((1 / 2 : ℝ) - 1 / 2))) = 0 ∧
      ramanujanIntegral 0 (1 / 2) ≠
        (Real.pi / 2) *
          (heavisideStep ((1 / 2 : ℝ) + 1 / 2) - heavisideStep ((1 / 2 : ℝ) - 1 / 2)) := by
  have h1 : ramanujanIntegral 0 (1 / 2) = Real.pi / 4 := by
    rw [ramanujanIntegral_zero]; norm_num [Real.balancedHeaviside_def]; ring
  have h2 : (Real.pi / 2) *
      (heavisideStep ((1 / 2 : ℝ) + 1 / 2) - heavisideStep ((1 / 2 : ℝ) - 1 / 2)) = 0 := by
    norm_num [heavisideStep_def]
  exact ⟨h1, h2, by rw [h1, h2]; exact div_ne_zero Real.pi_ne_zero (by norm_num)⟩

/-- Second counterexample (`paper2.tex:224-232`): at `n = 0, p = -1/2`,
`I_{0, -1/2} = π/4`, whereas `heavisideStep` yields `π/2 ≠ π/4`. -/
theorem not_ramanujanIntegral_eq_heavisideStep_at_neg_half :
    ramanujanIntegral 0 (-1 / 2) = Real.pi / 4 ∧
      ((Real.pi / 2) *
          (heavisideStep ((-1 / 2 : ℝ) + 1 / 2) - heavisideStep ((-1 / 2 : ℝ) - 1 / 2))) =
        Real.pi / 2 ∧
      ramanujanIntegral 0 (-1 / 2) ≠
        (Real.pi / 2) *
          (heavisideStep ((-1 / 2 : ℝ) + 1 / 2) - heavisideStep ((-1 / 2 : ℝ) - 1 / 2)) := by
  have h1 : ramanujanIntegral 0 (-1 / 2) = Real.pi / 4 := by
    rw [ramanujanIntegral_zero]; norm_num [Real.balancedHeaviside_def]; ring
  have h2 : (Real.pi / 2) *
      (heavisideStep ((-1 / 2 : ℝ) + 1 / 2) - heavisideStep ((-1 / 2 : ℝ) - 1 / 2)) =
      Real.pi / 2 := by norm_num [heavisideStep_def]
  exact ⟨h1, h2, by rw [h1, h2]; linarith [Real.pi_pos]⟩

/-- Non-integrability for negative integer `n` (`paper2.tex:197, 219`): at `n = -1, p = 0`,
`(sin x)⁻¹ / x` is not integrable near `0`. -/
theorem not_intervalIntegrable_sin_inv_div :
    ¬ IntervalIntegrable (fun x : ℝ ↦ (Real.sin x)⁻¹ / x) volume 0 1 := by
  intro hint
  have hinv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 := by
    refine hint.mono_fun (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hsin_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.two_le_pi])
    have hsin_le : Real.sin x ≤ x := (le_abs_self _).trans
      ((Real.abs_sin_le_abs (x := x)).trans_eq (abs_of_pos hx.1))
    have h1 : x⁻¹ ≤ (Real.sin x)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hsin_pos hsin_le
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.1), Real.norm_eq_abs,
      abs_of_pos (div_pos (inv_pos.mpr hsin_pos) hx.1), div_eq_mul_inv]
    calc x⁻¹ = x⁻¹ * 1 := (mul_one _).symm
      _ ≤ (Real.sin x)⁻¹ * x⁻¹ :=
          mul_le_mul h1 (one_le_inv₀ hx.1 |>.mpr hx.2) zero_le_one (inv_nonneg.mpr hsin_pos.le)
  rw [intervalIntegrable_inv_iff] at hinv
  rcases hinv with h01 | hnot
  · norm_num at h01
  · exact hnot Set.left_mem_uIcc

private lemma sum_choose_alternating_prefix (N m : ℕ) (hm : m ≤ N) :
    ∑ k ∈ Finset.range (m + 1), (Nat.choose (N + 1) k : ℝ) * (-1 : ℝ) ^ k =
      (-1 : ℝ) ^ m * (Nat.choose N m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm), Nat.choose_succ_succ, Nat.cast_add,
      pow_succ' (-1 : ℝ) m]; ring

private lemma sum_choose_alternating_full (N : ℕ) (hN : 0 < N) :
    ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * (-1 : ℝ) ^ k = 0 := by
  have h := (add_pow (-1 : ℝ) 1 N).symm
  rw [neg_add_cancel, zero_pow hN.ne'] at h
  simp only [one_pow, mul_one] at h
  rw [← h]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Exact coincidence with Ramanujan's Gamma formula `\eqref{Inp}` (`paper2.tex:204, 233-235, 298`)
for all `n : ℕ` and all `p : ℤ` (both `|p| ≤ n` and `|p| > n`). -/
theorem ramanujanIntegral_int_eq_gamma (n : ℕ) (p : ℤ) :
    ramanujanIntegral n (p : ℝ) =
      (-1 : ℝ) ^ p * (√Real.pi / 2) *
        (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1 / 2)) /
        (Real.Gamma ((n : ℝ) - p + 1) * Real.Gamma ((n : ℝ) + p + 1)) := by
  rw [ramanujanIntegral_eq_balancedHeaviside_sum]
  by_cases hp_low : p < -(n : ℤ)
  · have hsum : ∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℝ) * (-1 : ℝ) ^ k *
        Real.balancedHeaviside ((p : ℝ) + n + 1 / 2 - k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hp1 : (p : ℝ) ≤ -(n : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hp_low
        rw [Real.balancedHeaviside_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) k]), mul_zero]
    let m : ℕ := (-((n : ℤ) + p + 1)).toNat
    have hm : ((n : ℝ) + p + 1) = -(m : ℝ) := by
      exact_mod_cast (by omega : ((n : ℤ) + p + 1 : ℤ) = -(m : ℤ))
    rw [hsum, mul_zero, hm, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
  · by_cases hp_high : (n : ℤ) < p
    · have hsum : ∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℝ) * (-1 : ℝ) ^ k *
          Real.balancedHeaviside ((p : ℝ) + n + 1 / 2 - k) = 0 := by
        have hpos : ∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℝ) * (-1 : ℝ) ^ k *
              Real.balancedHeaviside ((p : ℝ) + n + 1 / 2 - k) =
            ∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℝ) * (-1 : ℝ) ^ k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hp1 : (n : ℝ) + 1 ≤ p := by exact_mod_cast Int.add_one_le_of_lt hp_high
            have hk_le : (k : ℝ) ≤ 2 * n + 1 := by
              exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [Real.balancedHeaviside_of_pos (by linarith), mul_one]
        rw [hpos, sum_choose_alternating_full (2 * n + 1) (Nat.succ_pos _)]
      let m : ℕ := (p - (n : ℤ) - 1).toNat
      have hm : ((n : ℝ) - p + 1) = -(m : ℝ) := by
        exact_mod_cast (by omega : ((n : ℤ) - p + 1 : ℤ) = -(m : ℤ))
      rw [hsum, mul_zero, hm, Real.Gamma_neg_nat_eq_zero, zero_mul, div_zero]
    · have hp_ge : -(n : ℤ) ≤ p := not_lt.mp hp_low
      have hp_le : p ≤ (n : ℤ) := not_lt.mp hp_high
      let m : ℕ := ((n : ℤ) + p).toNat
      let d : ℕ := ((n : ℤ) - p).toNat
      have hm_le : m ≤ 2 * n := by omega
      have hm_cast : (m : ℝ) = (n : ℝ) + p := by exact_mod_cast (by omega : (m : ℤ) = (n : ℤ) + p)
      have hd_cast : (d : ℝ) = (n : ℝ) - p := by exact_mod_cast (by omega : (d : ℤ) = (n : ℤ) - p)
      have hsplit : ∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℝ) * (-1 : ℝ) ^ k *
            Real.balancedHeaviside ((p : ℝ) + n + 1 / 2 - k) =
          ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * n + 1) k : ℝ) * (-1 : ℝ) ^ k := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ 2 * n + 2)) fun k _ hk ↦ by
          have : (m : ℝ) + 1 ≤ k := by
            exact_mod_cast not_lt.mp (by simpa [Finset.mem_range] using hk)
          rw [Real.balancedHeaviside_of_neg (by linarith), mul_zero]]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have hk_le : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Real.balancedHeaviside_of_pos (by linarith), mul_one]
      rw [hsplit, sum_choose_alternating_prefix (2 * n) m hm_le,
        Real.Gamma_nat_eq_factorial, Real.Gamma_nat_add_half_eq_factorial,
        show (n : ℝ) - p + 1 = (d : ℝ) + 1 by rw [hd_cast], Real.Gamma_nat_eq_factorial,
        show (n : ℝ) + p + 1 = (m : ℝ) + 1 by rw [hm_cast], Real.Gamma_nat_eq_factorial]
      have hchoose : (Nat.choose (2 * n) m : ℝ) * (m ! : ℝ) * (d ! : ℝ) = ((2 * n)! : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hm_le
        rw [show 2 * n - m = d by omega] at hnat; exact_mod_cast hnat
      have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ m = (-1 : ℝ) ^ p := by
        have hsq : (-1 : ℝ) ^ (2 * (n : ℤ)) = 1 := by
          rw [zpow_mul]; norm_num
        have hz : (-1 : ℝ) ^ (n : ℤ) * (-1 : ℝ) ^ (m : ℤ) = (-1 : ℝ) ^ p := by
          rw [← zpow_add₀ (by norm_num), show (n : ℤ) + m = 2 * (n : ℤ) + p by omega,
            zpow_add₀ (by norm_num), hsq, one_mul]
        simpa using hz
      have hfour : (4 : ℝ) ^ n * 2 = (2 : ℝ) ^ (2 * n + 1) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ]
      have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
      have hd_ne : (d ! : ℝ) ≠ 0 := by positivity
      have hn_ne : (n ! : ℝ) ≠ 0 := by positivity
      calc ((-1 : ℝ) ^ n * Real.pi / (2 : ℝ) ^ (2 * n + 1)) *
            ((-1 : ℝ) ^ m * (Nat.choose (2 * n) m : ℝ))
          = (-1 : ℝ) ^ p * (√Real.pi * √Real.pi) *
              (((2 * n)! : ℝ) / ((m ! : ℝ) * (d ! : ℝ))) / ((4 : ℝ) ^ n * 2) := by
            rw [← hsign, Real.mul_self_sqrt Real.pi_pos.le, ← hchoose, hfour]
            field_simp [hm_ne, hd_ne]
        _ = _ := by field_simp [hm_ne, hd_ne, hn_ne]

/-! ### Schwartz/tempered distributional Fourier–Heaviside justification -/

/-- Shifted 1D Heaviside tempered distribution `p ↦ H(p + a)`,
acting by `ψ ↦ ∫_{(-a, ∞)} ψ(p) dp`. -/
noncomputable def heavisideShift (a : ℝ) : 𝓢'(ℝ, ℂ) :=
  @Measure.toTemperedDistribution ℝ _ _ _ _ _ (volume.restrict (Ioi (-a)))
    ⟨⟨Measure.integrablePower (volume : Measure ℝ),
      (Measure.integrable_pow_neg_integrablePower (volume : Measure ℝ)).restrict⟩⟩

theorem heavisideShift_def (a : ℝ) :
    heavisideShift a =
      @Measure.toTemperedDistribution ℝ _ _ _ _ _ (volume.restrict (Ioi (-a)))
        ⟨⟨Measure.integrablePower (volume : Measure ℝ),
          (Measure.integrable_pow_neg_integrablePower (volume : Measure ℝ)).restrict⟩⟩ := by rfl

@[simp]
theorem heavisideShift_apply (a : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    heavisideShift a ψ = ∫ p in Ioi (-a), ψ p := by
  let _ : (volume.restrict (Ioi (-a))).HasTemperateGrowth :=
    ⟨⟨Measure.integrablePower (volume : Measure ℝ),
      (Measure.integrable_pow_neg_integrablePower (volume : Measure ℝ)).restrict⟩⟩
  exact Measure.toTemperedDistribution_apply (volume.restrict (Ioi (-a))) ψ

theorem heavisideShift_zero : heavisideShift 0 = TemperedDistribution.heavisideReal := by
  ext ψ; simp [TemperedDistribution.heavisideReal_apply]

@[simp]
theorem lineDerivOp_heavisideShift (a : ℝ) :
    ∂_{(1 : ℝ)} (heavisideShift a) = TemperedDistribution.delta (-a) := by
  ext ψ
  rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg, heavisideShift_apply,
    TemperedDistribution.delta_apply]
  have hderiv : ∀ t ∈ Ici (-a), HasDerivAt (ψ : ℝ → ℂ) ((∂_{(1 : ℝ)} ψ) t) t := fun t _ ↦ by
    simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv] using ψ.hasDerivAt t
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (∂_{(1 : ℝ)} ψ).integrable.integrableOn
    (ψ.tendsto_cocompact.mono_left atTop_le_cocompact)]; simp

private lemma lineDerivOp_smul_td (c : ℂ) (S : 𝓢'(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} (c • S) = c • ∂_{(1 : ℝ)} S := by
  ext ψ
  simp [TemperedDistribution.lineDerivOp_apply_apply]

/-- Bridge connecting `schwartz_fourier_dirac_pairing` and
`TemperedDistribution.lineDerivOp_heavisideReal` (`paper2.tex:261-266`):
multiplying by `(-i ∂_p)` shifts `δ₀` to `i (-i ∂_p) H`. -/
theorem schwartz_fourier_dirac_heaviside_pairing (N : ℕ) (c : ℕ → ℂ) (ψ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, (∑ k ∈ Finset.range N, c k * (x : ℂ) ^ k) *
        ∫ p : ℝ, Complex.exp (Complex.I * p * x) * ψ p) =
      (2 * Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range N, c k *
        ((fun S : 𝓢'(ℝ, ℂ) ↦ (-Complex.I : ℂ) • LineDeriv.lineDerivOp (1 : ℝ) S)^[k + 1]
          TemperedDistribution.heavisideReal ψ) := by
  rw [(schwartz_fourier_dirac_pairing N c ψ).2]
  have hstep : ∀ k : ℕ,
      ((fun S : 𝓢'(ℝ, ℂ) ↦ (-Complex.I : ℂ) • LineDeriv.lineDerivOp (1 : ℝ) S)^[k]
        (TemperedDistribution.delta (0 : ℝ))) =
        Complex.I •
          ((fun S : 𝓢'(ℝ, ℂ) ↦ (-Complex.I : ℂ) • LineDeriv.lineDerivOp (1 : ℝ) S)^[k + 1]
            TemperedDistribution.heavisideReal) := by
    intro k
    induction k with
    | zero =>
      rw [Function.iterate_zero, id_eq, Function.iterate_one,
        TemperedDistribution.lineDerivOp_heavisideReal, smul_smul]; norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply'
        (f := fun S : 𝓢'(ℝ, ℂ) ↦ (-Complex.I : ℂ) • LineDeriv.lineDerivOp (1 : ℝ) S) (k + 1),
        lineDerivOp_smul_td, smul_smul, mul_comm (-Complex.I) Complex.I, ← smul_smul]
  rw [mul_assoc (2 * (Real.pi : ℂ))]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hstep k, smul_apply, smul_eq_mul]; ring

private lemma integrable_sum_range_c {N : ℕ} {f : ℕ → ℝ → ℂ} (hf : ∀ k < N, Integrable (f k)) :
    Integrable (fun x : ℝ ↦ ∑ k ∈ Finset.range N, f k x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf N (Nat.lt_succ_self N))

private lemma integral_sum_range_c {N : ℕ} {f : ℕ → ℝ → ℂ} (hf : ∀ k < N, Integrable (f k)) :
    ∫ x : ℝ, ∑ k ∈ Finset.range N, f k x = ∑ k ∈ Finset.range N, ∫ x : ℝ, f k x := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hfN : ∀ k < N, Integrable (f k) := fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    simp only [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range_c hfN) (hf N (Nat.lt_succ_self N)), ih hfN]

private lemma fourier_eval_eq (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∫ p : ℝ, Complex.exp (Complex.I * p * x) * ψ p) = 𝓕 (ψ : ℝ → ℂ) ((-x) / (2 * Real.pi)) := by
  have hinner : ∫ p : ℝ, Complex.exp (-(Complex.I * p * (-x))) * ψ p =
      𝓕 (ψ : ℝ → ℂ) ((-x) / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only; rw [smul_eq_mul]; congr 2
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    push_cast; field_simp [hpi]
  rw [← hinner]; exact integral_congr_ae (.of_forall fun p ↦ by simp [mul_neg])

private lemma integrable_fourier_eval (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ ∫ p : ℝ, Complex.exp (Complex.I * p * x) * ψ p) := by
  have hpi2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcomp := (MeasureTheory.integrable_comp_mul_left_iff
    (g := fun ξ : ℝ ↦ (𝓕 ψ : 𝓢(ℝ, ℂ)) ξ) (neg_ne_zero.mpr (inv_ne_zero hpi2))).mpr
      (𝓕 ψ : 𝓢(ℝ, ℂ)).integrable
  refine hcomp.congr (.of_forall fun x ↦ ?_)
  change (𝓕 ψ : 𝓢(ℝ, ℂ)) (-(2 * Real.pi)⁻¹ * x) = ∫ p : ℝ, Complex.exp (Complex.I * p * x) * ψ p
  rw [fourier_eval_eq ψ x, ← SchwartzMap.fourier_coe ψ]
  exact congrArg (𝓕 ψ : 𝓢(ℝ, ℂ)) (by ring)

private lemma fourier_heaviside_sub_integral (a : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, ((Complex.exp (Complex.I * a * x) - 1) / (x : ℂ)) *
        ∫ p : ℝ, Complex.exp (Complex.I * p * x) * ψ p) =
      (2 * Real.pi : ℂ) * Complex.I * (heavisideShift a ψ - heavisideShift 0 ψ) := by
  let Φ : ℝ → ℂ := fun x ↦ ∫ p : ℝ, Complex.exp (Complex.I * p * x) * ψ p
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hΦ_int : Integrable Φ := integrable_fourier_eval ψ
  have hΦ_cont : Continuous Φ := by
    rw [show Φ = fun x ↦ (𝓕 ψ : 𝓢(ℝ, ℂ)) ((-x) / (2 * Real.pi)) from funext (fourier_eval_eq ψ)]
    exact (𝓕 ψ : 𝓢(ℝ, ℂ)).continuous.comp (continuous_neg.div_const _)
  have h_inv (t : ℝ) :
      ∫ x : ℝ, Complex.exp (Complex.I * t * x) * Φ x = (2 * Real.pi : ℂ) * ψ (-t) := by
    let g : ℝ → ℂ := fun ξ ↦ Complex.exp (-(2 * Real.pi * Complex.I * t * ξ)) * 𝓕 (ψ : ℝ → ℂ) ξ
    have hsub := MeasureTheory.Measure.integral_comp_mul_left g (-(2 * Real.pi)⁻¹)
    rw [show (fun x : ℝ ↦ g (-(2 * Real.pi)⁻¹ * x)) =
        fun x : ℝ ↦ Complex.exp (Complex.I * t * x) * Φ x by
      ext x; dsimp only [g, Φ]; rw [fourier_eval_eq ψ x]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi2.ne'
      congr 1
      · congr 1; push_cast; field_simp [hpi]
      · exact congrArg (𝓕 (ψ : ℝ → ℂ)) (by ring)] at hsub
    rw [hsub, abs_inv, abs_neg, abs_of_pos (inv_pos.mpr hpi2), inv_inv, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    have hval := congrArg (fun f : ℝ → ℂ ↦ f (-t))
      (ψ.continuous.fourierInv_fourier_eq ψ.integrable (𝓕 ψ : 𝓢(ℝ, ℂ)).integrable)
    rw [Real.fourierInv_eq'] at hval
    rw [← hval]
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only [g]; rw [smul_eq_mul]; congr 2
      simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring)
  have h_prod : Integrable (Function.uncurry fun (t : ℝ) (x : ℝ) ↦
      Complex.exp (Complex.I * t * x) * Φ x) ((volume.restrict (uIoc 0 a)).prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (t : ℝ) (x : ℝ) ↦ Complex.exp (Complex.I * t * x) * Φ x)
        ((volume.restrict (uIoc 0 a)).prod volume) :=
      ((Continuous.cexp (by fun_prop)).mul (hΦ_cont.comp continuous_snd)).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    have hnorm (t : ℝ) : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * t * x) * Φ x) :=
      hΦ_int.norm.mono' ((Continuous.cexp (by fun_prop)).mul hΦ_cont).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [norm_mul, show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
    refine ⟨.of_forall hnorm, ?_⟩
    have heq : (fun t : ℝ ↦ ∫ x : ℝ,
        ‖Function.uncurry (fun (s y : ℝ) ↦ Complex.exp (Complex.I * s * y) * Φ y) (t, x)‖) =
        fun _ : ℝ ↦ ∫ x : ℝ, ‖Φ x‖ := funext fun t ↦ integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [Function.uncurry_apply_pair, norm_mul,
        show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [heq]; exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hswap := MeasureTheory.intervalIntegral_integral_swap (a := 0) (b := a) h_prod
  have hlhs : (∫ t in (0 : ℝ)..a, ∫ x : ℝ, Complex.exp (Complex.I * t * x) * Φ x) =
      (2 * Real.pi : ℂ) * (heavisideShift a ψ - heavisideShift 0 ψ) := by
    simp_rw [h_inv, intervalIntegral.integral_const_mul]; congr 1
    rw [intervalIntegral.integral_comp_neg (fun p : ℝ ↦ (ψ p : ℂ)), neg_zero,
      heavisideShift_apply, heavisideShift_apply, neg_zero]
    rcases le_or_gt (-a) 0 with ha | ha
    · rw [show Ioi (-a) = Ioc (-a) 0 ∪ Ioi 0 from (Ioc_union_Ioi_eq_Ioi ha).symm,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          ψ.integrable.integrableOn ψ.integrable.integrableOn,
        ← intervalIntegral.integral_of_le ha]; ring
    · rw [show Ioi (0 : ℝ) = Ioc 0 (-a) ∪ Ioi (-a) from (Ioc_union_Ioi_eq_Ioi ha.le).symm,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          ψ.integrable.integrableOn ψ.integrable.integrableOn,
        ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_symm (-a) 0]; ring
  have hrhs : (∫ x : ℝ, ∫ t in (0 : ℝ)..a, Complex.exp (Complex.I * t * x) * Φ x) =
      (-Complex.I) * ∫ x : ℝ, ((Complex.exp (Complex.I * a * x) - 1) / (x : ℂ)) * Φ x := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hx)
    have hIx : Complex.I * (x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hx0
    rw [intervalIntegral.integral_mul_const]
    have hd : ∀ t ∈ uIcc (0 : ℝ) a, HasDerivAt
        (fun s : ℝ ↦ Complex.exp (Complex.I * s * x) / (Complex.I * x))
        (Complex.exp (Complex.I * t * x)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (Complex.I * (x : ℂ)) * (s : ℂ)) (Complex.I * x) t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * (x : ℂ))
      convert h1.cexp.div_const (Complex.I * (x : ℂ)) using 1
      · ext s; congr 2; ring
      · field_simp [hIx, hx0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Continuous.cexp (by fun_prop)).intervalIntegrable 0 a)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    field_simp [hIx, hx0]; simp only [Complex.I_sq]; ring
  rw [hlhs, hrhs] at hswap
  have hfin := congrArg (fun z : ℂ ↦ Complex.I * z) hswap.symm
  rw [← mul_assoc Complex.I (-Complex.I), show Complex.I * -Complex.I = 1 by simp, one_mul] at hfin
  rw [hfin]; ring

private lemma norm_cexp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) θ, HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
    convert h1.cexp using 1; ring
  have hftc : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ∫ t in (0 : ℝ)..θ, Complex.I * Complex.exp ((t : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Continuous.cexp (by fun_prop)).const_mul _ |>.intervalIntegrable 0 θ)]
    simp
  rw [hftc]
  refine (intervalIntegral.norm_integral_le_abs_integral_norm).trans ?_
  have h1 : ∫ t in (0 : ℝ)..θ, ‖Complex.I * Complex.exp ((t : ℂ) * Complex.I)‖ = θ := by
    simp [Complex.norm_exp_ofReal_mul_I]
  rw [h1]

/-- Distributional Fourier–Heaviside identity (`paper2.tex:254-282`):
for `n : ℕ` and `ψ : 𝓢(ℝ, ℂ)`, pairing `sin^{2n+1}(x/2) / x` against `∫ p, e^{i p x} ψ(p) dp`
equals `(2π)` times the alternating binomial sum of shifted Heavisides. -/
theorem ramanujan_schwartz_fourier_heaviside (n : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, (Complex.sin ((x : ℂ) / 2) ^ (2 * n + 1) / (x : ℂ)) *
        ∫ p : ℝ, Complex.exp (Complex.I * p * x) * ψ p) =
      (2 * Real.pi : ℂ) * (((-1 : ℂ) ^ n / (2 : ℂ) ^ (2 * n + 1)) *
        ∑ k ∈ Finset.range (2 * n + 2),
          (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k *
            heavisideShift ((n : ℝ) + 1 / 2 - k) ψ) := by
  let Φ : ℝ → ℂ := fun x ↦ ∫ p : ℝ, Complex.exp (Complex.I * p * x) * ψ p
  let a : ℕ → ℝ := fun k ↦ (n : ℝ) + 1 / 2 - k
  have hΦ_int : Integrable Φ := integrable_fourier_eval ψ
  have h_term_int (b : ℝ) :
      Integrable (fun x : ℝ ↦ ((Complex.exp (Complex.I * b * x) - 1) / (x : ℂ)) * Φ x) := by
    refine (hΦ_int.norm.const_mul |b|).mono'
      (AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
        hΦ_int.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hx : x = 0
    · simp [hx]
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.mpr hx)]
      calc ‖Complex.exp (Complex.I * b * x) - 1‖
          = ‖Complex.exp (((b * x : ℝ) : ℂ) * Complex.I) - 1‖ := by
            congr 3; push_cast; ring
        _ ≤ |b * x| := norm_cexp_ofReal_mul_I_sub_one_le (b * x)
        _ = |b| * |x| := abs_mul b x
  have hsum_zero : ∑ k ∈ Finset.range (2 * n + 2),
      (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k = 0 := by
    exact_mod_cast sum_choose_alternating_full (2 * n + 1) (Nat.succ_pos _)
  have hsin_pow (x : ℝ) : Complex.sin ((x : ℂ) / 2) ^ (2 * n + 1) =
      (1 / (2 * Complex.I) ^ (2 * n + 1)) * ∑ k ∈ Finset.range (2 * n + 2),
        (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k *
          (Complex.exp (Complex.I * (a k) * x) - 1) := by
    have hexp_diff : 2 * Complex.I * Complex.sin ((x : ℂ) / 2) =
        Complex.exp ((x : ℂ) / 2 * Complex.I) - Complex.exp (-((x : ℂ) / 2 * Complex.I)) := by
      rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    have hpow : (Complex.exp ((x : ℂ) / 2 * Complex.I) - Complex.exp (-((x : ℂ) / 2 * Complex.I))) ^
          (2 * n + 1) =
        ∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k *
          Complex.exp (Complex.I * (a k) * x) := by
      rw [sub_eq_add_neg, add_comm, add_pow (-Complex.exp (-((x : ℂ) / 2 * Complex.I)))
        (Complex.exp ((x : ℂ) / 2 * Complex.I)) (2 * n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ 2 * n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc ((-1 : ℂ) ^ k),
        ← Complex.exp_add]
      have hexp : (k : ℂ) * -((x : ℂ) / 2 * Complex.I) + ((2 * n + 1 - k : ℕ) : ℂ) *
          ((x : ℂ) / 2 * Complex.I) = Complex.I * (a k : ℂ) * x := by
        rw [Nat.cast_sub hk_le]; dsimp only [a]; push_cast; ring
      rw [hexp]; ring
    have hsub : ∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k *
          (Complex.exp (Complex.I * (a k) * x) - 1) =
        ∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k *
          Complex.exp (Complex.I * (a k) * x) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_zero, sub_zero]
    rw [hsub, ← hpow, ← hexp_diff]
    have h2I : (2 * Complex.I) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ (by simp)
    rw [mul_pow, mul_pow]; field_simp [h2I]; ring
  have hcongr : (fun x : ℝ ↦ (Complex.sin ((x : ℂ) / 2) ^ (2 * n + 1) / (x : ℂ)) * Φ x) =
      fun x : ℝ ↦ (1 / (2 * Complex.I) ^ (2 * n + 1)) * ∑ k ∈ Finset.range (2 * n + 2),
        (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k *
          (((Complex.exp (Complex.I * (a k) * x) - 1) / (x : ℂ)) * Φ x) := by
    ext x
    rw [hsin_pow x, div_eq_mul_inv]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [show (∫ x : ℝ, (Complex.sin ((x : ℂ) / 2) ^ (2 * n + 1) / (x : ℂ)) * Φ x) =
      (1 / (2 * Complex.I) ^ (2 * n + 1)) * ∑ k ∈ Finset.range (2 * n + 2),
        (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k *
          ∫ x : ℝ, ((Complex.exp (Complex.I * (a k) * x) - 1) / (x : ℂ)) * Φ x by
    rw [hcongr, integral_const_mul,
      integral_sum_range_c (fun k _ ↦ (h_term_int (a k)).const_mul _)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _]
  have hsub_eval : ∀ k : ℕ,
      (∫ x : ℝ, ((Complex.exp (Complex.I * (a k) * x) - 1) / (x : ℂ)) * Φ x) =
        (2 * Real.pi : ℂ) * Complex.I * (heavisideShift (a k) ψ - heavisideShift 0 ψ) :=
    fun k ↦ fourier_heaviside_sub_integral (a k) ψ
  have hsum_eval : ∑ k ∈ Finset.range (2 * n + 2),
      (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k *
        ∫ x : ℝ, ((Complex.exp (Complex.I * (a k) * x) - 1) / (x : ℂ)) * Φ x =
      (2 * Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range (2 * n + 2),
        (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k * heavisideShift (a k) ψ := by
    calc ∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k *
          ∫ x : ℝ, ((Complex.exp (Complex.I * (a k) * x) - 1) / (x : ℂ)) * Φ x
        = ∑ k ∈ Finset.range (2 * n + 2), ((2 * Real.pi : ℂ) * Complex.I *
            ((Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k * heavisideShift (a k) ψ) -
            ((2 * Real.pi : ℂ) * Complex.I * heavisideShift 0 ψ) *
              ((Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hsub_eval k]; ring
      _ = (2 * Real.pi : ℂ) * Complex.I * ∑ k ∈ Finset.range (2 * n + 2),
            (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k * heavisideShift (a k) ψ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_zero, mul_zero,
            sub_zero]
  rw [hsum_eval]
  have h2I : Complex.I / (2 * Complex.I) ^ (2 * n + 1) = (-1 : ℂ) ^ n / (2 : ℂ) ^ (2 * n + 1) := by
    rw [mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hne1 : (2 : ℂ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hne2 : (2 : ℂ) ^ (2 * n + 1) * ((-1 : ℂ) ^ n * Complex.I) ≠ 0 :=
      mul_ne_zero hne1 (mul_ne_zero (pow_ne_zero _ (by norm_num)) Complex.I_ne_zero)
    rw [div_eq_div_iff hne2 hne1]
    calc Complex.I * (2 : ℂ) ^ (2 * n + 1)
        = Complex.I * (2 : ℂ) ^ (2 * n + 1) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) := by
          rw [hsq, mul_one]
      _ = (-1 : ℂ) ^ n * ((2 : ℂ) ^ (2 * n + 1) * ((-1 : ℂ) ^ n * Complex.I)) := by ring
  rw [← h2I]; ring

/-- Pointwise link between `ramanujanIntegral n p` and its Schwartz Fourier–Heaviside pairing
(`paper2.tex:254, 282`). -/
theorem integral_ramanujanIntegral_mul_schwartz (n : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    ∫ p : ℝ, (ramanujanIntegral n p : ℂ) * ψ p =
      (1 / 2 : ℂ) * ∫ x : ℝ, (Complex.sin ((x : ℂ) / 2) ^ (2 * n + 1) / (x : ℂ)) *
        ∫ p : ℝ, Complex.exp (Complex.I * p * x) * ψ p := by
  rw [ramanujan_schwartz_fourier_heaviside n ψ]
  have hae (k : ℕ) :
      (fun p : ℝ ↦ ((Real.balancedHeaviside (p + n + 1 / 2 - k) : ℝ) : ℂ) * ψ p) =ᶠ[ae volume]
        (Ioi (-((n : ℝ) + 1 / 2 - k))).indicator (ψ : ℝ → ℂ) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton ((k : ℝ) - n - 1 / 2))] with p hp
    have hne : p ≠ (k : ℝ) - n - 1 / 2 := by simpa using hp
    rcases lt_or_gt_of_ne (show p + (n : ℝ) + 1 / 2 - k ≠ 0 by intro h; apply hne; linarith) with
        h | h
    · rw [Real.balancedHeaviside_of_neg h, Set.indicator_of_notMem (by simp; linarith)]; simp
    · rw [Real.balancedHeaviside_of_pos h, Set.indicator_of_mem (by simp; linarith)]; simp
  have hterm (k : ℕ) : ∫ p : ℝ, ((Real.balancedHeaviside (p + n + 1 / 2 - k) : ℝ) : ℂ) * ψ p =
      heavisideShift ((n : ℝ) + 1 / 2 - k) ψ := by
    rw [heavisideShift_apply, ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (hae k)
  have hint (k : ℕ) : Integrable
      (fun p : ℝ ↦ ((Real.balancedHeaviside (p + n + 1 / 2 - k) : ℝ) : ℂ) * ψ p) :=
    (ψ.integrable.indicator measurableSet_Ioi).congr (hae k).symm
  have hcongr : (fun p : ℝ ↦ (ramanujanIntegral n p : ℂ) * ψ p) =
      fun p : ℝ ↦ ((-1 : ℂ) ^ n * (Real.pi : ℂ) / (2 : ℂ) ^ (2 * n + 1)) *
        ∑ k ∈ Finset.range (2 * n + 2), (Nat.choose (2 * n + 1) k : ℂ) * (-1 : ℂ) ^ k *
          (((Real.balancedHeaviside (p + n + 1 / 2 - k) : ℝ) : ℂ) * ψ p) := by
    ext p; rw [ramanujanIntegral_eq_balancedHeaviside_sum n p]; push_cast
    rw [mul_assoc, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcongr, integral_const_mul, integral_sum_range_c (fun k _ ↦ (hint k).const_mul _)]
  simp_rw [integral_const_mul, hterm]; ring

end RamanujanIntegral

end Papers.arxiv_2505_22896
