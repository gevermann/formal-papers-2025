module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14953.Defs
public import Papers.arxiv_2501_14953.DyckPaths
public import Papers.arxiv_2501_14953.DyckLimits
public import Papers.arxiv_2501_14953.DyckPhaseLimits
public import Papers.arxiv_2501_14953.DyckVarianceLimits

import Papers.arxiv_2501_14953.RandomAllocation
import Papers.arxiv_2501_14953.RandomAllocationSaddle
import Papers.arxiv_2501_14953.RandomAllocationLimits
import PaperLib.Combinatorics.Analytic.DeltaDomain
import PaperLib.Combinatorics.Analytic.DeltaTransfer
import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dyck Walk Critical Locus, Thermodynamic Limits, and Impact Asymptotics

Conformal bijection and critical locus in the `v = 1 / u` fugacity plane, order parameter and
susceptibility across both phases, unified thermodynamic limits `lim (ln Z_S(1/v)) / S = Re ψ_D(v)`,
`lim ⟨N⟩_{S,v} / S = m(v)`, and `lim Var_S(v) / S = χ(v)` for `v > 0`, complex-plane limits
inside and outside the critical curve, curve continuity, and small-`s` impact angle, normal-limit
line zero density, and radial zero-density scaling at `v_{cr} = 1 / 2`.

## Main declarations

- `Papers.arxiv_2501_14953.dyckCritical_point`,
  `Papers.arxiv_2501_14953.dyckCriticalCurve_poly_eq`,
  `Papers.arxiv_2501_14953.dyckThermoPotential_continuous_on_curve`,
  `Papers.arxiv_2501_14953.dyckThermoPotential_continuousAt_curve`,
  `Papers.arxiv_2501_14953.dyckExcursionGenFun_bijOn_interior`: critical locus, continuity, and
  conformal bijection.
- `Papers.arxiv_2501_14953.dyckOrderParam_eq_neg_mul_deriv`,
  `Papers.arxiv_2501_14953.dyckOrderParam_eq_neg_mul_deriv_gt_half`,
  `Papers.arxiv_2501_14953.dyckOrderParam_continuousAt_half`,
  `Papers.arxiv_2501_14953.dyckSusceptibility_eq_neg_mul_deriv`,
  `Papers.arxiv_2501_14953.dyckSusceptibility_eq_neg_mul_deriv_gt_half`,
  `Papers.arxiv_2501_14953.dyckSusceptibility_at_half`,
  `Papers.arxiv_2501_14953.dyckSusceptibility_jump_at_half`: order parameter and second-order
  susceptibility jump (`4 - π` at `v = 1 / 2`).
- `Papers.arxiv_2501_14953.dyckThermoPotential_tendsto`,
  `Papers.arxiv_2501_14953.dyckOrderParam_tendsto`,
  `Papers.arxiv_2501_14953.dyckVariance_tendsto`,
  `Papers.arxiv_2501_14953.dyckThermoPotential_tendsto_complex_interior`,
  `Papers.arxiv_2501_14953.dyckThermoPotential_tendsto_complex_exterior`: unified real and
  complex-plane thermodynamic limits.
- `Papers.arxiv_2501_14953.dyckCriticalCurve_sub_half_sq`,
  `Papers.arxiv_2501_14953.dyckCriticalCurve_sub_half_norm`,
  `Papers.arxiv_2501_14953.dyckCriticalCurve_impact_asymptotic`,
  `Papers.arxiv_2501_14953.vSpeed`, `Papers.arxiv_2501_14953.vSpeed_pos`,
  `Papers.arxiv_2501_14953.n_dyck`, `Papers.arxiv_2501_14953.dyckCurveZeroDensity`,
  `Papers.arxiv_2501_14953.dyckCriticalCurve_lineZeroDensity`,
  `Papers.arxiv_2501_14953.dyckCurveZeroDensity_eq_div_vSpeed`,
  `Papers.arxiv_2501_14953.dyckCriticalCurve_density_ratio_limit`: repaired small-`s` impact
  angle `3π/4`, line zero density, and radial zero-density scaling `4/π`.

## Source correspondence

- `arxiv-final.tex` (`arXiv:2501.14953v1`), Section 1, Equation (3)
  (line 60), and Section 5, Equations (45)--(52) (lines 445--530).
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators NNReal ENNReal Topology Asymptotics

/-! ### Phase Transition, Critical Locus, and Conformal Bijection -/

/-- Critical fugacity values `f_D(1/4) = 1/2` and `u_{cr} = 1 / f_D(1/4) = 2` (Eq. (45)). -/
theorem dyckCritical_point :
    dyckExcursionGenFun (1 / 4) = 1 / 2 ∧ (dyckExcursionGenFun (1 / 4))⁻¹ = 2 := by
  have h : dyckExcursionGenFun (1 / 4) = 1 / 2 := by
    simp only [dyckExcursionGenFun_apply]
    rw [show (1 : ℂ) - 4 * (1 / 4) = 0 by ring, Complex.zero_cpow (by norm_num)]; ring
  exact ⟨h, by rw [h]; norm_num⟩

/-- Polynomial relation `γ(s)(1 - γ(s)) = e^{is}/4` and modulus `‖γ(s)(1 - γ(s))‖ = 1/4` along
the Dyck critical curve `γ(s) = f_D(e^{is}/4)` (Eq. (45)). -/
theorem dyckCriticalCurve_poly_eq (s : ℝ) :
    dyckCriticalCurve s * (1 - dyckCriticalCurve s) =
      Complex.exp (Complex.I * (s : ℂ)) / 4 ∧
    ‖dyckCriticalCurve s * (1 - dyckCriticalCurve s)‖ = 1 / 4 := by
  have heq : dyckCriticalCurve s * (1 - dyckCriticalCurve s) =
      Complex.exp (Complex.I * (s : ℂ)) / 4 := by
    rw [show dyckCriticalCurve s * (1 - dyckCriticalCurve s) =
        dyckExcursionGenFunInv (dyckCriticalCurve s) by
      simp only [dyckExcursionGenFunInv_apply]; ring,
      dyckCriticalCurve_apply, dyckExcursionGenFun_left_inv]
  refine ⟨heq, ?_⟩
  rw [heq, norm_div, mul_comm Complex.I (s : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num

/-- Electrostatic potential `Re ψ_D(γ(s)) = ln 4` along the critical curve (Eq. (46)). -/
theorem dyckThermoPotential_continuous_on_curve (s : ℝ) :
    electrostaticPotential dyckThermoPotential (dyckCriticalCurve s) = Real.log 4 := by
  rw [electrostaticPotential_apply, dyckThermoPotential_def,
    ite_eq_right_iff.mpr (fun h ↦ by rw [(dyckCriticalCurve_poly_eq s).2] at h; norm_num at h),
    Complex.ofReal_re]

/-- Continuity of `Re ψ_D(v)` at every point `γ(s)` of the Dyck critical curve (Eq. (46)). -/
theorem dyckThermoPotential_continuousAt_curve (s : ℝ) :
    ContinuousAt (fun v : ℂ ↦ (dyckThermoPotential v).re) (dyckCriticalCurve s) := by
  have hval : (dyckThermoPotential (dyckCriticalCurve s)).re = Real.log 4 := by
    simpa [electrostaticPotential_apply] using dyckThermoPotential_continuous_on_curve s
  have hcont : ContinuousAt (fun v : ℂ ↦ -Real.log ‖v * (1 - v)‖) (dyckCriticalCurve s) := by
    refine (ContinuousAt.log ?_ ?_).neg
    · exact ((continuous_id.mul (continuous_const.sub continuous_id)).norm).continuousAt
    · rw [norm_ne_zero_iff]
      intro h0
      have hnorm := (dyckCriticalCurve_poly_eq s).2
      rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hlim_log : Filter.Tendsto
      (fun v : ℂ ↦ |-Real.log ‖v * (1 - v)‖ - Real.log 4|)
      (nhds (dyckCriticalCurve s)) (nhds 0) := by
    have h4 : -Real.log ‖dyckCriticalCurve s * (1 - dyckCriticalCurve s)‖ = Real.log 4 := by
      rw [(dyckCriticalCurve_poly_eq s).2, show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv,
        neg_neg]
    have hsub : Filter.Tendsto (fun v : ℂ ↦ -Real.log ‖v * (1 - v)‖ - Real.log 4)
        (nhds (dyckCriticalCurve s)) (nhds (-Real.log ‖dyckCriticalCurve s *
          (1 - dyckCriticalCurve s)‖ - Real.log 4)) :=
      (hcont.sub (continuousAt_const (y := Real.log 4))).tendsto
    have hlim := (continuous_abs.tendsto _).comp hsub
    rw [h4, sub_self, abs_zero] at hlim
    exact hlim
  rw [ContinuousAt, hval, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun v ↦ ?_) hlim_log
  rw [Real.norm_eq_abs, dyckThermoPotential_def]
  split_ifs
  · rw [Complex.neg_re, Complex.log_re]
  · rw [Complex.ofReal_re, sub_self, abs_zero]; exact abs_nonneg _

/-- Conformal bijection `f_D` between `Metric.ball 0 (1 / 4)` and the interior domain
`{v : ℂ | v.re < 1 / 2 ∧ ‖v * (1 - v)‖ < 1 / 4}` with inverse `f_D⁻¹` (Eqs. (43)--(46)). -/
theorem dyckExcursionGenFun_bijOn_interior :
    Set.BijOn dyckExcursionGenFun (Metric.ball (0 : ℂ) (1 / 4 : ℝ))
      {v : ℂ | v.re < 1 / 2 ∧ ‖v * (1 - v)‖ < (1 / 4 : ℝ)} := by
  refine Set.InvOn.bijOn (f' := dyckExcursionGenFunInv) ⟨fun z _ ↦ dyckExcursionGenFun_left_inv z,
    fun v hv ↦ dyckExcursionGenFun_right_inv (by
      simp only [Set.mem_ofPred_eq] at hv; rw [Complex.sub_re, Complex.one_re, Complex.mul_re]
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]; linarith [hv.1])⟩
    (fun z hz ↦ ?_) (fun v hv ↦ ?_)
  · rw [Metric.mem_ball, dist_zero_right] at hz
    have hre14 : 0 < (1 - 4 * z).re := by
      have hre := Complex.re_le_norm (4 * z)
      rw [norm_mul, Complex.norm_ofNat] at hre
      rw [Complex.sub_re, Complex.one_re]; linarith
    refine ⟨?_, ?_⟩
    · simp only [dyckExcursionGenFun_apply, Complex.div_ofNat_re, Complex.sub_re, Complex.one_re]
      linarith [re_cpow_half_pos hre14]
    · rw [dyckExcursionGenFun_mul_one_sub]; exact hz
  · simp only [Set.mem_ofPred_eq] at hv
    rw [Metric.mem_ball, dist_zero_right,
      show dyckExcursionGenFunInv v = v * (1 - v) by simp only [dyckExcursionGenFunInv_apply]; ring]
    exact hv.2

/-! ### Order Parameter and Susceptibility Across Both Phases -/

/-- Inverse excursion length order parameter `m(v) = -v ψ_D'(v)` for `0 < v < 1/2`
(Eqs. (47)--(49)). -/
theorem dyckOrderParam_eq_neg_mul_deriv {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1 / 2) :
    -v * deriv (fun x : ℝ ↦ (dyckThermoPotential x).re) v = dyckOrderParam v := by
  have hev : (fun x : ℝ ↦ (dyckThermoPotential x).re) =ᶠ[nhds v]
      (fun x : ℝ ↦ -Real.log (x * (1 - x))) := by
    filter_upwards [Ioo_mem_nhds hv0 hv1] with x hx
    have hpos : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr (by linarith [hx.2]))
    have hreal : (x : ℂ) * (1 - (x : ℂ)) = ((x * (1 - x) : ℝ) : ℂ) := by push_cast; ring
    have hnorm : ‖(x : ℂ) * (1 - (x : ℂ))‖ < 1 / 4 := by
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg hpos.le]; nlinarith [hx.2]
    rw [dyckThermoPotential_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx.2, hnorm⟩ h),
      hreal, ← Complex.ofReal_log hpos.le, Complex.neg_re, Complex.ofReal_re]
  rw [hev.deriv_eq, dyckOrderParam_def, ite_eq_left_iff.mpr (fun h ↦ absurd hv1.le h)]
  have hprod : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * v) v := by
    convert (hasDerivAt_id v).mul ((hasDerivAt_const v 1).sub (hasDerivAt_id v)) using 1
    · ext x; simp
    · simp; ring
  have hlogd : HasDerivAt (fun x : ℝ ↦ -Real.log (x * (1 - x)))
      (-((1 - 2 * v) / (v * (1 - v)))) v :=
    (hprod.log (mul_ne_zero hv0.ne' (by linarith))).neg
  rw [hlogd.deriv]; field_simp [hv0.ne', (show 1 - v ≠ 0 by linarith)]

/-- Inverse excursion length order parameter `m(v) = -v ψ_D'(v) = 0` for `v > 1/2`
(Eqs. (47)--(49)). -/
theorem dyckOrderParam_eq_neg_mul_deriv_gt_half {v : ℝ} (hv : 1 / 2 < v) :
    -v * deriv (fun x : ℝ ↦ (dyckThermoPotential x).re) v = dyckOrderParam v := by
  have hev : (fun x : ℝ ↦ (dyckThermoPotential x).re) =ᶠ[nhds v] fun _ ↦ Real.log 4 := by
    filter_upwards [Ioi_mem_nhds hv] with x hx
    rw [Set.mem_Ioi] at hx
    rw [dyckThermoPotential_def, ite_eq_right_iff.mpr (fun h ↦ by simp only [Complex.ofReal_re] at h
                                                                  linarith [h.1]),
      Complex.ofReal_re]
  rw [hev.deriv_eq, deriv_const, mul_zero, dyckOrderParam_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hv))]

/-- Continuity of the order parameter `m(v)` at `v_{cr} = 1 / 2` with `m(1 / 2) = 0` (Eq. (49)). -/
theorem dyckOrderParam_continuousAt_half :
    ContinuousAt dyckOrderParam (1 / 2) ∧ dyckOrderParam (1 / 2) = 0 := by
  have hval : dyckOrderParam (1 / 2) = 0 := by
    rw [dyckOrderParam_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; norm_num
  refine ⟨?_, hval⟩
  have hev : dyckOrderParam =ᶠ[nhds (1 / 2 : ℝ)]
      (fun v : ℝ ↦ max ((1 - 2 * v) / (1 - v)) 0) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with v hv
    rw [Set.mem_Iio] at hv; rw [dyckOrderParam_def]
    split_ifs with hv2
    · exact (max_eq_left (div_nonneg (by linarith) (by linarith))).symm
    · exact (max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))).symm
  rw [continuousAt_congr hev]
  exact (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
    (continuousAt_const.sub continuousAt_id) (by norm_num)).max continuousAt_const)

/-- Susceptibility `-v m'(v) = v / (-1 + v)^2` for `v < 1/2` (repaired Eq. (50)). -/
theorem dyckSusceptibility_eq_neg_mul_deriv {v : ℝ} (hv1 : v < 1 / 2) :
    -v * deriv dyckOrderParam v = dyckSusceptibility v := by
  have hev : dyckOrderParam =ᶠ[nhds v] (fun x : ℝ ↦ (1 - 2 * x) / (1 - x)) := by
    filter_upwards [Iio_mem_nhds hv1] with x hx
    rw [Set.mem_Iio] at hx; rw [dyckOrderParam_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx.le h)]
  rw [hev.deriv_eq, dyckSusceptibility_def, ite_eq_left_iff.mpr (fun h ↦ absurd hv1 h)]
  have h1v : 1 - v ≠ 0 := by linarith
  have hd : HasDerivAt (fun x : ℝ ↦ (1 - 2 * x) / (1 - x))
      ((-2 * (1 - v) - (1 - 2 * v) * (-1)) / (1 - v) ^ 2) v := by
    convert ((hasDerivAt_const v 1).sub ((hasDerivAt_id v).const_mul 2)).div
      ((hasDerivAt_const v 1).sub (hasDerivAt_id v)) h1v using 1
    · ext x; simp
    · simp
  rw [hd.deriv, (show (-1 + v) ^ 2 = (1 - v) ^ 2 by ring)]
  field_simp [h1v]; ring

/-- Susceptibility `-v m'(v) = 0` for `v > 1/2` (repaired Eq. (50)). -/
theorem dyckSusceptibility_eq_neg_mul_deriv_gt_half {v : ℝ} (hv : 1 / 2 < v) :
    -v * deriv dyckOrderParam v = dyckSusceptibility v := by
  have hev : dyckOrderParam =ᶠ[nhds v] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hv] with x hx
    rw [Set.mem_Ioi] at hx
    rw [dyckOrderParam_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx))]
  rw [hev.deriv_eq, deriv_const, mul_zero, dyckSusceptibility_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd hv (not_lt.mpr h.le)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hv.ne')]

/-- Exact critical scaled variance `dyckSusceptibility (1 / 2) = 4 - Real.pi` at `v_{cr} = 1 / 2`
(repaired Eq. (50)). -/
theorem dyckSusceptibility_at_half : dyckSusceptibility (1 / 2) = 4 - Real.pi := by
  rw [dyckSusceptibility_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Second-order discontinuity jump of the scaled variance limit at `v_{cr} = 1 / 2`: left limit
`2`, critical value `4 - π`, and right limit `0` (repaired Eq. (50)). -/
theorem dyckSusceptibility_jump_at_half :
    Filter.Tendsto dyckSusceptibility (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 2) ∧
    Filter.Tendsto dyckSusceptibility (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0) := by
  refine ⟨?_, ?_⟩
  · have hcongr : Set.EqOn dyckSusceptibility (fun v : ℝ ↦ v / (-1 + v) ^ 2) (Set.Iio (1 / 2)) := by
      intro v hv; rw [Set.mem_Iio] at hv
      rw [dyckSusceptibility_def, ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]
    rw [Filter.tendsto_congr' (eventuallyEq_nhdsWithin_of_eqOn hcongr)]
    have hcont : ContinuousAt (fun v : ℝ ↦ v / (-1 + v) ^ 2) (1 / 2) :=
      continuousAt_id.div ((continuousAt_const.add continuousAt_id).pow 2) (by norm_num)
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds; norm_num
  · have hcongr : Set.EqOn dyckSusceptibility (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioi (1 / 2)) := by
      intro v hv; rw [Set.mem_Ioi] at hv
      rw [dyckSusceptibility_def, ite_eq_right_iff.mpr (fun h ↦ absurd hv (not_lt.mpr h.le)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hv.ne')]
    rw [Filter.tendsto_congr' (eventuallyEq_nhdsWithin_of_eqOn hcongr)]
    exact tendsto_const_nhds

/-! ### Unified Thermodynamic Limits Across All Phases -/

/-- Thermodynamic limit `lim_{S → ∞} (ln Z_S(1/v)) / S = Re ψ_D(v)` for all `v > 0`
(Eqs. (3), (46)). -/
theorem dyckThermoPotential_tendsto {v : ℝ} (hv : 0 < v) :
    Filter.Tendsto
      (fun S : ℕ ↦
        Real.log (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re /
          (S : ℝ))
      Filter.atTop (nhds (dyckThermoPotential v).re) := by
  rcases lt_trichotomy v (1 / 2) with hlt | rfl | hgt
  · exact dyckThermoPotential_tendsto_lt_half hv hlt
  · exact dyckThermoPotential_tendsto_half
  · exact dyckThermoPotential_tendsto_gt_half hgt

/-- Order parameter thermodynamic limit `lim_{S → ∞} ⟨N⟩_{S,v} / S = m(v)` for all `v > 0`
(Eqs. (47), (49)). -/
theorem dyckOrderParam_tendsto {v : ℝ} (hv : 0 < v) :
    Filter.Tendsto (fun S : ℕ ↦ dyckMeanExcursions S v / (S : ℝ)) Filter.atTop
      (nhds (dyckOrderParam v)) := by
  rcases lt_trichotomy v (1 / 2) with hlt | rfl | hgt
  · exact dyckOrderParam_tendsto_lt_half hv hlt
  · exact dyckOrderParam_tendsto_half
  · exact dyckOrderParam_tendsto_gt_half hgt

/-- Unified scaled-variance thermodynamic limit
`lim_{S → ∞} (⟨N^2⟩_{S,v} - ⟨N⟩_{S,v}^2) / S = χ(v)` for all `v > 0`
(`v / (-1 + v)^2` for `v < 1/2`, `4 - π` at `v = 1/2`, `0` for `v > 1/2`; repaired Eq. (50)). -/
theorem dyckVariance_tendsto {v : ℝ} (hv : 0 < v) :
    Filter.Tendsto
      (fun S : ℕ ↦ (dyckMeanSqExcursions S v - dyckMeanExcursions S v ^ 2) / (S : ℝ))
      Filter.atTop (nhds (dyckSusceptibility v)) := by
  rcases lt_trichotomy v (1 / 2) with hlt | rfl | hgt
  · rw [dyckSusceptibility_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    exact dyckVariance_tendsto_lt_half hv hlt
  · rw [dyckSusceptibility_at_half]
    exact dyckVariance_tendsto_half
  · rw [dyckSusceptibility_def, ite_eq_right_iff.mpr (fun h ↦ absurd hgt (not_lt.mpr h.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne')]
    exact dyckVariance_tendsto_gt_half hgt

/-! ### Complex-Plane Thermodynamic Limits Inside and Outside the Critical Curve -/

private lemma hasDerivAt_dyckExcursionGenFun {z : ℂ} (hz : 1 - 4 * z ∈ Complex.slitPlane) :
    HasDerivAt dyckExcursionGenFun ((1 - 4 * z) ^ ((-1 / 2 : ℝ) : ℂ)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - 4 * w) (-4) z := by
    simpa using ((hasDerivAt_id z).const_mul (4 : ℂ)).const_sub 1
  have hpow := (HasDerivAt.cpow_const (hasDerivAt_id _) hz (c := ((1 / 2 : ℝ) : ℂ))).comp z hlin
  have hderiv :
      -(((1 / 2 : ℝ) : ℂ) * (1 - 4 * z) ^ (((1 / 2 : ℝ) : ℂ) - 1) * (-4)) / 2 =
        (1 - 4 * z) ^ ((-1 / 2 : ℝ) : ℂ) := by
    rw [show (((1 / 2 : ℝ) : ℂ) - 1) = ((-1 / 2 : ℝ) : ℂ) by push_cast; norm_num]
    push_cast; ring
  rw [← hderiv]
  have heq : dyckExcursionGenFun =
      fun w : ℂ ↦ (1 - (1 - 4 * w) ^ ((1 / 2 : ℝ) : ℂ)) / 2 := funext dyckExcursionGenFun_apply
  rw [heq]
  simpa [Function.comp_def] using (hpow.const_sub 1).div_const 2

/-- Complex-plane interior thermodynamic limit (`v ≠ 0`, `Re v < 1 / 2`, `‖v(1 - v)‖ < 1 / 4`):
eventually `Z_S(1/v) ≠ 0` and `(ln Z_S(1/v)) / S` has real part converging to
`Re(-ln(v(1 - v))) = Re ψ_D(v)` (Equations (3), (46)). -/
theorem dyckThermoPotential_tendsto_complex_interior {v : ℂ} (hv0 : v ≠ 0)
    (hv_re : v.re < 1 / 2) (hv_norm : ‖v * (1 - v)‖ < 1 / 4) :
    (∀ᶠ S : ℕ in Filter.atTop,
      fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S v⁻¹ ≠ 0) ∧
    Filter.Tendsto
      (fun S : ℕ ↦
        (finiteThermoPotential
          (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ))) S v⁻¹).re)
      Filter.atTop (nhds (dyckThermoPotential v).re) := by
  let w : ℕ → ℂ := fun s ↦ (dyckExcursionWeight s : ℂ)
  let z₀ : ℂ := v * (1 - v)
  let R : ℝ≥0 := ⟨(‖z₀‖ + 1 / 4) / 2, by positivity⟩
  have hR : 0 < R := by change (0 : ℝ) < (‖z₀‖ + 1 / 4) / 2; positivity
  have hz₀_lt_R : ‖z₀‖ < (R : ℝ) := by change ‖z₀‖ < (‖z₀‖ + 1 / 4) / 2; linarith [hv_norm]
  have hR_lt : (R : ℝ) < 1 / 4 := by change (‖z₀‖ + 1 / 4) / 2 < 1 / 4; linarith [hv_norm]
  have hw : Summable (fun s : ℕ ↦ ‖w (s + 1)‖ * (R : ℝ) ^ (s + 1)) := by
    have hgeom : Summable (fun s : ℕ ↦ (R : ℝ) * (4 * (R : ℝ)) ^ s) :=
      (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left (R : ℝ)
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun s ↦ ?_
    have hcat : (catalan s : ℝ) ≤ (4 : ℝ) ^ s := by exact_mod_cast catalan_le_four_pow s
    calc ‖w (s + 1)‖ * (R : ℝ) ^ (s + 1)
        = (catalan s : ℝ) * (R : ℝ) ^ (s + 1) := by simp [w]
      _ ≤ (4 : ℝ) ^ s * (R : ℝ) ^ (s + 1) := by gcongr
      _ = (R : ℝ) * (4 * (R : ℝ)) ^ s := by rw [mul_pow, pow_succ']; ring
  have hbox_eq : ∀ z : ℂ, ‖z‖ < 1 / 4 → boxGeneratingFun w z = dyckExcursionGenFun z :=
    fun z hz ↦ by rw [boxGeneratingFun_def]; exact (hasSum_dyckExcursionWeight hz).tsum_eq
  have hz₀_re : 0 < (1 - 2 * v).re := by
    rw [Complex.sub_re, Complex.one_re, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]; linarith
  have hfz₀ : dyckExcursionGenFun z₀ = v := by
    rw [show z₀ = dyckExcursionGenFunInv v by simp [dyckExcursionGenFunInv_apply]; ring,
      dyckExcursionGenFun_right_inv hz₀_re]
  have hzero : 1 - v⁻¹ * boxGeneratingFun w z₀ = 0 := by
    rw [hbox_eq z₀ hv_norm, hfz₀, inv_mul_cancel₀ hv0, sub_self]
  have huniq : ∀ z ∈ Metric.ball (0 : ℂ) R, 1 - v⁻¹ * boxGeneratingFun w z = 0 → z = z₀ := by
    intro z hz hgz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [hbox_eq z (hz.trans hR_lt)] at hgz
    have hv_eq : dyckExcursionGenFun z = v := by
      have hmul : v⁻¹ * dyckExcursionGenFun z = 1 := by linear_combination -hgz
      calc dyckExcursionGenFun z = v * (v⁻¹ * dyckExcursionGenFun z) := by
            rw [← mul_assoc, mul_inv_cancel₀ hv0, one_mul]
        _ = v := by rw [hmul, mul_one]
    calc z = dyckExcursionGenFunInv (dyckExcursionGenFun z) := (dyckExcursionGenFun_left_inv z).symm
      _ = dyckExcursionGenFunInv v := by rw [hv_eq]
      _ = z₀ := by simp [dyckExcursionGenFunInv_apply, z₀]; ring
  have hslit : 1 - 4 * z₀ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hnorm4 : ‖4 * z₀‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith [hv_norm]
    rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (4 * z₀)]
  have hderiv : deriv (fun z : ℂ ↦ 1 - v⁻¹ * boxGeneratingFun w z) z₀ ≠ 0 := by
    have hev : (fun z : ℂ ↦ 1 - v⁻¹ * boxGeneratingFun w z) =ᶠ[nhds z₀]
        fun z : ℂ ↦ 1 - v⁻¹ * dyckExcursionGenFun z := by
      filter_upwards [(Metric.isOpen_ball (x := (0 : ℂ)) (ε := (1 / 4 : ℝ))).mem_nhds
        (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hv_norm))] with z hz
      rw [hbox_eq z (by rwa [Metric.mem_ball, dist_zero_right] at hz)]
    have hfd := ((hasDerivAt_dyckExcursionGenFun hslit).const_mul v⁻¹).const_sub 1
    rw [hev.deriv_eq, hfd.deriv]
    have h14_ne : 1 - 4 * z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hslit
    rw [neg_ne_zero]
    refine mul_ne_zero (inv_ne_zero hv0) ?_
    rw [Complex.cpow_def_of_ne_zero h14_ne]
    exact Complex.exp_ne_zero _
  obtain ⟨_, _, hev_ne, hlim⟩ := ramThermoPotential_tendsto_outside hR hw (inv_ne_zero hv0)
    (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hz₀_lt_R)) hzero hderiv huniq
  have hpot : (dyckThermoPotential v).re = -Real.log ‖z₀‖ := by
    rw [dyckThermoPotential_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hv_re, hv_norm⟩ h),
      Complex.neg_re, Complex.log_re]
  exact ⟨hev_ne, hpot ▸ hlim⟩

private lemma re_cpow_half_nonneg {w : ℂ} (hw : 0 ≤ w.re) : 0 ≤ (w ^ ((1 / 2 : ℝ) : ℂ)).re := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  · have harg := Complex.abs_arg_le_pi_div_two_iff.mpr hw
    rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re,
      show (Complex.log w * ((1 / 2 : ℝ) : ℂ)).im = w.arg / 2 by simp [Complex.log_im]; ring]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [abs_le.mp harg, Real.pi_pos], by linarith [abs_le.mp harg, Real.pi_pos]⟩)

private lemma norm_cpow_half (w : ℂ) : ‖w ^ ((1 / 2 : ℝ) : ℂ)‖ = Real.sqrt ‖w‖ := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  · rw [Complex.cpow_def_of_ne_zero hw0, Complex.norm_exp,
      show (Complex.log w * ((1 / 2 : ℝ) : ℂ)).re = Real.log ‖w‖ / 2 by
        simp [Complex.log_re]; ring,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.mpr hw0), mul_one_div]

private lemma continuousAt_dyckExcursionGenFun_of_closedBall {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 4)) : ContinuousAt dyckExcursionGenFun z := by
  by_cases hz4 : z = 1 / 4
  · subst hz4
    have hpow_lim : Filter.Tendsto (fun w : ℂ ↦ (1 - 4 * w) ^ ((1 / 2 : ℝ) : ℂ))
        (nhds (1 / 4 : ℂ)) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrt : Filter.Tendsto (fun w : ℂ ↦ Real.sqrt ‖1 - 4 * w‖)
          (nhds (1 / 4 : ℂ)) (nhds (Real.sqrt ‖1 - 4 * (1 / 4 : ℂ)‖)) :=
        ((continuous_const.sub (continuous_const.mul continuous_id)).norm.sqrt).continuousAt
      have h0 : Real.sqrt ‖1 - 4 * (1 / 4 : ℂ)‖ = 0 := by norm_num
      rw [h0] at hrt
      exact hrt.congr fun w ↦ (norm_cpow_half (1 - 4 * w)).symm
    have hlim : Filter.Tendsto dyckExcursionGenFun (nhds (1 / 4 : ℂ)) (nhds (1 / 2 : ℂ)) := by
      have heq : (1 / 2 : ℂ) = (1 - (0 : ℂ)) / 2 := by ring
      rw [heq]
      exact ((tendsto_const_nhds.sub hpow_lim).div_const 2).congr fun w ↦
        (dyckExcursionGenFun_apply w).symm
    have hval : dyckExcursionGenFun (1 / 4 : ℂ) = 1 / 2 := dyckCritical_point.1
    rw [ContinuousAt, hval]; exact hlim
  · rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hnorm4 : ‖4 * z‖ ≤ 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
    have hre4 : (4 * z).re < 1 := by
      by_contra hle; push Not at hle
      have hsq : (4 * z).re ^ 2 + (4 * z).im ^ 2 ≤ 1 := by
        have hsq' : ‖4 * z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hnorm4
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hsq'
        exact hsq'
      have hre1 : (4 * z).re = 1 := by nlinarith [sq_nonneg (4 * z).im]
      have him0 : (4 * z).im = 0 := by nlinarith
      exact hz4 (by
        have h4z : 4 * z = 1 := Complex.ext hre1 him0
        linear_combination (1 / 4 : ℂ) * h4z)
    have hslit : 1 - 4 * z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left; rw [Complex.sub_re, Complex.one_re]; linarith
    exact (hasDerivAt_dyckExcursionGenFun hslit).continuousAt

/-- Complex-plane exterior thermodynamic limit (`v ≠ 0`, `1 / 2 < Re v ∨ 1 / 4 < ‖v(1 - v)‖`):
eventually `Z_S(1/v) ≠ 0` and `(ln Z_S(1/v)) / S` has real part converging to
`ln 4 = Re ψ_D(v)` (Equations (3), (13), (46)). -/
theorem dyckThermoPotential_tendsto_complex_exterior {v : ℂ} (hv0 : v ≠ 0)
    (hv_ext : 1 / 2 < v.re ∨ 1 / 4 < ‖v * (1 - v)‖) :
    (∀ᶠ S : ℕ in Filter.atTop,
      fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S v⁻¹ ≠ 0) ∧
    Filter.Tendsto
      (fun S : ℕ ↦
        (finiteThermoPotential
          (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ))) S v⁻¹).re)
      Filter.atTop (nhds (dyckThermoPotential v).re) := by
  let g : ℂ → ℂ := fun z ↦ 1 - v⁻¹ * dyckExcursionGenFun z
  have hg_ne_closed : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 4), g z ≠ 0 := fun z hz hgz ↦ by
    have hfv : dyckExcursionGenFun z = v := by
      have hmul : v⁻¹ * dyckExcursionGenFun z = 1 := by linear_combination -hgz
      calc dyckExcursionGenFun z = v * (v⁻¹ * dyckExcursionGenFun z) := by
            rw [← mul_assoc, mul_inv_cancel₀ hv0, one_mul]
        _ = v := by rw [hmul, mul_one]
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rcases hv_ext with hre | hnorm
    · have h14_re : 0 ≤ (1 - 4 * z).re := by
        have h4 : (4 * z).re ≤ 1 := by
          have := Complex.re_le_norm (4 * z)
          rw [norm_mul, Complex.norm_ofNat] at this; linarith
        rw [Complex.sub_re, Complex.one_re]; linarith
      have hv_le : v.re ≤ 1 / 2 := by
        rw [← hfv, dyckExcursionGenFun_apply, Complex.div_ofNat_re, Complex.sub_re, Complex.one_re]
        linarith [re_cpow_half_nonneg h14_re]
      linarith
    · have hnorm_le : ‖v * (1 - v)‖ ≤ 1 / 4 := by
        rw [← hfv, dyckExcursionGenFun_mul_one_sub]; exact hz
      linarith
  have hsub_int : Metric.closedBall (0 : ℂ) (1 / 4) ⊆ interior {z : ℂ | g z ≠ 0} := fun z hz ↦ by
    have hg_cont : ContinuousAt g z :=
      continuousAt_const.sub
        (continuousAt_const.mul (continuousAt_dyckExcursionGenFun_of_closedBall hz))
    exact mem_interior_iff_mem_nhds.mpr (hg_cont.eventually_ne (hg_ne_closed z hz))
  obtain ⟨δ, hδ0, hδ_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) (1 / 4)).exists_thickening_subset_open isOpen_interior hsub_int
  let ρ : ℂ := 1 / 4
  let φ : ℝ := Real.pi / 4
  let R : ℝ := 1 + min (1 / 2) (2 * δ)
  let D : Set ℂ := Combinatorics.Analytic.rescaledDeltaDomain ρ φ R
  have hφ0 : 0 < φ := by dsimp [φ]; positivity
  have hφπ : φ < Real.pi / 2 := by dsimp [φ]; linarith [Real.pi_pos]
  have hR : 1 < R := lt_add_of_pos_right 1 (lt_min (by norm_num) (by positivity))
  have hg_ne_D : ∀ z ∈ D, g z ≠ 0 := fun z hz ↦ by
    rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff,
      Combinatorics.Analytic.mem_deltaDomain_iff] at hz
    have hz_norm : ‖z‖ < 1 / 4 + δ / 2 := by
      have h4z : ‖z / ρ‖ = 4 * ‖z‖ := by rw [norm_div, show ‖ρ‖ = 1 / 4 by norm_num [ρ]]; ring
      have hle : R ≤ 1 + 2 * δ := by dsimp [R]; linarith [min_le_right (1 / 2 : ℝ) (2 * δ)]
      linarith [hz.1, h4z]
    let y : ℂ := if ‖z‖ ≤ 1 / 4 then z else (((1 / 4 : ℝ) / ‖z‖ : ℝ) : ℂ) * z
    have hy_mem : y ∈ Metric.closedBall (0 : ℂ) (1 / 4) := by
      dsimp [y]; split_ifs with hle
      · simpa [Metric.mem_closedBall, dist_zero_right] using hle
      · have hzpos : 0 < ‖z‖ := by linarith
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hzpos.ne']
    have hdist : dist z y < δ := by
      dsimp [y]; split_ifs with hle
      · simp [hδ0]
      · have hzpos : 0 < ‖z‖ := by linarith
        have hsub : z - (((1 / 4 : ℝ) / ‖z‖ : ℝ) : ℂ) * z =
            (((1 - (1 / 4 : ℝ) / ‖z‖ : ℝ)) : ℂ) * z := by push_cast; ring
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hzpos).mpr (by linarith))),
          sub_mul, one_mul, div_mul_cancel₀ _ hzpos.ne']
        linarith
    exact interior_subset (hδ_sub (Metric.mem_thickening_iff.mpr ⟨y, hy_mem, hdist⟩))
  let F : ℂ → ℂ := fun z ↦ (g z)⁻¹
  have h14_D : ∀ z ∈ D, 1 - 4 * z ∈ Complex.slitPlane := fun z hz ↦ by
    simpa [ρ, div_eq_mul_inv, mul_comm] using
      Combinatorics.Analytic.one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain hφ0.le hz
  have hF_diff : DifferentiableOn ℂ F D := by
    have hg_diff : DifferentiableOn ℂ g D := fun z hz ↦
      ((hasDerivAt_dyckExcursionGenFun (h14_D z hz)).differentiableAt.const_mul v⁻¹
        |>.const_sub 1).differentiableWithinAt
    exact hg_diff.inv hg_ne_D
  let q : ℂ := 1 - v⁻¹ / 2
  have hq_eq : g (1 / 4 : ℂ) = q := by
    dsimp [g, q]; rw [dyckCritical_point.1]; ring
  have hq : q ≠ 0 := hq_eq ▸ hg_ne_closed (1 / 4) (by simp [Metric.mem_closedBall])
  let b : ℂ := v⁻¹ / 2
  have hb : b ≠ 0 := div_ne_zero (inv_ne_zero hv0) two_ne_zero
  let c : ℂ := -b / q ^ 2
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) (pow_ne_zero 2 hq)
  let α : ℂ := -1 / 2
  have hα : ∀ k : ℕ, α ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [α, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re] at hre
    have h2 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
    exact absurd (by exact_mod_cast h2 : (1 : ℕ) = 2 * k) (by omega)
  have hF_exp : (fun z : ℂ ↦ F z - q⁻¹ - c * (1 - z / ρ) ^ (-α))
      =o[nhdsWithin ρ D] fun z ↦ ‖1 - z / ρ‖ ^ (-α.re) := by
    have hid : ∀ z : ℂ, g z ≠ 0 → F z - q⁻¹ - c * (1 - z / ρ) ^ (-α) =
        (b ^ 2 / (q ^ 2 * g z)) * (1 - 4 * z) := fun z hgz ↦ by
      let u : ℂ := (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ)
      have hu_sq : u ^ 2 = 1 - 4 * z := by
        by_cases h0 : 1 - 4 * z = 0
        · simp [u, h0]
        · rw [show u ^ 2 = u * u from sq u, show u = (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ) from rfl,
            ← Complex.cpow_add _ _ h0]; push_cast; norm_num
      have hg_eq : g z = q + b * u := by
        simp only [g, q, b, u, dyckExcursionGenFun_apply]; ring
      have hpow_eq : (1 - z / ρ) ^ (-α) = u := by
        rw [show 1 - z / ρ = 1 - 4 * z by simp only [ρ]; ring,
          show (-α : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp only [α]; push_cast; ring]
      rw [hpow_eq, ← hu_sq]
      change (g z)⁻¹ - q⁻¹ - (-b / q ^ 2) * u = (b ^ 2 / (q ^ 2 * g z)) * u ^ 2
      have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
      field_simp [hgz, hq, hq2]
      rw [hg_eq]; ring
    have hquot_lim : Filter.Tendsto (fun z : ℂ ↦ b ^ 2 / (q ^ 2 * g z))
        (nhdsWithin ρ D) (nhds (b ^ 2 / (q ^ 2 * q))) := by
      have hg_cont : ContinuousAt g ρ :=
        continuousAt_const.sub (continuousAt_const.mul
          (continuousAt_dyckExcursionGenFun_of_closedBall (by simp [ρ, Metric.mem_closedBall])))
      have hgρ : g ρ = q := by simpa [ρ] using hq_eq
      have hcont : ContinuousAt (fun z : ℂ ↦ b ^ 2 / (q ^ 2 * g z)) ρ :=
        continuousAt_const.div (continuousAt_const.mul hg_cont)
          (mul_ne_zero (pow_ne_zero 2 hq) (hgρ ▸ hq))
      have hlim : Filter.Tendsto (fun z : ℂ ↦ b ^ 2 / (q ^ 2 * g z))
          (nhdsWithin ρ D) (nhds (b ^ 2 / (q ^ 2 * g ρ))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hgρ] at hlim
    have hO : (fun z : ℂ ↦ b ^ 2 / (q ^ 2 * g z)) =O[nhdsWithin ρ D] fun _ ↦ (1 : ℝ) :=
      hquot_lim.isBigO_one ℝ
    have ho : (fun z : ℂ ↦ 1 - 4 * z) =o[nhdsWithin ρ D] fun z ↦ ‖1 - z / ρ‖ ^ (-α.re) := by
      have hre_half : -α.re = (1 / 2 : ℝ) := by simp [α]; norm_num
      rw [hre_half]
      refine (Asymptotics.isLittleO_of_tendsto (fun z hz ↦ ?_) ?_).of_norm_left
      · have hz0 : ‖1 - z / ρ‖ = 0 := by
          by_contra hne
          exact hne ((Real.rpow_eq_zero (norm_nonneg _) (by norm_num)).mp hz)
        rw [show 1 - 4 * z = 1 - z / ρ by simp [ρ]; ring, hz0]
      · have hlim_sqrt : Filter.Tendsto (fun z : ℂ ↦ Real.sqrt ‖1 - 4 * z‖)
            (nhdsWithin ρ D) (nhds 0) := by
          have hc : ContinuousAt (fun z : ℂ ↦ Real.sqrt ‖1 - 4 * z‖) ρ :=
            ((continuous_const.sub (continuous_const.mul continuous_id)).norm.sqrt).continuousAt
          simpa [ρ] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have heq_norm : Filter.Tendsto (fun z : ℂ ↦ (‖1 - 4 * z‖ / ‖1 - z / ρ‖ ^ (1 / 2 : ℝ)))
            (nhdsWithin ρ D) (nhds 0) := by
          refine hlim_sqrt.congr fun z ↦ ?_
          rw [show 1 - z / ρ = 1 - 4 * z by simp [ρ]; ring, ← Real.sqrt_eq_rpow]
          by_cases h0 : ‖1 - 4 * z‖ = 0
          · simp [h0]
          · have hspos : 0 < Real.sqrt ‖1 - 4 * z‖ :=
              Real.sqrt_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
            rw [eq_div_iff hspos.ne', Real.mul_self_sqrt (norm_nonneg _)]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using heq_norm
    have hmul := hO.mul_isLittleO ho
    simp only [one_mul] at hmul
    refine hmul.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hid z (hg_ne_D z hz)).symm
  have htrans := singularity_transfer_asymptotic hφ0 hφπ hR hc (by norm_num [ρ]) hα hF_diff hF_exp
  have hcoeff : ∀ S : ℕ, iteratedDeriv S F 0 / (S.factorial : ℂ) = dyckZ0 v⁻¹ S := by
    let r₀ : ℝ := min (asepConvRadius v) (1 / 4) / 2
    have hr₀_pos : 0 < r₀ := by
      dsimp [r₀]; exact half_pos (lt_min (asepConvRadius_pos hv0) (by norm_num))
    have hr₀_lt : r₀ < min (asepConvRadius v) (1 / 4) :=
      half_lt_self (lt_min (asepConvRadius_pos hv0) (by norm_num))
    have hsum_r₀ : Summable (fun S : ℕ ↦ dyckZ0 v⁻¹ S * (r₀ : ℂ) ^ S) := by
      have hlt : ‖(r₀ : ℂ)‖ < asepConvRadius (v⁻¹)⁻¹ := by
        rw [inv_inv, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
        exact lt_of_lt_of_le hr₀_lt (min_le_left _ _)
      exact (hasSum_dyckExcursionEnsembleGenFun (inv_ne_zero hv0) hlt).summable.congr fun S ↦ by
        rw [dyckZ0_def]
    obtain ⟨C, hC⟩ := (tendsto_zero_iff_norm_tendsto_zero.mp
      hsum_r₀.tendsto_atTop_zero).bddAbove_range
    let r₁ : ℝ≥0 := ⟨r₀ / 2, by positivity⟩
    have hr₁_pos : 0 < r₁ := by change (0 : ℝ) < r₀ / 2; positivity
    have hsum_r₁ : Summable (fun S : ℕ ↦ ‖dyckZ0 v⁻¹ S‖ * (r₁ : ℝ) ^ S) := by
      have hgeom : Summable (fun S : ℕ ↦ max C 0 * (1 / 2 : ℝ) ^ S) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun S ↦ ?_
      have hbd := (hC ⟨S, rfl⟩).trans (le_max_left C 0)
      dsimp only at hbd
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le] at hbd
      calc ‖dyckZ0 v⁻¹ S‖ * (r₁ : ℝ) ^ S
          = (‖dyckZ0 v⁻¹ S‖ * r₀ ^ S) * (1 / 2 : ℝ) ^ S := by
            rw [show (r₁ : ℝ) = r₀ * (1 / 2) by change r₀ / 2 = r₀ * (1 / 2); ring, mul_pow]; ring
        _ ≤ max C 0 * (1 / 2 : ℝ) ^ S := mul_le_mul_of_nonneg_right hbd (by positivity)
    have hfps_tsum := hasFPowerSeriesOnBall_ofScalars_of_summable hr₁_pos hsum_r₁
    have hF_fps : HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℂ (dyckZ0 v⁻¹))
        0 r₁ := by
      refine hfps_tsum.congr fun z hz ↦ ?_
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hz
      have hz_lt : ‖z‖ < r₀ := by
        have h1 : (‖z‖₊ : ℝ) < r₁ := by exact_mod_cast hz
        exact h1.trans (show (r₁ : ℝ) < r₀ by change r₀ / 2 < r₀; linarith)
      have hz_conv : ‖z‖ < asepConvRadius (v⁻¹)⁻¹ := by
        rw [inv_inv]; exact lt_of_lt_of_le (lt_trans hz_lt hr₀_lt) (min_le_left _ _)
      have hs := (hasSum_dyckExcursionEnsembleGenFun (inv_ne_zero hv0) hz_conv).congr_fun
        fun S ↦ by rw [← dyckZ0_def]
      dsimp only; rw [hs.tsum_eq]; simp [F, g, dyckExcursionEnsembleGenFun_apply]
    intro S
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hF_fps.factorial_smul 1 S,
      FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero S))]
  let w : ℕ → ℂ := fun s ↦ (dyckExcursionWeight s : ℂ)
  let K : ℂ := c / Complex.Gamma α
  have hK : K ≠ 0 := div_ne_zero hc (Complex.Gamma_ne_zero hα)
  have hK_pos : 0 < ‖K‖ := norm_pos_iff.mpr hK
  have hZ_asym : (fun S : ℕ ↦ fixedParticlePartition w S v⁻¹) ~[Filter.atTop]
      fun S : ℕ ↦ K * (S : ℂ) ^ (-(3 / 2 : ℂ)) * (4 : ℂ) ^ S := by
    have hrew : (fun S : ℕ ↦ c / Complex.Gamma α * (S : ℂ) ^ (α - 1) * (ρ ^ S)⁻¹) =
        fun S : ℕ ↦ K * (S : ℂ) ^ (-(3 / 2 : ℂ)) * (4 : ℂ) ^ S := by
      ext S
      rw [show α - 1 = -(3 / 2 : ℂ) by simp [α]; ring,
        show (ρ ^ S)⁻¹ = (4 : ℂ) ^ S by simp [ρ, inv_pow]]
    rw [hrew] at htrans
    refine htrans.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    dsimp only [Pi.sub_apply]
    rw [hcoeff S, show S = (S - 1) + 1 by omega, dyckZ0_succ]
  have hg_ne_top : ∀ᶠ S : ℕ in Filter.atTop,
      K * (S : ℂ) ^ (-(3 / 2 : ℂ)) * (4 : ℂ) ^ S ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    have hS0 : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine mul_ne_zero (mul_ne_zero hK ?_) (pow_ne_zero S (by norm_num))
    rw [Complex.cpow_def_of_ne_zero hS0]; exact Complex.exp_ne_zero _
  have hratio_lim : Filter.Tendsto
      (fun S : ℕ ↦ ‖fixedParticlePartition w S v⁻¹‖ /
        ‖K * (S : ℂ) ^ (-(3 / 2 : ℂ)) * (4 : ℂ) ^ S‖)
      Filter.atTop (nhds 1) := by
    have h1 := ((Asymptotics.isEquivalent_iff_tendsto_one hg_ne_top).mp hZ_asym).norm
    simpa [norm_div] using h1
  have hev_ne : ∀ᶠ S : ℕ in Filter.atTop, fixedParticlePartition w S v⁻¹ ≠ 0 := by
    filter_upwards [hratio_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hg_ne_top] with S hS hgS h0
    rw [h0, norm_zero, zero_div] at hS; linarith
  have hlog_ratio : Filter.Tendsto
      (fun S : ℕ ↦ Real.log (‖fixedParticlePartition w S v⁻¹‖ /
        ‖K * (S : ℂ) ^ (-(3 / 2 : ℂ)) * (4 : ℂ) ^ S‖) / (S : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_lim
    rw [Real.log_one] at h0
    simpa using h0.div_atTop tendsto_natCast_atTop_atTop
  have hlog_S : Filter.Tendsto (fun S : ℕ ↦ Real.log (S : ℝ) / (S : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hlog_g : Filter.Tendsto
      (fun S : ℕ ↦ Real.log ‖K * (S : ℂ) ^ (-(3 / 2 : ℂ)) * (4 : ℂ) ^ S‖ / (S : ℝ))
      Filter.atTop (nhds (Real.log 4)) := by
    have hK_div : Filter.Tendsto (fun S : ℕ ↦ Real.log ‖K‖ / (S : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcomb := (hK_div.sub (hlog_S.const_mul (3 / 2 : ℝ))).add_const (Real.log 4)
    rw [mul_zero, sub_zero, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS_norm : ‖(S : ℂ) ^ (-(3 / 2 : ℂ))‖ = (S : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hre : (-(3 / 2 : ℂ)).re = -(3 / 2 : ℝ) := by norm_num
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hSpos, hre]
    have h4_norm : ‖(4 : ℂ) ^ S‖ = (4 : ℝ) ^ S := by norm_num
    rw [norm_mul, norm_mul, hS_norm, h4_norm,
      Real.log_mul (mul_pos hK_pos (Real.rpow_pos_of_pos hSpos _)).ne' (by positivity),
      Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hSpos _).ne',
      Real.log_rpow hSpos, Real.log_pow, add_div, add_div, mul_div_cancel_left₀ _ hSpos.ne']
    ring
  have hlim_re : Filter.Tendsto
      (fun S : ℕ ↦ (finiteThermoPotential (fixedParticlePartition w) S v⁻¹).re)
      Filter.atTop (nhds (Real.log 4)) := by
    have hadd := hlog_ratio.add hlog_g
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hev_ne, hg_ne_top] with S hS hZ hG
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_div (norm_pos_iff.mpr hZ).ne' (norm_pos_iff.mpr hG).ne', sub_div,
      sub_add_cancel, finiteThermoPotential_apply, show (S : ℂ) = ((S : ℝ) : ℂ) by rfl,
      Complex.div_ofReal_re, Complex.log_re]
  have hpot : (dyckThermoPotential v).re = Real.log 4 := by
    have hnot : ¬ (v.re < 1 / 2 ∧ ‖v * (1 - v)‖ < (1 / 4 : ℝ)) := fun ⟨h1, h2⟩ ↦ by
      rcases hv_ext with h3 | h4 <;> linarith
    rw [dyckThermoPotential_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), Complex.ofReal_re]
  exact ⟨hev_ne, hpot ▸ hlim_re⟩


/-! ### Small-`s` Critical Curve Impact Angle and Zero-Density Asymptotics -/

/-- Exact quadratic displacement `(γ(s) - 1/2)^2 = (1 - e^{is})/4` along the critical curve
(repaired Eq. (51)). -/
theorem dyckCriticalCurve_sub_half_sq (s : ℝ) :
    (dyckCriticalCurve s - 1 / 2) ^ 2 = (1 - Complex.exp (Complex.I * (s : ℂ))) / 4 := by
  have hpoly := (dyckCriticalCurve_poly_eq s).1
  linear_combination -hpoly

/-- Exact distance `‖γ(s) - 1/2‖ = √(2 sin(s/2)) / 2` for `s ∈ [0, 2π]` (repaired Eq. (51)). -/
theorem dyckCriticalCurve_sub_half_norm {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 2 * Real.pi) :
    ‖dyckCriticalCurve s - 1 / 2‖ = Real.sqrt (2 * Real.sin (s / 2)) / 2 := by
  have hnorm_sq : ‖1 - Complex.exp (Complex.I * (s : ℂ))‖ ^ 2 = (2 * Real.sin (s / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, mul_comm Complex.I (s : ℂ),
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
      have h := Real.cos_two_mul (s / 2); rw [show 2 * (s / 2) = s by ring, Real.cos_sq'] at h
      linarith
    have hsc : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
    nlinarith
  have hsin_nn : 0 ≤ 2 * Real.sin (s / 2) :=
    mul_nonneg (by norm_num) (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  have hnorm_exp : ‖1 - Complex.exp (Complex.I * (s : ℂ))‖ = 2 * Real.sin (s / 2) := by
    nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * (s : ℂ)))]
  have hsq : ‖dyckCriticalCurve s - 1 / 2‖ ^ 2 = (Real.sqrt (2 * Real.sin (s / 2)) / 2) ^ 2 := by
    rw [← norm_pow, dyckCriticalCurve_sub_half_sq, norm_div, hnorm_exp, div_pow,
      Real.sq_sqrt hsin_nn]; norm_num
  nlinarith [norm_nonneg (dyckCriticalCurve s - 1 / 2), Real.sqrt_nonneg (2 * Real.sin (s / 2))]

private theorem one_sub_exp_I_polar (s : ℝ) :
    1 - Complex.exp (Complex.I * (s : ℂ)) =
      ((2 * Real.sin (s / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((s / 2 - Real.pi / 2 : ℝ) : ℂ)) := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_comm Complex.I (s : ℂ), Complex.exp_ofReal_mul_I_re,
      mul_comm Complex.I ((s / 2 - Real.pi / 2 : ℝ) : ℂ), Real.cos_sub_pi_div_two]
    have hcos : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
      have h := Real.cos_two_mul (s / 2); rw [show 2 * (s / 2) = s by ring, Real.cos_sq'] at h
      linarith
    linarith
  · simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, mul_comm Complex.I (s : ℂ),
      Complex.exp_ofReal_mul_I_im, mul_comm Complex.I ((s / 2 - Real.pi / 2 : ℝ) : ℂ),
      Real.sin_sub_pi_div_two]
    have hsin : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
      have h := Real.sin_two_mul (s / 2); rw [show 2 * (s / 2) = s by ring] at h; exact h
    linarith

/-- Small-`s` asymptotic `(γ(s) - 1/2) / √s → (1/2) e^{i 3π/4}` as `s → 0⁺`, establishing the
impact angle `3π/4` at `v_{cr} = 1/2` (repaired Eq. (51)). -/
theorem dyckCriticalCurve_impact_asymptotic :
    Filter.Tendsto
      (fun s : ℝ ↦ (dyckCriticalCurve s - 1 / 2) / (Real.sqrt s : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℂ) * Complex.exp (Complex.I * (3 * Real.pi / 4)))) := by
  have hev : (fun s : ℝ ↦ (dyckCriticalCurve s - 1 / 2) / (Real.sqrt s : ℂ)) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)]
      (fun s : ℝ ↦
        (1 / 2 : ℂ) * (Real.sqrt (Real.sin (s / 2) / (s / 2)) : ℂ) *
          Complex.exp (Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ))) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs
    rw [Set.mem_Ioo] at hs
    have hs0 : 0 < s := hs.1
    have hsin_pos : 0 < Real.sin (s / 2) :=
      Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [hs.2]⟩
    have hr_pos : 0 < 2 * Real.sin (s / 2) := by positivity
    set r : ℝ := 2 * Real.sin (s / 2)
    set φ : ℝ := s / 2 - Real.pi / 2
    have hpolar : 1 - Complex.exp (Complex.I * (s : ℂ)) =
        Complex.exp ((Real.log r : ℂ) + Complex.I * (φ : ℂ)) := by
      rw [one_sub_exp_I_polar s, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos]
    have him1 : -Real.pi < ((Real.log r : ℂ) + Complex.I * (φ : ℂ)).im := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add, φ]; linarith [Real.pi_pos]
    have him2 : ((Real.log r : ℂ) + Complex.I * (φ : ℂ)).im ≤ Real.pi := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add, φ]; linarith [hs.2, Real.pi_pos]
    have hcpow : (1 - Complex.exp (Complex.I * (s : ℂ))) ^ ((1 / 2 : ℝ) : ℂ) =
        (Real.sqrt r : ℂ) * Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (hpolar ▸ Complex.exp_ne_zero _), hpolar,
        Complex.log_exp him1 him2,
        show ((Real.log r : ℂ) + Complex.I * (φ : ℂ)) * ((1 / 2 : ℝ) : ℂ) =
          ((Real.log r / 2 : ℝ) : ℂ) + Complex.I * ((φ / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr_pos]
      ring_nf
    have hdiff : dyckCriticalCurve s - 1 / 2 =
        (1 / 2 : ℂ) * (Real.sqrt r : ℂ) *
          Complex.exp (Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ)) := by
      simp only [dyckCriticalCurve_apply, dyckExcursionGenFun_apply]
      rw [show 1 - 4 * (Complex.exp (Complex.I * (s : ℂ)) / 4) =
        1 - Complex.exp (Complex.I * (s : ℂ)) by ring, hcpow,
        show Complex.exp (Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ)) =
          -Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) by
          rw [show Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ) =
            Complex.I * ((φ / 2 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I by
            simp only [φ]; push_cast; ring,
            Complex.exp_add, Complex.exp_pi_mul_I]; ring]
      ring
    rw [hdiff, show (1 / 2 : ℂ) * (Real.sqrt r : ℂ) *
        Complex.exp (Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt s : ℂ) =
      (1 / 2 : ℂ) * ((Real.sqrt r : ℂ) / (Real.sqrt s : ℂ)) *
        Complex.exp (Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ)) by ring,
      ← Complex.ofReal_div, ← Real.sqrt_div hr_pos.le,
      show r / s = Real.sin (s / 2) / (s / 2) by simp only [r]; field_simp [hs0.ne']]
  rw [Filter.tendsto_congr' hev]
  have hsin_div : Filter.Tendsto (fun s : ℝ ↦ Real.sin (s / 2) / (s / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hhalf : Filter.Tendsto (fun s : ℝ ↦ s / 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hlim2 : Filter.Tendsto (fun s : ℝ ↦ s / 2) (nhds 0) (nhds ((0 : ℝ) / 2)) :=
          ((continuous_id : Continuous fun s : ℝ ↦ s).div_const 2).continuousAt.tendsto
        rw [zero_div] at hlim2; exact hlim2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs; exact half_pos hs
    have hd0 : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hslope := hd0.tendsto_slope_zero
    simp only [zero_add, Real.sin_zero, sub_zero, smul_eq_mul, inv_mul_eq_div] at hslope
    exact (hslope.mono_left (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht))).comp hhalf
  have hsqrt_lim : Filter.Tendsto
      (fun s : ℝ ↦ (Real.sqrt (Real.sin (s / 2) / (s / 2)) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℂ)) := by
    have h1 := (Real.continuous_sqrt.tendsto 1).comp hsin_div
    rw [Real.sqrt_one] at h1; exact (Complex.continuous_ofReal.tendsto 1).comp h1
  have hexp_lim : Filter.Tendsto
      (fun s : ℝ ↦ Complex.exp (Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Complex.exp (Complex.I * (3 * Real.pi / 4)))) := by
    have hcont : Continuous (fun s : ℝ ↦
        Complex.exp (Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_id : Continuous fun s : ℝ ↦ s).div_const 4).add continuous_const)))
    have hlim0 := hcont.tendsto 0
    rw [show Complex.exp (Complex.I * (((0 : ℝ) / 4 + 3 * Real.pi / 4 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (3 * Real.pi / 4)) by congr 1; push_cast; ring] at hlim0
    exact hlim0.mono_left nhdsWithin_le_nhds
  have hconst : Filter.Tendsto (fun _ : ℝ ↦ (1 / 2 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2 : ℂ)) := tendsto_const_nhds
  have hprod : Filter.Tendsto
      (fun s : ℝ ↦ (1 / 2 : ℂ) * (Real.sqrt (Real.sin (s / 2) / (s / 2)) : ℂ) *
        Complex.exp (Complex.I * ((s / 4 + 3 * Real.pi / 4 : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((1 / 2 : ℂ) * 1) * Complex.exp (Complex.I * (3 * Real.pi / 4)))) :=
    (hconst.mul hsqrt_lim).mul hexp_lim
  rw [mul_one] at hprod; exact hprod

/-- Radial speed `|d‖γ(s) - 1/2‖/ds|` along the Dyck critical curve (Equation (52)). -/
noncomputable def vSpeed (s : ℝ) : ℝ :=
  |deriv (fun t ↦ ‖dyckCriticalCurve t - 1 / 2‖) s|

/-- Unapplied definitional equation for `vSpeed`. -/
theorem vSpeed_def :
    vSpeed = fun s ↦ |deriv (fun t ↦ ‖dyckCriticalCurve t - 1 / 2‖) s| := by rfl

/-- Applied definitional equation for `vSpeed`. -/
@[simp] theorem vSpeed_apply (s : ℝ) :
    vSpeed s = |deriv (fun t ↦ ‖dyckCriticalCurve t - 1 / 2‖) s| := by rfl

private lemma dyckCriticalCurve_deriv_sub_half_norm {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) :
    deriv (fun t : ℝ ↦ ‖dyckCriticalCurve t - 1 / 2‖) s =
      Real.cos (s / 2) / (4 * Real.sqrt (2 * Real.sin (s / 2))) ∧
      0 < 2 * Real.sin (s / 2) ∧ Real.cos (s / 2) ≠ 0 := by
  have hs0 : 0 < s := by rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [Real.pi_pos]
  have hs2π : s < 2 * Real.pi := by rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [Real.pi_pos]
  have hr_pos : 0 < 2 * Real.sin (s / 2) :=
    mul_pos two_pos (Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hcos_ne : Real.cos (s / 2) ≠ 0 := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    · have hsin_pos : 0 < Real.sin (s / 2 - Real.pi / 2) :=
        Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      rw [show Real.cos (s / 2) = -Real.sin (s / 2 - Real.pi / 2) by
        rw [Real.sin_sub_pi_div_two]; ring]
      linarith
  have hcongr : (fun t : ℝ ↦ ‖dyckCriticalCurve t - 1 / 2‖) =ᶠ[nhds s]
      (fun t : ℝ ↦ Real.sqrt (2 * Real.sin (t / 2)) / 2) := by
    filter_upwards [Ioo_mem_nhds hs0 hs2π] with t ht
    rw [Set.mem_Ioo] at ht
    exact dyckCriticalCurve_sub_half_norm ht.1.le ht.2.le
  have hinner : HasDerivAt (fun t : ℝ ↦ 2 * Real.sin (t / 2)) (Real.cos (s / 2)) s := by
    convert ((Real.hasDerivAt_sin (s / 2)).comp s ((hasDerivAt_id s).div_const 2)).const_mul 2
      using 1
    · ext t; simp
    · ring
  have houter : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * Real.sin (t / 2)) / 2)
      (Real.cos (s / 2) / (4 * Real.sqrt (2 * Real.sin (s / 2)))) s := by
    rw [show (fun t : ℝ ↦ Real.sqrt (2 * Real.sin (t / 2)) / 2) =
        (fun t : ℝ ↦ (2 * Real.sin (t / 2)) ^ (1 / 2 : ℝ) / 2) by
      ext t; rw [Real.sqrt_eq_rpow]]
    convert (hinner.rpow_const (Or.inl hr_pos.ne')).div_const 2 using 1
    rw [show (2 * Real.sin (s / 2)) ^ ((1 / 2 : ℝ) - 1) =
        (Real.sqrt (2 * Real.sin (s / 2)))⁻¹ by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hr_pos.le,
        ← Real.sqrt_eq_rpow]]
    field_simp [(Real.sqrt_pos.mpr hr_pos).ne']; ring
  exact ⟨hcongr.deriv_eq ▸ houter.deriv, hr_pos, hcos_ne⟩

/-- Strict positivity of the radial speed `vSpeed s` away from `s = 0, π, 2π`
(repaired Equation (52)). -/
theorem vSpeed_pos {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) : 0 < vSpeed s := by
  obtain ⟨hd, hr_pos, hcos_ne⟩ := dyckCriticalCurve_deriv_sub_half_norm hs
  rw [vSpeed_apply, hd, abs_pos]
  exact div_ne_zero hcos_ne (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hr_pos).ne')

/-- Zero density `μ(|Δv|) = (2π |d|Δv|/ds|)⁻¹` parameterized by radial distance
`|Δv| = ‖γ(s) - 1/2‖` from `v_{cr} = 1/2` (repaired Eq. (52)). -/
noncomputable def dyckCurveZeroDensity (s : ℝ) : ℝ :=
  (2 * Real.pi * vSpeed s)⁻¹

/-- Unapplied definitional equation for `dyckCurveZeroDensity`. -/
theorem dyckCurveZeroDensity_def :
    dyckCurveZeroDensity = fun s ↦ (2 * Real.pi * vSpeed s)⁻¹ := by rfl

/-- Applied definitional equation for `dyckCurveZeroDensity`. -/
@[simp] theorem dyckCurveZeroDensity_apply (s : ℝ) :
    dyckCurveZeroDensity s = (2 * Real.pi * vSpeed s)⁻¹ := by rfl

/-- Strict positivity of `dyckCurveZeroDensity s` away from `s = 0, π, 2π` (Eq. (52)). -/
theorem dyckCurveZeroDensity_pos {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) :
    0 < dyckCurveZeroDensity s := by
  rw [dyckCurveZeroDensity_apply]
  exact inv_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (vSpeed_pos hs))

/-- Inward unit normal `n_dyck(s) = i γ'(s) / ‖γ'(s)‖` pointing into the interior of the Dyck
critical curve `γ(s) = f_D(e^{i s} / 4)` (Equations (7), (52)). -/
noncomputable def n_dyck (t : ℝ) : ℂ :=
  Complex.I * (deriv dyckCriticalCurve t / (‖deriv dyckCriticalCurve t‖ : ℂ))

/-- Unapplied definitional equation for `n_dyck`. -/
theorem n_dyck_def :
    n_dyck = fun t ↦ Complex.I * (deriv dyckCriticalCurve t / (‖deriv dyckCriticalCurve t‖ : ℂ)) :=
  by rfl

/-- Applied definitional equation for `n_dyck`. -/
@[simp] theorem n_dyck_apply (t : ℝ) :
    n_dyck t = Complex.I * (deriv dyckCriticalCurve t / (‖deriv dyckCriticalCurve t‖ : ℂ)) := by
  rfl

/-- Exact evaluation of `lineZeroDensityFromDeriv` along the Dyck critical curve `γ(s)` with
inward normal `n_dyck(s)`: equals `(2π)⁻¹` (Equations (7), (35), (52)). -/
theorem dyckCriticalCurve_lineZeroDensity {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) :
    lineZeroDensityFromDeriv (fun v : ℂ ↦ -Complex.log (v * (1 - v)))
      (fun _ : ℂ ↦ (Real.log 4 : ℂ)) dyckCriticalCurve n_dyck s = (2 * Real.pi)⁻¹ := by
  let ψPlus : ℂ → ℂ := fun v ↦ -Complex.log (v * (1 - v))
  let ψMinus : ℂ → ℂ := fun _ ↦ (Real.log 4 : ℂ)
  let z₀ : ℂ := Complex.exp (Complex.I * (s : ℂ)) / 4
  let v₀ : ℂ := dyckCriticalCurve s
  have hsin_ne : Real.sin s ≠ 0 := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    · have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) (by linarith)
      rw [show Real.sin s = -Real.sin (s - Real.pi) by rw [Real.sin_sub_pi]; ring]
      exact neg_ne_zero.mpr hpos.ne'
  have hz₀_slit : z₀ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right
    rw [show z₀ = Complex.exp ((s : ℂ) * Complex.I) / 4 by dsimp [z₀]; rw [mul_comm Complex.I],
      Complex.div_ofNat_im, Complex.exp_ofReal_mul_I_im]
    exact div_ne_zero hsin_ne (by norm_num)
  have h14_slit : 1 - 4 * z₀ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right
    rw [show 1 - 4 * z₀ = 1 - Complex.exp ((s : ℂ) * Complex.I) by
        dsimp [z₀]; rw [mul_comm Complex.I]; ring,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    exact neg_ne_zero.mpr hsin_ne
  have hz_der : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) / 4)
      (Complex.I * z₀) s := by
    have hmul : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I s := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
    convert (hmul.cexp.div_const (4 : ℂ)) using 1
    dsimp [z₀]; ring
  have hγ_der : HasDerivAt dyckCriticalCurve
      ((1 - 4 * z₀) ^ ((-1 / 2 : ℝ) : ℂ) * (Complex.I * z₀)) s := by
    rw [show dyckCriticalCurve = fun t : ℝ ↦
        dyckExcursionGenFun (Complex.exp (Complex.I * (t : ℂ)) / 4) from
      funext dyckCriticalCurve_apply]
    exact (hasDerivAt_dyckExcursionGenFun h14_slit).comp s hz_der
  have hγ_ne : deriv dyckCriticalCurve s ≠ 0 := by
    rw [hγ_der.deriv]
    have h14_ne : 1 - 4 * z₀ ≠ 0 := fun h0 ↦ by simp [h0] at h14_slit
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hz₀_slit
    refine mul_ne_zero ?_ (mul_ne_zero Complex.I_ne_zero hz₀_ne)
    rw [Complex.cpow_def_of_ne_zero h14_ne]; exact Complex.exp_ne_zero _
  have hnorm_ne : (‖deriv dyckCriticalCurve s‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hγ_ne
  have hnorm_c : (‖deriv dyckCriticalCurve s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
  have hpoly_der : (1 - 2 * v₀) * deriv dyckCriticalCurve s = Complex.I * z₀ := by
    have hprod_der : HasDerivAt (fun t : ℝ ↦ dyckCriticalCurve t * (1 - dyckCriticalCurve t))
        ((1 - 2 * v₀) * deriv dyckCriticalCurve s) s := by
      rw [hγ_der.deriv]
      convert hγ_der.mul ((hasDerivAt_const s (1 : ℂ)).sub hγ_der) using 1
      dsimp [v₀]; ring
    have heq_fn : (fun t : ℝ ↦ dyckCriticalCurve t * (1 - dyckCriticalCurve t)) =
        fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) / 4 :=
      funext fun t ↦ (dyckCriticalCurve_poly_eq t).1
    rw [heq_fn] at hprod_der
    exact hprod_der.unique hz_der
  have hv₀_poly : v₀ * (1 - v₀) = z₀ := (dyckCriticalCurve_poly_eq s).1
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hz₀_slit
  have hψPlus_der : deriv ψPlus v₀ = -(1 - 2 * v₀) / z₀ := by
    have hq : HasDerivAt (fun v : ℂ ↦ v * (1 - v)) (1 - 2 * v₀) v₀ :=
      ((hasDerivAt_id v₀).mul ((hasDerivAt_const v₀ (1 : ℂ)).sub (hasDerivAt_id v₀))).congr_deriv
        (by dsimp; ring)
    have hlog := (hq.clog (by simpa [hv₀_poly] using hz₀_slit)).neg
    have hlog' : HasDerivAt ψPlus (-((1 - 2 * v₀) / (v₀ * (1 - v₀)))) v₀ :=
      hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hlog'.deriv, hv₀_poly]
    ring
  have hjump : (deriv ψPlus v₀ - deriv ψMinus v₀) * deriv dyckCriticalCurve s = -Complex.I := by
    rw [show deriv ψMinus v₀ = 0 from deriv_const v₀ _, sub_zero, hψPlus_der]
    calc (-(1 - 2 * v₀) / z₀) * deriv dyckCriticalCurve s
        = -((1 - 2 * v₀) * deriv dyckCriticalCurve s) / z₀ := by ring
      _ = -(Complex.I * z₀) / z₀ := by rw [hpoly_der]
      _ = -Complex.I := by field_simp [hz₀_ne]
  have hγ_eq : deriv dyckCriticalCurve s =
      -Complex.I * (‖deriv dyckCriticalCurve s‖ : ℂ) * n_dyck s := by
    rw [n_dyck_apply]
    calc deriv dyckCriticalCurve s
        = -(Complex.I * Complex.I) * ((‖deriv dyckCriticalCurve s‖ : ℂ) /
            (‖deriv dyckCriticalCurve s‖ : ℂ)) * deriv dyckCriticalCurve s := by
          rw [Complex.I_mul_I, div_self hnorm_c]; ring
      _ = -Complex.I * (‖deriv dyckCriticalCurve s‖ : ℂ) *
            (Complex.I * (deriv dyckCriticalCurve s / (‖deriv dyckCriticalCurve s‖ : ℂ))) := by
          ring
  have hprod_n : (deriv ψPlus v₀ - deriv ψMinus v₀) * n_dyck s =
      ((‖deriv dyckCriticalCurve s‖⁻¹ : ℝ) : ℂ) := by
    have hneg : (deriv ψPlus v₀ - deriv ψMinus v₀) *
        (-Complex.I * (‖deriv dyckCriticalCurve s‖ : ℂ) * n_dyck s) = -Complex.I :=
      hγ_eq ▸ hjump
    push_cast
    calc (deriv ψPlus v₀ - deriv ψMinus v₀) * n_dyck s
        = ((deriv ψPlus v₀ - deriv ψMinus v₀) *
            (-Complex.I * (‖deriv dyckCriticalCurve s‖ : ℂ) * n_dyck s)) /
            (-Complex.I * (‖deriv dyckCriticalCurve s‖ : ℂ)) := by
          field_simp [Complex.I_ne_zero, hnorm_c]
      _ = (-Complex.I) / (-Complex.I * (‖deriv dyckCriticalCurve s‖ : ℂ)) := by rw [hneg]
      _ = (‖deriv dyckCriticalCurve s‖ : ℂ)⁻¹ := by field_simp [Complex.I_ne_zero, hnorm_c]
  have hψPlus_an : AnalyticAt ℂ ψPlus v₀ := by
    have hmul : AnalyticAt ℂ (fun v : ℂ ↦ v * (1 - v)) v₀ :=
      analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
    exact ((_root_.analyticAt_clog (by simpa [hv₀_poly] using hz₀_slit)).comp hmul).neg
  have hlim_val : Filter.Tendsto (fun δ : ℝ ↦
      ((deriv ψPlus (v₀ + (δ : ℂ) * n_dyck s) -
        deriv ψMinus (v₀ - (δ : ℂ) * n_dyck s)) * n_dyck s).re)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 ‖deriv dyckCriticalCurve s‖⁻¹) := by
    have hpath : ContinuousAt (fun δ : ℝ ↦ v₀ + (δ : ℂ) * n_dyck s) 0 :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hderiv_cont : ContinuousAt (deriv ψPlus) (v₀ + ((0 : ℝ) : ℂ) * n_dyck s) := by
      simpa using hψPlus_an.deriv.continuousAt
    have hlim_c : Filter.Tendsto (fun δ : ℝ ↦ deriv ψPlus (v₀ + (δ : ℂ) * n_dyck s))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (deriv ψPlus v₀)) := by
      have hcomp : ContinuousAt (fun δ : ℝ ↦ deriv ψPlus (v₀ + (δ : ℂ) * n_dyck s)) 0 :=
        hderiv_cont.comp (f := fun δ : ℝ ↦ v₀ + (δ : ℂ) * n_dyck s) hpath
      rw [show deriv ψPlus v₀ = deriv ψPlus (v₀ + ((0 : ℝ) : ℂ) * n_dyck s) by simp]
      exact hcomp.tendsto.mono_left nhdsWithin_le_nhds
    have hzero_m : deriv ψMinus v₀ = 0 := deriv_const _ _
    have htot := Complex.continuous_re.continuousAt.tendsto.comp
      ((hlim_c.sub (tendsto_const_nhds (x := (0 : ℂ)))).mul_const (n_dyck s))
    rw [sub_zero, ← sub_zero (deriv ψPlus v₀), ← hzero_m, hprod_n, Complex.ofReal_re] at htot
    exact htot.congr fun δ ↦ by
      have hzm : deriv ψMinus (v₀ - (δ : ℂ) * n_dyck s) = 0 := deriv_const _ _
      simp only [Function.comp_apply, hzero_m, hzm]
  rw [lineZeroDensityFromDeriv_apply]
  change (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun δ : ℝ ↦
      ((deriv ψPlus (v₀ + (δ : ℂ) * n_dyck s) -
        deriv ψMinus (v₀ - (δ : ℂ) * n_dyck s)) * n_dyck s).re) *
      ‖deriv dyckCriticalCurve s‖ / (2 * Real.pi) = (2 * Real.pi)⁻¹
  rw [hlim_val.limUnder_eq, inv_mul_cancel₀ hnorm_ne, one_div]

/-- Exact radial-density relation `dyckCurveZeroDensity s = lineZeroDensityFromDeriv / vSpeed s`
along the Dyck critical curve (Equations (7), (52)). -/
theorem dyckCurveZeroDensity_eq_div_vSpeed {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) :
    dyckCurveZeroDensity s =
      lineZeroDensityFromDeriv (fun v : ℂ ↦ -Complex.log (v * (1 - v)))
        (fun _ : ℂ ↦ (Real.log 4 : ℂ)) dyckCriticalCurve n_dyck s / vSpeed s := by
  rw [dyckCurveZeroDensity_apply, dyckCriticalCurve_lineZeroDensity hs, div_eq_mul_inv,
    ← mul_inv]

/-- Zero-density scaling limit `μ(|Δv|) / |Δv| → 4 / π` as `s → 0⁺` (repaired Eq. (52)). -/
theorem dyckCriticalCurve_density_ratio_limit :
    Filter.Tendsto
      (fun s : ℝ ↦ dyckCurveZeroDensity s / ‖dyckCriticalCurve s - 1 / 2‖)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (4 / Real.pi)) := by
  have hev : (fun s : ℝ ↦ dyckCurveZeroDensity s / ‖dyckCriticalCurve s - 1 / 2‖) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)]
      (fun s : ℝ ↦ 4 / (Real.pi * Real.cos (s / 2))) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs
    rw [Set.mem_Ioo] at hs
    have hs0 : 0 < s := hs.1
    have hcos_pos : 0 < Real.cos (s / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hs.2]⟩
    obtain ⟨hd, hr_pos, _⟩ := dyckCriticalCurve_deriv_sub_half_norm (Or.inl hs)
    have hv_pos : 0 < Real.cos (s / 2) / (4 * Real.sqrt (2 * Real.sin (s / 2))) :=
      div_pos hcos_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hr_pos))
    have hv : vSpeed s = Real.cos (s / 2) / (4 * Real.sqrt (2 * Real.sin (s / 2))) := by
      rw [vSpeed_apply, hd, abs_of_pos hv_pos]
    rw [dyckCurveZeroDensity_apply, hv,
      dyckCriticalCurve_sub_half_norm hs0.le (by linarith [hs.2, Real.pi_pos])]
    field_simp [(Real.sqrt_pos.mpr hr_pos).ne', Real.pi_ne_zero, hcos_pos.ne']
  rw [Filter.tendsto_congr' hev]
  have hcont : ContinuousAt (fun s : ℝ ↦ 4 / (Real.pi * Real.cos (s / 2))) 0 :=
    continuousAt_const.div
      (continuousAt_const.mul
        (Real.continuous_cos.comp
          ((continuous_id : Continuous fun s : ℝ ↦ s).div_const 2)).continuousAt)
      (by simp [Real.pi_ne_zero])
  convert hcont.tendsto.mono_left nhdsWithin_le_nhds; simp

end Papers.arxiv_2501_14953
