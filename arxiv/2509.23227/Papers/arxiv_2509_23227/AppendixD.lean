module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C Fetecau, Hansol Park, Vishnu
   Vaidya, "Global energy minimizers for a diffusion-aggregation model on sphere",
   arXiv:2509.23227, https://arxiv.org/abs/2509.23227, DOI:
   https://doi.org/10.1088/1361-6544/ae6961. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Binomial
public import Papers.arxiv_2509_23227.Defs

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Order.Field
import Papers.arxiv_2509_23227.SphereZonal
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Positivity, Continuity, Asymptotics, and Gamma Formula for $\kappa_2$

This module proves half-angle Beta-Gamma trigonometric integral identities, positivity and
continuity of the full-support zonal kernels and transition functions, generalized binomial
series expansions and $\eta \to -\infty$ limits, the explicit Gamma-function formula for
$\kappa_2$, strict log-convexity of $\Gamma$ giving the lower bound on the Gamma ratio, and the
linear-diffusion divergence $\lim_{m \to 1^+} \kappa_2(d, m) = +\infty$ under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2509_23227.integral_cos_half_rpow_mul_sin_half_rpow`,
  `Papers.arxiv_2509_23227.integral_sin_pow_mul_cos_eq_zero`
* `Papers.arxiv_2509_23227.fsKernel0_pos`, `Papers.arxiv_2509_23227.fsKernel1_pos`,
  `Papers.arxiv_2509_23227.transitionH_pos`, `Papers.arxiv_2509_23227.kappa2_pos`,
  `Papers.arxiv_2509_23227.fsG2_pos`, `Papers.arxiv_2509_23227.fsAuxH_pos`
* `Papers.arxiv_2509_23227.continuous_fsKernel0`,
  `Papers.arxiv_2509_23227.continuous_fsKernel1`,
  `Papers.arxiv_2509_23227.continuousOn_fsCenterRatio`,
  `Papers.arxiv_2509_23227.continuousOn_transitionH`
* `Papers.arxiv_2509_23227.integral_one_add_cos_div_rpow_mul_sin_pow_eq_tsum`,
  `Papers.arxiv_2509_23227.mul_integral_one_add_cos_div_rpow_mul_sin_pow_mul_cos_eq_tsum`,
  `Papers.arxiv_2509_23227.tendsto_transitionH_atBot`,
  `Papers.arxiv_2509_23227.inv_lim_transitionH_eq_kappa1`,
  `Papers.arxiv_2509_23227.tendsto_fsCenterRatio_atBot`,
  `Papers.arxiv_2509_23227.tendsto_fsG1_mul_fsG2_atBot`
* `Papers.arxiv_2509_23227.fsKernel0_neg_one_eq_gamma`,
  `Papers.arxiv_2509_23227.fsKernel1_neg_one_eq_gamma`,
  `Papers.arxiv_2509_23227.kappa2_eq_gamma`,
  `Papers.arxiv_2509_23227.strictConvexOn_log_Gamma`,
  `Papers.arxiv_2509_23227.log_Gamma_ineq_kappa2`,
  `Papers.arxiv_2509_23227.one_lt_gamma_ratio_rpow_kappa2`,
  `Papers.arxiv_2509_23227.tendsto_kappa2_nhdsGT_one`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology Interval

/-! ### Half-angle Beta-Gamma integrals and spherical trigonometric moments -/

private lemma sin_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (x := θ / 2) (by linarith [hθ.1])
    (by linarith [hθ.2, Real.pi_pos])

private lemma cos_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo (x := θ / 2)
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

private lemma sin_half_sq_chart :
    (∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt (fun x ↦ Real.sin (x / 2) ^ 2)
        (Real.sin (θ / 2) * Real.cos (θ / 2)) (Ioo 0 Real.pi) θ) ∧
    InjOn (fun x ↦ Real.sin (x / 2) ^ 2) (Ioo 0 Real.pi) ∧
    (fun x ↦ Real.sin (x / 2) ^ 2) '' Ioo 0 Real.pi = Ioo 0 1 := by
  refine ⟨fun θ _ ↦ ?_, fun x hx y hy hxy ↦ ?_, Subset.antisymm ?_ ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ ↦ Real.sin (x / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
      simpa using ((hasDerivAt_id θ).div_const 2).sin
    convert (h1.pow 2).hasDerivWithinAt using 1; ring
  · have hsx := sin_half_pos_of_mem_Ioo hx
    have hsy := sin_half_pos_of_mem_Ioo hy
    have hinj := Real.injOn_sin (x₁ := x / 2) (x₂ := y / 2)
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
      ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2]⟩ (by nlinarith)
    linarith
  · rintro _ ⟨θ, hθ, rfl⟩
    have hs := sin_half_pos_of_mem_Ioo hθ
    have hc := cos_half_pos_of_mem_Ioo hθ
    exact ⟨sq_pos_of_pos hs, by nlinarith [sq_pos_of_pos hc, Real.sin_sq_add_cos_sq (θ / 2)]⟩
  · intro u hu
    have hsu0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
    have hsu1 : Real.sqrt u < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hu.1.le hu.2
    refine ⟨2 * Real.arcsin (Real.sqrt u), ⟨by linarith [Real.arcsin_pos.mpr hsu0],
      by linarith [Real.arcsin_lt_pi_div_two.mpr hsu1]⟩, ?_⟩
    simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    rw [Real.sin_arcsin (by linarith) hsu1.le, Real.sq_sqrt hu.1.le]

private lemma cos_half_sin_half_pullback_eq (a b : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    |Real.sin (θ / 2) * Real.cos (θ / 2)| •
        ((Real.sin (θ / 2) ^ 2) ^ ((b + 1) / 2 - 1) *
          (1 - Real.sin (θ / 2) ^ 2) ^ ((a + 1) / 2 - 1)) =
      Real.cos (θ / 2) ^ a * Real.sin (θ / 2) ^ b := by
  have hs := sin_half_pos_of_mem_Ioo hθ
  have hc := cos_half_pos_of_mem_Ioo hθ
  have h1 : 1 - Real.sin (θ / 2) ^ 2 = Real.cos (θ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  simp only [smul_eq_mul, abs_of_pos (mul_pos hs hc), h1]
  rw [← Real.rpow_natCast (Real.sin (θ / 2)) 2, ← Real.rpow_natCast (Real.cos (θ / 2)) 2,
    ← Real.rpow_mul hs.le, ← Real.rpow_mul hc.le]
  calc Real.sin (θ / 2) * Real.cos (θ / 2) *
        (Real.sin (θ / 2) ^ ((2 : ℕ) * ((b + 1) / 2 - 1)) *
          Real.cos (θ / 2) ^ ((2 : ℕ) * ((a + 1) / 2 - 1)))
      = (Real.cos (θ / 2) ^ (1 : ℝ) * Real.cos (θ / 2) ^ (a - 1)) *
          (Real.sin (θ / 2) ^ (1 : ℝ) * Real.sin (θ / 2) ^ (b - 1)) := by
        rw [Real.rpow_one, Real.rpow_one]; push_cast; ring_nf
    _ = Real.cos (θ / 2) ^ a * Real.sin (θ / 2) ^ b := by
        rw [← Real.rpow_add hc, ← Real.rpow_add hs]; ring_nf

private lemma cos_half_rpow_mul_sin_half_rpow_integrable {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun θ ↦ Real.cos (θ / 2) ^ a * Real.sin (θ / 2) ^ b)
      volume 0 Real.pi := by
  obtain ⟨hderiv, hinj, himg⟩ := sin_half_sq_chart
  have hbeta : IntegrableOn
      (fun u : ℝ ↦ u ^ ((b + 1) / 2 - 1) * (1 - u) ^ ((a + 1) / 2 - 1))
      ((fun x ↦ Real.sin (x / 2) ^ 2) '' Ioo 0 Real.pi) :=
    himg ▸ TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
  have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo hderiv hinj _).mp hbeta
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  exact hpull.congr_fun (fun _ hθ ↦ cos_half_sin_half_pullback_eq a b hθ) measurableSet_Ioo

/-- Half-angle Beta-Gamma trigonometric integral on $[0, \pi]$: for all $a > -1$ and $b > -1$,
$\int_0^\pi \cos^a(\theta/2)\sin^b(\theta/2)\,\mathrm{d}\theta
= \frac{\Gamma((a+1)/2)\Gamma((b+1)/2)}{\Gamma((a+b+2)/2)}$. -/
theorem integral_cos_half_rpow_mul_sin_half_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos (θ / 2) ^ a * Real.sin (θ / 2) ^ b =
      Real.Gamma ((a + 1) / 2) * Real.Gamma ((b + 1) / 2) / Real.Gamma ((a + b + 2) / 2) := by
  obtain ⟨hderiv, hinj, himg⟩ := sin_half_sq_chart
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun u : ℝ ↦ u ^ ((b + 1) / 2 - 1) * (1 - u) ^ ((a + 1) / 2 - 1))
  rw [himg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith),
    ProbabilityTheory.beta] at hcov
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
    ← setIntegral_congr_fun measurableSet_Ioo (fun _ hθ ↦ cos_half_sin_half_pullback_eq a b hθ),
    ← hcov, mul_comm (Real.Gamma ((b + 1) / 2))]
  congr 2; ring

private lemma integral_sin_pow_eq_gamma {d : ℕ} (hd : 1 ≤ d) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) =
      Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) =
      (2 : ℝ) ^ ((d : ℝ) - 1) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (θ / 2) ^ ((d : ℝ) - 1) * Real.sin (θ / 2) ^ ((d : ℝ) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ / 2) (by linarith [hθ.1])
      (by linarith [hθ.2, Real.pi_pos])
    have hc := Real.cos_nonneg_of_mem_Icc (x := θ / 2)
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
    rw [hsin, ← Real.rpow_natCast _ (d - 1), Nat.cast_sub hd, Nat.cast_one,
      Real.mul_rpow (x := 2 * Real.sin (θ / 2)) (y := Real.cos (θ / 2)) (by positivity) hc,
      Real.mul_rpow (x := 2) (y := Real.sin (θ / 2)) two_pos.le hs]; ring
  rw [hcongr, integral_cos_half_rpow_mul_sin_half_rpow (by linarith) (by linarith)]
  have hbeta := ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self ((d : ℝ) / 2)
  rw [show ((d : ℝ) - 1 + 1) / 2 = (d : ℝ) / 2 by ring,
    show ((d : ℝ) - 1 + ((d : ℝ) - 1) + 2) / 2 = (d : ℝ) / 2 + (d : ℝ) / 2 by ring,
    ← ProbabilityTheory.beta, show (d : ℝ) - 1 = 2 * ((d : ℝ) / 2) - 1 by ring, ← hbeta,
    ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  congr 2; ring

/-- Antisymmetry identity $\int_0^\pi \sin^k\theta\cos\theta\,\mathrm{d}\theta = 0$. -/
theorem integral_sin_pow_mul_cos_eq_zero (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k * Real.cos θ = 0 := by
  have hsym := intervalIntegral.integral_comp_sub_left
    (fun θ ↦ Real.sin θ ^ k * Real.cos θ) Real.pi (a := 0) (b := Real.pi)
  simp only [sub_self, sub_zero, Real.sin_pi_sub, Real.cos_pi_sub, mul_neg,
    intervalIntegral.integral_neg] at hsym
  linarith

/-! ### Positivity and continuity of full-support zonal functions -/

/-- For $m > 1$ and $\eta \le -1$, `fsKernel0 d m η` is strictly positive. -/
theorem fsKernel0_pos {d : ℕ} {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    0 < fsKernel0 d m η := by
  have hα : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
  rw [fsKernel0_def]
  refine intervalIntegral.integral_pos Real.pi_pos (Continuous.continuousOn (by fun_prop))
    (fun θ hθ ↦ ?_) ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  · have hc : 0 ≤ Real.cos θ - η := by linarith [Real.neg_one_le_cos θ]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
    positivity
  · rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_sub, one_pow, mul_one]
    exact Real.rpow_pos_of_pos (by linarith) _

/-- For $m > 1$ and $\eta \le -1$, `fsKernel1 d m η` is strictly positive. -/
theorem fsKernel1_pos {d : ℕ} {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    0 < fsKernel1 d m η := by
  have hα : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
  let g : ℝ → ℝ := fun θ ↦ (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hrefl : ∫ θ in (Real.pi / 2)..Real.pi, g θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), g (Real.pi - θ) := by
    have h := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
    rwa [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, eq_comm] at h
  rw [fsKernel1_def]
  change 0 < ∫ θ in (0 : ℝ)..Real.pi, g θ
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 (Real.pi / 2)) (hg.intervalIntegrable (Real.pi / 2) Real.pi),
    hrefl, ← intervalIntegral.integral_add (hg.intervalIntegrable 0 (Real.pi / 2))
      (Continuous.intervalIntegrable (by dsimp [g]; fun_prop) 0 (Real.pi / 2))]
  have hrew : (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ + g (Real.pi - θ)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((Real.cos θ - η) ^ (1 / (m - 1)) - (-Real.cos θ - η) ^ (1 / (m - 1))) *
          Real.sin θ ^ (d - 1) * Real.cos θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      dsimp [g]; rw [Real.cos_pi_sub, Real.sin_pi_sub]; ring
  rw [hrew]
  refine intervalIntegral.integral_pos (by positivity) (Continuous.continuousOn (by fun_prop))
    (fun θ hθ ↦ ?_) ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  · have hc0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
    have hle := Real.rpow_le_rpow (x := -Real.cos θ - η) (y := Real.cos θ - η)
      (by linarith [Real.cos_le_one θ]) (by linarith) hα.le
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) (pow_nonneg hs0 _)) hc0
  · rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq2_pos : 0 < Real.sqrt 2 / 2 := by positivity
    have h4 := Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < 2 ^ 2 by norm_num)
    rw [Real.sqrt_sq (by norm_num)] at h4
    have hlt := Real.rpow_lt_rpow (x := -(Real.sqrt 2 / 2) - η) (y := Real.sqrt 2 / 2 - η)
      (by linarith) (by linarith) hα
    exact mul_pos (mul_pos (sub_pos.mpr hlt) (pow_pos hsq2_pos _)) hsq2_pos

/-- For $d \ge 1$, $m > 1$, and $\eta \le -1$, `transitionH d m η` is strictly positive. -/
theorem transitionH_pos {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    0 < transitionH d m η := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  have hw := mul_pos hd0 (Metric.unitBallVolume_pos d)
  have hk0 := fsKernel0_pos (d := d) hm hη
  have hk1 := fsKernel1_pos (d := d) hm hη
  rw [transitionH_def]; positivity

/-- For $d \ge 1$ and $m > 1$, `kappa2 d m` is strictly positive. -/
theorem kappa2_pos {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) : 0 < kappa2 d m := by
  rw [kappa2_def]; exact inv_pos.mpr (transitionH_pos hd hm le_rfl)

/-- For $d \ge 1$, $m > 1$, and $\eta \le -1$, `fsG2 d m η` is strictly positive. -/
theorem fsG2_pos {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    0 < fsG2 d m η := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  have hw := mul_pos hd0 (Metric.unitBallVolume_pos d)
  have hk0 := fsKernel0_pos (d := d) hm hη
  rw [fsG2_def]; positivity

/-- For $d \ge 1$, $m > 1$, and $\eta \le -1$, `fsAuxH d m η` is strictly positive. -/
theorem fsAuxH_pos {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    0 < fsAuxH d m η := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  have hw := mul_pos hd0 (Metric.unitBallVolume_pos d)
  have hk0 := fsKernel0_pos (d := d) hm hη
  have hk1 := fsKernel1_pos (d := d) hm hη
  rw [fsAuxH_def]; positivity

/-- For $m > 1$, `fsKernel0 d m` is continuous on $\mathbb{R}$. -/
theorem continuous_fsKernel0 {d : ℕ} {m : ℝ} (hm : 1 < m) : Continuous (fsKernel0 d m) := by
  have hα : 0 ≤ 1 / (m - 1) := (one_div_pos.mpr (sub_pos.mpr hm)).le
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun η θ ↦
    (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) (by fun_prop) 0 Real.pi).congr
    fun η ↦ (fsKernel0_def d m η).symm

/-- For $m > 1$, `fsKernel1 d m` is continuous on $\mathbb{R}$. -/
theorem continuous_fsKernel1 {d : ℕ} {m : ℝ} (hm : 1 < m) : Continuous (fsKernel1 d m) := by
  have hα : 0 ≤ 1 / (m - 1) := (one_div_pos.mpr (sub_pos.mpr hm)).le
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun η θ ↦
    (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) (by fun_prop) 0
    Real.pi).congr fun η ↦ (fsKernel1_def d m η).symm

/-- For $m > 1$, `fsCenterRatio d m` is continuous on $(-\infty, -1]$. -/
theorem continuousOn_fsCenterRatio {d : ℕ} {m : ℝ} (hm : 1 < m) :
    ContinuousOn (fsCenterRatio d m) (Iic (-1)) :=
  (((continuous_fsKernel1 (d := d) hm).continuousOn.div
    (continuous_fsKernel0 (d := d) hm).continuousOn
    fun _ hη ↦ (fsKernel0_pos hm hη).ne')).congr fun η _ ↦ fsCenterRatio_def d m η

/-- For $m > 1$, `transitionH d m` is continuous on $(-\infty, -1]$. -/
theorem continuousOn_transitionH {d : ℕ} {m : ℝ} (hm : 1 < m) :
    ContinuousOn (transitionH d m) (Iic (-1)) :=
  ((continuousOn_const.mul (continuous_fsKernel1 (d := d) hm).continuousOn).mul
    ((continuous_fsKernel0 hm).continuousOn.rpow_const fun _ hη ↦
      Or.inl (fsKernel0_pos hm hη).ne')).congr fun η _ ↦ transitionH_def d m η

/-! ### Newton's binomial series expansion and $\eta \to -\infty$ asymptotics -/

private lemma hasSum_binomial_real (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ Ring.choose a k * x ^ k) ((1 + x) ^ a) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
      Real.norm_eq_abs]; exact hx
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hmem
  rw [zero_add] at hs
  exact hs.congr_fun fun _ ↦ by
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]

private lemma summable_abs_choose_mul_pow (a : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ |Ring.choose a k| * r ^ k := by
  let y := (r + 1) / 2
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hy1 : y < 1 := by dsimp [y]; linarith
  have htend := (hasSum_binomial_real a (by rw [abs_of_pos hy0]; exact hy1)).summable
    |>.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend 1 zero_lt_one
  rw [← summable_nat_add_iff N]
  have hgeom : Summable fun k : ℕ ↦ (r / y) ^ (k + N) :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hy0.le)
      ((div_lt_one hy0).mpr (by dsimp [y]; linarith))).comp_injective (add_left_injective N)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
  have hk := hN (k + N) (Nat.le_add_left N k)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (pow_pos hy0 _)] at hk
  calc |Ring.choose a (k + N)| * r ^ (k + N)
      = (|Ring.choose a (k + N)| * y ^ (k + N)) * (r / y) ^ (k + N) := by
        rw [div_pow r y, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hy0.ne')]
    _ ≤ 1 * (r / y) ^ (k + N) :=
        mul_le_mul_of_nonneg_right hk.le (pow_nonneg (div_nonneg hr0 hy0.le) _)
    _ = (r / y) ^ (k + N) := one_mul _

private lemma hasSum_binomial_zonal_integral (a : ℝ) {w : ℝ → ℝ} (hw : Continuous w)
    (hw_le : ∀ θ ∈ Icc 0 Real.pi, |w θ| ≤ 1) {ξ : ℝ} (hξ : 1 < ξ) :
    HasSum (fun k : ℕ ↦
        Ring.choose a k * (1 / ξ) ^ k * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ k * w θ)
      (∫ θ in (0 : ℝ)..Real.pi, (1 + Real.cos θ / ξ) ^ a * w θ) := by
  have hξ0 : 0 < ξ := by linarith
  have hsum_bound := summable_abs_choose_mul_pow a (r := 1 / ξ) (by positivity)
    ((one_div_lt hξ0 zero_lt_one).mpr (by simpa))
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun k θ ↦ Ring.choose a k * (Real.cos θ / ξ) ^ k * w θ)
    (f := fun θ ↦ (1 + Real.cos θ / ξ) ^ a * w θ)
    (bound := fun k _ ↦ |Ring.choose a k| * (1 / ξ) ^ k) (a := 0) (b := Real.pi)
    (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun k ↦ Filter.Eventually.of_forall fun θ hθ ↦ by
      rw [uIoc_of_le Real.pi_pos.le] at hθ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_div, abs_of_pos hξ0]
      have hp := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (Real.abs_cos_le_one θ) hξ0.le) k
      calc |Ring.choose a k| * (|Real.cos θ| / ξ) ^ k * |w θ|
          ≤ (|Ring.choose a k| * (1 / ξ) ^ k) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) (hw_le θ ⟨hθ.1.le, hθ.2⟩)
              (abs_nonneg _) (by positivity)
        _ = _ := mul_one _)
    (Filter.Eventually.of_forall fun _ _ ↦ hsum_bound) (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun θ _ ↦ by
      have hlt : |Real.cos θ / ξ| < 1 := by
        rw [abs_div, abs_of_pos hξ0]
        exact (div_lt_one hξ0).mpr ((Real.abs_cos_le_one θ).trans_lt hξ)
      exact (hasSum_binomial_real a hlt).mul_right (w θ))
  refine hdom.congr_fun fun k ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [div_eq_mul_inv, mul_pow]; ring

/-- Generalized Newton binomial series expansion of the rescaled zeroth zonal moment on
$\xi > 1$. -/
theorem integral_one_add_cos_div_rpow_mul_sin_pow_eq_tsum {d : ℕ} {a ξ : ℝ} (hξ : 1 < ξ) :
    ∫ θ in (0 : ℝ)..Real.pi, (1 + Real.cos θ / ξ) ^ a * Real.sin θ ^ (d - 1) =
      ∑' k : ℕ, Ring.choose a k * (1 / ξ) ^ k *
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ k * Real.sin θ ^ (d - 1) := by
  refine (hasSum_binomial_zonal_integral a (by fun_prop) (fun θ _ ↦ ?_) hξ).tsum_eq.symm
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg (Real.sin θ)) (Real.abs_sin_le_one θ)

/-- Generalized Newton binomial series expansion of the rescaled first zonal moment on
$\xi > 1$. -/
theorem mul_integral_one_add_cos_div_rpow_mul_sin_pow_mul_cos_eq_tsum {d : ℕ} {a ξ : ℝ}
    (hξ : 1 < ξ) :
    ξ * ∫ θ in (0 : ℝ)..Real.pi, (1 + Real.cos θ / ξ) ^ a * Real.sin θ ^ (d - 1) * Real.cos θ =
      ∑' k : ℕ, Ring.choose a (k + 1) * (1 / ξ) ^ k *
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (k + 2) * Real.sin θ ^ (d - 1) := by
  have hξ0 : 0 < ξ := by linarith
  have hhs := hasSum_binomial_zonal_integral a (w := fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ)
    (by fun_prop) (fun θ _ ↦ by
      rw [abs_mul, abs_pow]
      have hs := pow_le_one₀ (abs_nonneg (Real.sin θ)) (Real.abs_sin_le_one θ) (n := d - 1)
      nlinarith [pow_nonneg (abs_nonneg (Real.sin θ)) (d - 1), Real.abs_cos_le_one θ,
        abs_nonneg (Real.cos θ)]) hξ
  have hcongr_lhs : (∫ θ in (0 : ℝ)..Real.pi,
        (1 + Real.cos θ / ξ) ^ a * Real.sin θ ^ (d - 1) * Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi, (1 + Real.cos θ / ξ) ^ a * (Real.sin θ ^ (d - 1) * Real.cos θ) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hcongr_lhs, ← hhs.tsum_eq, hhs.summable.tsum_eq_zero_add]
  have hz : ∫ θ in (0 : ℝ)..Real.pi,
      Real.cos θ ^ 0 * (Real.sin θ ^ (d - 1) * Real.cos θ) = 0 := by
    simpa only [pow_zero, one_mul] using integral_sin_pow_mul_cos_eq_zero (d - 1)
  rw [hz, mul_zero, zero_add, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hint : (∫ θ in (0 : ℝ)..Real.pi,
        Real.cos θ ^ (k + 1) * (Real.sin θ ^ (d - 1) * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (k + 2) * Real.sin θ ^ (d - 1) :=
    intervalIntegral.integral_congr fun _ _ ↦ by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
  rw [hint, pow_succ]; field_simp [hξ0.ne']

private lemma abs_integral_cos_pow_mul_sin_pow_le (k m : ℕ) :
    |∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ k * Real.sin θ ^ m| ≤ Real.pi := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ ↦ Real.cos θ ^ k * Real.sin θ ^ m) (a := 0) (b := Real.pi) (C := 1)
    fun θ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
      have hck : |Real.cos θ| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
      have hsm : |Real.sin θ| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
      calc |Real.cos θ| ^ k * |Real.sin θ| ^ m
          ≤ 1 * 1 := mul_le_mul hck hsm (pow_nonneg (abs_nonneg _) _) zero_le_one
        _ = 1 := one_mul 1
  simpa [Real.pi_pos.le] using h1

private lemma tendsto_rescaled_fsKernel0_atBot {d : ℕ} (a : ℝ) :
    Tendsto (fun η ↦ ∫ θ in (0 : ℝ)..Real.pi,
      (1 + Real.cos θ / (-η)) ^ a * Real.sin θ ^ (d - 1))
      atBot (𝓝 (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1))) := by
  let f : ℝ → ℕ → ℝ := fun η k ↦ Ring.choose a k * (1 / (-η)) ^ k *
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ k * Real.sin θ ^ (d - 1)
  let g : ℕ → ℝ := fun k ↦ if k = 0 then ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) else 0
  have hsum_b : Summable fun k : ℕ ↦ (|Ring.choose a k| * (1 / 2 : ℝ) ^ k) * Real.pi :=
    (summable_abs_choose_mul_pow a (r := 1 / 2) (by norm_num) (by norm_num)).mul_right Real.pi
  have hinv_zero : Tendsto (fun η : ℝ ↦ 1 / (-η)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
  have htend_term : ∀ k : ℕ, Tendsto (fun η ↦ f η k) atBot (𝓝 (g k)) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [f, g, ↓reduceIte, pow_zero, Ring.choose_zero_right, one_mul]
      exact tendsto_const_nhds
    · simp only [f, g, hk, ↓reduceIte]
      have hp : Tendsto (fun η : ℝ ↦ (1 / (-η)) ^ k) atBot (𝓝 0) := by
        simpa [zero_pow hk] using hinv_zero.pow k
      simpa using (hp.const_mul (Ring.choose a k)).mul_const _
  have hbound : ∀ᶠ η in atBot,
      ∀ k : ℕ, ‖f η k‖ ≤ (|Ring.choose a k| * (1 / 2) ^ k) * Real.pi := by
    filter_upwards [tendsto_neg_atBot_atTop (Ici_mem_atTop (2 : ℝ))] with η hη k
    have hη2 : (2 : ℝ) ≤ -η := hη
    have hinv_le : |1 / (-η)| ≤ 1 / 2 := by
      rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le (by norm_num) hη2
    dsimp [f]; rw [abs_mul, abs_mul, abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hinv_le k)
      (abs_nonneg _)) (abs_integral_cos_pow_mul_sin_pow_le k (d - 1))
      (abs_nonneg _) (by positivity)
  have htsum := tendsto_tsum_of_dominated_convergence hsum_b htend_term hbound
  rw [tsum_ite_eq] at htsum
  refine htsum.congr' ?_
  filter_upwards [tendsto_neg_atBot_atTop (Ioi_mem_atTop (1 : ℝ))] with η hη
  exact (integral_one_add_cos_div_rpow_mul_sin_pow_eq_tsum hη).symm

private lemma tendsto_rescaled_fsKernel1_atBot {d : ℕ} (hd : 1 ≤ d) (a : ℝ) :
    Tendsto (fun η ↦ (-η) * ∫ θ in (0 : ℝ)..Real.pi,
      (1 + Real.cos θ / (-η)) ^ a * Real.sin θ ^ (d - 1) * Real.cos θ)
      atBot (𝓝 (a * (1 / ((d : ℝ) + 1)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1))) := by
  let f : ℝ → ℕ → ℝ := fun η k ↦ Ring.choose a (k + 1) * (1 / (-η)) ^ k *
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (k + 2) * Real.sin θ ^ (d - 1)
  let g : ℕ → ℝ := fun k ↦
    if k = 0 then a * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ (d - 1) else 0
  have hsum_b : Summable fun k : ℕ ↦ (|Ring.choose a (k + 1)| * (1 / 2 : ℝ) ^ k) * Real.pi :=
    (((summable_nat_add_iff 1).mpr (summable_abs_choose_mul_pow a (r := 1 / 2)
      (by norm_num) (by norm_num))).mul_right (2 * Real.pi)).congr fun k ↦ by
        rw [pow_succ]; ring
  have hinv_zero : Tendsto (fun η : ℝ ↦ 1 / (-η)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
  have htend_term : ∀ k : ℕ, Tendsto (fun η ↦ f η k) atBot (𝓝 (g k)) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [f, g, ↓reduceIte, zero_add, pow_zero, Ring.choose_one_right, mul_one]
      exact tendsto_const_nhds
    · simp only [f, g, hk, ↓reduceIte]
      have hp : Tendsto (fun η : ℝ ↦ (1 / (-η)) ^ k) atBot (𝓝 0) := by
        simpa [zero_pow hk] using hinv_zero.pow k
      simpa using (hp.const_mul (Ring.choose a (k + 1))).mul_const _
  have hbound : ∀ᶠ η in atBot, ∀ k : ℕ,
      ‖f η k‖ ≤ (|Ring.choose a (k + 1)| * (1 / 2) ^ k) * Real.pi := by
    filter_upwards [tendsto_neg_atBot_atTop (Ici_mem_atTop (2 : ℝ))] with η hη k
    have hη2 : (2 : ℝ) ≤ -η := hη
    have hinv_le : |1 / (-η)| ≤ 1 / 2 := by
      rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le (by norm_num) hη2
    dsimp [f]; rw [abs_mul, abs_mul, abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hinv_le k)
      (abs_nonneg _)) (abs_integral_cos_pow_mul_sin_pow_le (k + 2) (d - 1))
      (abs_nonneg _) (by positivity)
  have htsum := tendsto_tsum_of_dominated_convergence hsum_b htend_term hbound
  rw [tsum_ite_eq, integral_cos_sq_mul_sin_pow hd, ← mul_assoc] at htsum
  refine htsum.congr' ?_
  filter_upwards [tendsto_neg_atBot_atTop (Ioi_mem_atTop (1 : ℝ))] with η hη
  exact (mul_integral_one_add_cos_div_rpow_mul_sin_pow_mul_cos_eq_tsum hη).symm

private lemma fsKernel0_eq_neg_rpow_mul_rescaled {d : ℕ} {m η : ℝ} (hη : 1 < -η) :
    fsKernel0 d m η = (-η) ^ (1 / (m - 1)) * ∫ θ in (0 : ℝ)..Real.pi,
      (1 + Real.cos θ / (-η)) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) := by
  have hξ0 : 0 < -η := by linarith
  have hne : η ≠ 0 := by linarith
  rw [fsKernel0_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have h1 : 0 < 1 + Real.cos θ / (-η) := by
    have := (lt_div_iff₀ hξ0).mpr (by linarith [Real.neg_one_le_cos θ] : -1 * (-η) < Real.cos θ)
    linarith
  rw [show Real.cos θ - η = (-η) * (1 + Real.cos θ / (-η)) by field_simp [hne]; ring,
    Real.mul_rpow hξ0.le h1.le, mul_assoc]

private lemma fsKernel1_eq_neg_rpow_mul_rescaled {d : ℕ} {m η : ℝ} (hη : 1 < -η) :
    fsKernel1 d m η = (-η) ^ (1 / (m - 1)) *
      ∫ θ in (0 : ℝ)..Real.pi,
        (1 + Real.cos θ / (-η)) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ := by
  have hξ0 : 0 < -η := by linarith
  have hne : η ≠ 0 := by linarith
  rw [fsKernel1_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have h1 : 0 < 1 + Real.cos θ / (-η) := by
    have := (lt_div_iff₀ hξ0).mpr (by linarith [Real.neg_one_le_cos θ] : -1 * (-η) < Real.cos θ)
    linarith
  rw [show Real.cos θ - η = (-η) * (1 + Real.cos θ / (-η)) by field_simp [hne]; ring,
    Real.mul_rpow hξ0.le h1.le]; ring

/-- Asymptotic limit $\lim_{\eta \to -\infty} H(\eta) = \kappa_1^{-1}$ for $d \ge 1, m > 1$. -/
theorem tendsto_transitionH_atBot {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (transitionH d m) atBot (𝓝 (kappa1 d m)⁻¹) := by
  let a := 1 / (m - 1)
  let S := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1)
  have hS_pos : 0 < S := by dsimp [S]; rw [integral_sin_pow_eq_gamma hd]; positivity
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  have ht0 := tendsto_rescaled_fsKernel0_atBot (d := d) a
  have ht1 := tendsto_rescaled_fsKernel1_atBot hd a
  let C := ((m - 1) / m) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1)
  have ht_prod := (ht1.const_mul C).mul (ht0.rpow_const (p := m - 2) (Or.inl hS_pos.ne'))
  have hlim_eq : C * (a * (1 / ((d : ℝ) + 1)) * S) * S ^ (m - 2) = (kappa1 d m)⁻¹ := by
    have hS_pow : S * S ^ (m - 2) = S ^ (m - 1) := by
      calc S * S ^ (m - 2) = S ^ (1 : ℝ) * S ^ (m - 2) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hS_pos]; congr 1; ring
    have hw_pos := mul_nonneg (Nat.cast_nonneg d) (Metric.unitBallVolume_pos d).le
    have hvol : ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) * S ^ (m - 1) =
        (TauCeti.roundSphereVolume d) ^ (m - 1) := by
      rw [← Real.mul_rpow hw_pos hS_pos.le, ← roundSphereVolume_eq_mul_integral_sin_pow hd]
    dsimp [C, a]; rw [kappa1_def]
    calc _ = ((m - 1) / m * (1 / (m - 1)) * (1 / ((d : ℝ) + 1))) *
            (((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) * (S * S ^ (m - 2))) := by ring
      _ = ((m - 1) / m * (1 / (m - 1)) * (1 / ((d : ℝ) + 1))) *
            (TauCeti.roundSphereVolume d) ^ (m - 1) := by rw [hS_pow, hvol]
      _ = _ := by
          field_simp [hm0.ne', (by linarith : m ≠ 0), (by positivity : (d : ℝ) + 1 ≠ 0),
            (Real.rpow_pos_of_pos (TauCeti.roundSphereVolume_pos d) _).ne']
  rw [← hlim_eq]
  refine ht_prod.congr' ?_
  filter_upwards [tendsto_neg_atBot_atTop (Ioi_mem_atTop (1 : ℝ))] with η hη
  have hξ : 1 < -η := hη
  have hξ0 : 0 < -η := by linarith
  have hk0_scale := fsKernel0_eq_neg_rpow_mul_rescaled (d := d) (m := m) hξ
  have hk1_scale := fsKernel1_eq_neg_rpow_mul_rescaled (d := d) (m := m) hξ
  have hpow_eta : (-η) ^ a * ((-η) ^ a) ^ (m - 2) = -η := by
    rw [← Real.rpow_mul hξ0.le, ← Real.rpow_add hξ0,
      show a + a * (m - 2) = 1 by dsimp [a]; field_simp [hm0.ne']; ring, Real.rpow_one]
  have hpos_int0 : 0 < ∫ θ in (0 : ℝ)..Real.pi,
      (1 + Real.cos θ / (-η)) ^ a * Real.sin θ ^ (d - 1) := by
    have hk0 := fsKernel0_pos (d := d) hm (by linarith : η ≤ -1)
    rw [hk0_scale] at hk0
    exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hξ0 _)).mp hk0
  rw [transitionH_def, hk0_scale, hk1_scale]
  dsimp [C, a] at hpow_eta ⊢
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hξ0 _).le hpos_int0.le]
  set J₀ := ∫ θ in (0 : ℝ)..Real.pi,
    (1 + Real.cos θ / (-η)) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)
  set J₁ := ∫ θ in (0 : ℝ)..Real.pi,
    (1 + Real.cos θ / (-η)) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ
  linear_combination ((m - 1) / m * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1)) *
    J₁ * J₀ ^ (m - 2) * (-hpow_eta)

/-- Reciprocal limit $\lim_{\eta \to -\infty} H(\eta)^{-1} = \kappa_1$ for $d \ge 1, m > 1$. -/
theorem inv_lim_transitionH_eq_kappa1 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (fun η ↦ (transitionH d m η)⁻¹) atBot (𝓝 (kappa1 d m)) := by
  have hk1_pos : 0 < kappa1 d m := by
    rw [kappa1_def]; have : 0 < m := by linarith
    have := TauCeti.roundSphereVolume_pos d; positivity
  simpa only [inv_inv] using (tendsto_transitionH_atBot hd hm).inv₀ (inv_ne_zero hk1_pos.ne')

/-- Asymptotic limit $\lim_{\eta \to -\infty} s(\eta) = 0$ for all $m \ne 1$. -/
theorem tendsto_fsCenterRatio_atBot {d : ℕ} {m : ℝ} :
    Tendsto (fsCenterRatio d m) atBot (𝓝 0) := by
  let a := 1 / (m - 1)
  have ht0 := tendsto_rescaled_fsKernel0_atBot (d := d) a
  have hS_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) :=
    intervalIntegral.integral_pos Real.pi_pos (Continuous.continuousOn (by fun_prop))
      (fun θ hθ ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2) _)
      ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩
  have ht1 := tendsto_rescaled_fsKernel1_atBot (le_max_right d 1) a
  rw [show max d 1 - 1 = d - 1 by omega] at ht1
  have hinv_zero : Tendsto (fun η : ℝ ↦ 1 / (-η)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
  have hlim := (hinv_zero.mul ht1).div ht0 hS_pos.ne'
  simp only [zero_mul, zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [tendsto_neg_atBot_atTop (Ioi_mem_atTop (1 : ℝ))] with η hη
  have hξ : 1 < -η := hη
  have hξ0 : 0 < -η := by linarith
  have hne : η ≠ 0 := by linarith
  rw [fsCenterRatio_def, fsKernel0_eq_neg_rpow_mul_rescaled hξ,
    fsKernel1_eq_neg_rpow_mul_rescaled hξ]
  dsimp [a]
  set J₀ := ∫ θ in (0 : ℝ)..Real.pi,
    (1 + Real.cos θ / (-η)) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)
  set J₁ := ∫ θ in (0 : ℝ)..Real.pi,
    (1 + Real.cos θ / (-η)) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ
  field_simp [hξ0.ne', hne, (Real.rpow_pos_of_pos hξ0 (1 / (m - 1))).ne']

/-- Asymptotic limit $\lim_{\eta \to -\infty} g_1(\eta)g_2(\eta)
= -\frac{1}{(m - 1)|\mathbb{S}^d|^{m - 1}}$ for $d \ge 1$ and $m > 1$. -/
theorem tendsto_fsG1_mul_fsG2_atBot {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (fun η ↦ fsG1 d m η * fsG2 d m η) atBot
      (𝓝 (-1 / ((m - 1) * TauCeti.roundSphereVolume d ^ (m - 1)))) := by
  let a := 1 / (m - 1)
  let S := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1)
  have hS_pos : 0 < S := by dsimp [S]; rw [integral_sin_pow_eq_gamma hd]; positivity
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hw := mul_pos hd0 (Metric.unitBallVolume_pos d)
  have ht0 := tendsto_rescaled_fsKernel0_atBot (d := d) a
  have hinv_zero : Tendsto (fun η : ℝ ↦ 1 / (-η)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop
  have hnum := ((((tendsto_fsCenterRatio_atBot (d := d) (m := m)).const_mul (m - 2)).mul
    hinv_zero).sub_const 2 |>.mul ht0 :
      Tendsto (fun η ↦ ((m - 2) * fsCenterRatio d m η * (1 / (-η)) - 2) *
        ∫ θ in (0 : ℝ)..Real.pi, (1 + Real.cos θ / (-η)) ^ a * Real.sin θ ^ (d - 1))
        atBot (𝓝 (((m - 2) * 0 * 0 - 2) * S)))
  have hden := ((ht0.rpow_const (p := m) (Or.inl hS_pos.ne')).const_mul _ : Tendsto (fun η ↦
      2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) *
        (∫ θ in (0 : ℝ)..Real.pi, (1 + Real.cos θ / (-η)) ^ a * Real.sin θ ^ (d - 1)) ^ m)
      atBot (𝓝 (2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) * S ^ m)))
  have hlim := hnum.div hden (by positivity :
    2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) * S ^ m ≠ 0)
  have hval : ((m - 2) * 0 * 0 - 2) * S /
      (2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) * S ^ m) =
      -1 / ((m - 1) * TauCeti.roundSphereVolume d ^ (m - 1)) := by
    have hS_pow : S ^ m = S * S ^ (m - 1) := by
      calc S ^ m = S ^ (1 + (m - 1)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hS_pos, Real.rpow_one]
    have hvol : ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) * S ^ (m - 1) =
        TauCeti.roundSphereVolume d ^ (m - 1) := by
      rw [← Real.mul_rpow hw.le hS_pos.le, ← roundSphereVolume_eq_mul_integral_sin_pow hd]
    rw [hS_pow, show 2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) *
        (S * S ^ (m - 1)) = 2 * S * (m - 1) *
        (((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) * S ^ (m - 1)) by ring, hvol]
    field_simp [hS_pos.ne', hm0.ne',
      (Real.rpow_pos_of_pos (TauCeti.roundSphereVolume_pos d) _).ne']
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [tendsto_neg_atBot_atTop (Ioi_mem_atTop (1 : ℝ))] with η hη
  have hξ : 1 < -η := hη
  have hξ0 : 0 < -η := by linarith
  have hk0_pos := fsKernel0_pos (d := d) hm (by linarith : η ≤ -1)
  have hk0_eq := fsKernel0_eq_neg_rpow_mul_rescaled (d := d) (m := m) hξ
  have hk1_eq := fsKernel1_eq_neg_rpow_mul_rescaled (d := d) (m := m) hξ
  have hI0_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi,
      (1 + Real.cos θ / (-η)) ^ a * Real.sin θ ^ (d - 1) := by
    rw [hk0_eq] at hk0_pos
    exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hξ0 _)).mp hk0_pos
  have hpow_eta : (-η) * (-η) ^ a = ((-η) ^ a) ^ m := by
    calc (-η) * (-η) ^ a = (-η) ^ (1 : ℝ) * (-η) ^ a := by rw [Real.rpow_one]
      _ = (-η) ^ (1 + a) := (Real.rpow_add hξ0 1 a).symm
      _ = (-η) ^ (a * m) := by congr 1; dsimp [a]; field_simp [hm0.ne']; ring
      _ = ((-η) ^ a) ^ m := Real.rpow_mul hξ0.le a m
  have hg1_lin : fsG1 d m η = (m - 2) * fsKernel1 d m η + 2 * η * fsKernel0 d m η := by
    have hint : ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (m / (m - 1)) * Real.sin θ ^ (d - 1) =
        fsKernel1 d m η - η * fsKernel0 d m η := by
      rw [fsKernel1_def, fsKernel0_def, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
          ((Continuous.intervalIntegrable (by fun_prop) 0 Real.pi).const_mul η)]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hc : 0 ≤ Real.cos θ - η := by linarith [Real.neg_one_le_cos θ]
      rw [show m / (m - 1) = 1 / (m - 1) + 1 by field_simp [hm0.ne']; ring,
        Real.rpow_add_one' hc (by positivity)]; ring
    rw [fsG1_def, hint]; ring
  have hs_eq : fsKernel1 d m η = fsCenterRatio d m η * fsKernel0 d m η := by
    rw [fsCenterRatio_def, div_mul_cancel₀ _ hk0_pos.ne']
  rw [Pi.div_apply, fsG2_def, hg1_lin, hs_eq, hk0_eq,
    Real.mul_rpow (Real.rpow_pos_of_pos hξ0 _).le hI0_pos.le]
  set I₀ := ∫ θ in (0 : ℝ)..Real.pi,
    (1 + Real.cos θ / (-η)) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)
  have hpow_eta' : (-η) * (-η) ^ (1 / (m - 1)) = ((-η) ^ (1 / (m - 1))) ^ m := hpow_eta
  symm
  calc ((m - 2) * (fsCenterRatio d m η * ((-η) ^ (1 / (m - 1)) * I₀)) +
          2 * η * ((-η) ^ (1 / (m - 1)) * I₀)) *
        (1 / (2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) *
          (((-η) ^ (1 / (m - 1))) ^ m * I₀ ^ m)))
      = ((((-η) ^ (1 / (m - 1))) ^ m) * (((m - 2) * fsCenterRatio d m η * (1 / (-η)) - 2) * I₀)) /
          (2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) *
            (((-η) ^ (1 / (m - 1))) ^ m * I₀ ^ m)) := by
          rw [← hpow_eta']; field_simp [hξ0.ne', (by linarith : η ≠ 0)]; ring
    _ = _ := by
          field_simp [(Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hξ0 (1 / (m - 1))) m).ne',
            hm0.ne', (Real.rpow_pos_of_pos hw _).ne', (Real.rpow_pos_of_pos hI0_pos m).ne']

/-! ### Explicit Gamma formula for `kappa2`, strict log-convexity, and $m \to 1^+$ divergence -/

private lemma cos_add_one_rpow_mul_sin_pow {d : ℕ} (hd : 1 ≤ d) {m θ : ℝ} (hm : 1 < m)
    (hθ : θ ∈ Ioc 0 Real.pi) :
    (Real.cos θ - (-1)) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) =
      (2 : ℝ) ^ (1 / (m - 1) + (d : ℝ) - 1) *
        (Real.cos (θ / 2) ^ (2 / (m - 1) + (d : ℝ) - 1) * Real.sin (θ / 2) ^ ((d : ℝ) - 1)) := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2α : 0 < 2 / (m - 1) := div_pos two_pos (sub_pos.mpr hm)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ / 2) (by linarith [hθ.1])
    (by linarith [hθ.2, Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (x := θ / 2)
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hc_add : Real.cos θ - (-1) = 2 * Real.cos (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2; linarith
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h2
  rw [hc_add, hsin, Real.mul_rpow (x := 2) (y := Real.cos (θ / 2) ^ 2) two_pos.le (sq_nonneg _),
    ← Real.rpow_natCast (Real.cos (θ / 2)) 2, ← Real.rpow_mul hc,
    ← Real.rpow_natCast (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) (d - 1),
    Nat.cast_sub hd, Nat.cast_one,
    Real.mul_rpow (x := 2 * Real.sin (θ / 2)) (y := Real.cos (θ / 2)) (by positivity) hc,
    Real.mul_rpow (x := 2) (y := Real.sin (θ / 2)) two_pos.le hs]
  have h2p : (2 : ℝ) ^ (1 / (m - 1)) * (2 : ℝ) ^ ((d : ℝ) - 1) =
      (2 : ℝ) ^ (1 / (m - 1) + (d : ℝ) - 1) := by rw [← Real.rpow_add two_pos]; congr 1; ring
  have hcp : Real.cos (θ / 2) ^ ((2 : ℕ) * (1 / (m - 1))) * Real.cos (θ / 2) ^ ((d : ℝ) - 1) =
      Real.cos (θ / 2) ^ (2 / (m - 1) + (d : ℝ) - 1) := by
    by_cases hc0 : Real.cos (θ / 2) = 0
    · have he1 : (2 : ℕ) * (1 / (m - 1)) ≠ 0 :=
        mul_ne_zero (by norm_num) (one_div_pos.mpr (sub_pos.mpr hm)).ne'
      rw [hc0, Real.zero_rpow he1, zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add (lt_of_le_of_ne hc (Ne.symm hc0))]; congr 1; push_cast; ring
  calc _ = ((2 : ℝ) ^ (1 / (m - 1)) * (2 : ℝ) ^ ((d : ℝ) - 1)) *
        ((Real.cos (θ / 2) ^ ((2 : ℕ) * (1 / (m - 1))) * Real.cos (θ / 2) ^ ((d : ℝ) - 1)) *
          Real.sin (θ / 2) ^ ((d : ℝ) - 1)) := by ring
    _ = _ := by rw [h2p, hcp]

/-- Exact Gamma-function evaluation of `fsKernel0 d m (-1)` for $d \ge 1$ and $m > 1$. -/
theorem fsKernel0_neg_one_eq_gamma {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    fsKernel0 d m (-1) =
      (2 : ℝ) ^ (1 / (m - 1) + (d : ℝ) - 1) *
        (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) /
          Real.Gamma (1 / (m - 1) + (d : ℝ))) := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2α : 0 < 2 / (m - 1) := div_pos two_pos (sub_pos.mpr hm)
  rw [fsKernel0_def]
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ - (-1)) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) =
      (2 : ℝ) ^ (1 / (m - 1) + (d : ℝ) - 1) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (θ / 2) ^ (2 / (m - 1) + (d : ℝ) - 1) * Real.sin (θ / 2) ^ ((d : ℝ) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦
      cos_add_one_rpow_mul_sin_pow hd hm (uIoc_of_le Real.pi_pos.le ▸ hθ))
  rw [hcongr, integral_cos_half_rpow_mul_sin_half_rpow (by linarith) (by linarith)]
  congr 2 <;> [congr 1 <;> (congr 1; ring); (congr 1; ring)]

/-- Exact Gamma-function evaluation of `fsKernel1 d m (-1)` for $d \ge 1$ and $m > 1$. -/
theorem fsKernel1_neg_one_eq_gamma {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    fsKernel1 d m (-1) =
      (2 : ℝ) ^ (1 / (m - 1) + (d : ℝ) - 1) *
        (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) /
          Real.Gamma (1 / (m - 1) + (d : ℝ))) *
        (1 / (1 + (d : ℝ) * (m - 1))) := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  have hα : 0 < 1 / (m - 1) := one_div_pos.mpr hm0
  have h2α : 0 < 2 / (m - 1) := div_pos two_pos hm0
  rw [fsKernel1_def]
  have hI1 := cos_half_rpow_mul_sin_half_rpow_integrable
    (a := 2 / (m - 1) + (d : ℝ) + 1) (b := (d : ℝ) - 1) (by linarith) (by linarith)
  have hI2 := cos_half_rpow_mul_sin_half_rpow_integrable
    (a := 2 / (m - 1) + (d : ℝ) - 1) (b := (d : ℝ) + 1) (by linarith) (by linarith)
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ - (-1)) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ =
      (2 : ℝ) ^ (1 / (m - 1) + (d : ℝ) - 1) *
        ((∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (θ / 2) ^ (2 / (m - 1) + (d : ℝ) + 1) * Real.sin (θ / 2) ^ ((d : ℝ) - 1)) -
          ∫ θ in (0 : ℝ)..Real.pi,
            Real.cos (θ / 2) ^ (2 / (m - 1) + (d : ℝ) - 1) *
              Real.sin (θ / 2) ^ ((d : ℝ) + 1)) := by
    rw [← intervalIntegral.integral_sub hI1 hI2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ / 2) (by linarith [hθ.1])
      (by linarith [hθ.2, Real.pi_pos])
    have hc := Real.cos_nonneg_of_mem_Icc (x := θ / 2)
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hc_diff : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hc_sq : Real.cos (θ / 2) ^ (2 / (m - 1) + (d : ℝ) - 1) * Real.cos (θ / 2) ^ 2 =
        Real.cos (θ / 2) ^ (2 / (m - 1) + (d : ℝ) + 1) := by
      by_cases hc0 : Real.cos (θ / 2) = 0
      · rw [hc0, sq, mul_zero, mul_zero, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_natCast (Real.cos (θ / 2)) 2,
          ← Real.rpow_add (lt_of_le_of_ne hc (Ne.symm hc0))]
        congr 1; push_cast; ring
    have hs_sq : Real.sin (θ / 2) ^ ((d : ℝ) - 1) * Real.sin (θ / 2) ^ 2 =
        Real.sin (θ / 2) ^ ((d : ℝ) + 1) := by
      by_cases hs0 : Real.sin (θ / 2) = 0
      · rw [hs0, sq, mul_zero, mul_zero, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_natCast (Real.sin (θ / 2)) 2,
          ← Real.rpow_add (lt_of_le_of_ne hs (Ne.symm hs0))]
        congr 1; push_cast; ring
    rw [cos_add_one_rpow_mul_sin_pow hd hm hθ, hc_diff]
    linear_combination (2 : ℝ) ^ (1 / (m - 1) + (d : ℝ) - 1) *
      (Real.sin (θ / 2) ^ ((d : ℝ) - 1) * hc_sq -
        Real.cos (θ / 2) ^ (2 / (m - 1) + (d : ℝ) - 1) * hs_sq)
  rw [hcongr, integral_cos_half_rpow_mul_sin_half_rpow (by linarith) (by linarith),
    integral_cos_half_rpow_mul_sin_half_rpow (by linarith) (by linarith),
    show (2 / (m - 1) + (d : ℝ) + 1 + 1) / 2 = (1 / (m - 1) + (d : ℝ) / 2) + 1 by ring,
    show ((d : ℝ) - 1 + 1) / 2 = (d : ℝ) / 2 by ring,
    show (2 / (m - 1) + (d : ℝ) + 1 + ((d : ℝ) - 1) + 2) / 2 =
      (1 / (m - 1) + (d : ℝ)) + 1 by ring,
    show (2 / (m - 1) + (d : ℝ) - 1 + 1) / 2 = 1 / (m - 1) + (d : ℝ) / 2 by ring,
    show ((d : ℝ) + 1 + 1) / 2 = (d : ℝ) / 2 + 1 by ring,
    show (2 / (m - 1) + (d : ℝ) - 1 + ((d : ℝ) + 1) + 2) / 2 =
      (1 / (m - 1) + (d : ℝ)) + 1 by ring,
    Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith),
    Real.Gamma_add_one (by linarith)]
  have hG1 : Real.Gamma (1 / (m - 1) + (d : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hm0.ne', (by linarith : 1 / (m - 1) + (d : ℝ) ≠ 0),
    (by positivity : 1 + (d : ℝ) * (m - 1) ≠ 0), hG1]; ring

/-- Explicit Gamma-function formula for `kappa2 d m` for $d \ge 1$ and $m > 1$. -/
theorem kappa2_eq_gamma {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    kappa2 d m =
      (m * (1 + (d : ℝ) * (m - 1)) /
          ((m - 1) * (2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) *
            TauCeti.roundSphereVolume d ^ (m - 1))) *
        ((Real.Gamma (1 / 2) * Real.Gamma (1 / (m - 1) + (d : ℝ))) /
          (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2) *
            Real.Gamma (((d : ℝ) + 1) / 2))) ^ (m - 1) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  have hv := TauCeti.roundSphereVolume_pos d
  let P := (2 : ℝ) ^ (1 / (m - 1) + (d : ℝ) - 1) *
    (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) /
      Real.Gamma (1 / (m - 1) + (d : ℝ)))
  have hP_pos : 0 < P := mul_pos (Real.rpow_pos_of_pos two_pos _) (div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))
    (Real.Gamma_pos_of_pos (by positivity)))
  have hP_pow : P * P ^ (m - 2) = P ^ (m - 1) := by
    calc P * P ^ (m - 2) = P ^ (1 : ℝ) * P ^ (m - 2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hP_pos]; congr 1; ring
  have hH_neg1 : transitionH d m (-1) = ((m - 1) / (m * (1 + (d : ℝ) * (m - 1)))) *
      ((d : ℝ) * Metric.unitBallVolume d * P) ^ (m - 1) := by
    rw [transitionH_def, fsKernel0_neg_one_eq_gamma hd hm, fsKernel1_neg_one_eq_gamma hd hm]
    change ((m - 1) / m) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) *
        (P * (1 / (1 + (d : ℝ) * (m - 1)))) * P ^ (m - 2) = _
    calc _ = ((m - 1) / m * (1 / (1 + (d : ℝ) * (m - 1)))) *
          (((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1) * (P * P ^ (m - 2))) := by ring
      _ = _ := by
          rw [hP_pow, ← Real.mul_rpow (mul_nonneg hd0.le (Metric.unitBallVolume_pos d).le)
            hP_pos.le, div_mul_div_comm, mul_one]
  set R := (Real.Gamma (1 / 2) * Real.Gamma (1 / (m - 1) + (d : ℝ))) /
    (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2))
  have hR_pos : 0 < R := div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by positivity)))
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))
  have hdP : (d : ℝ) * Metric.unitBallVolume d * P =
      ((2 : ℝ) ^ (1 / (m - 1) + (d : ℝ) - 1) * TauCeti.roundSphereVolume d) * R⁻¹ := by
    have hvol := (roundSphereVolume_eq_mul_integral_sin_pow hd).symm
    rw [integral_sin_pow_eq_gamma hd, ← Real.Gamma_one_half_eq] at hvol
    have hG12 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hGd1 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hball : (d : ℝ) * Metric.unitBallVolume d * Real.Gamma ((d : ℝ) / 2) =
        TauCeti.roundSphereVolume d * Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 / 2) := by
      rw [eq_div_iff hG12]
      calc (d : ℝ) * Metric.unitBallVolume d * Real.Gamma ((d : ℝ) / 2) * Real.Gamma (1 / 2)
          = ((d : ℝ) * Metric.unitBallVolume d *
              (Real.Gamma (1 / 2) * Real.Gamma ((d : ℝ) / 2) /
                Real.Gamma (((d : ℝ) + 1) / 2))) *
              Real.Gamma (((d : ℝ) + 1) / 2) := by field_simp [hGd1]
        _ = _ := by rw [hvol]
    dsimp [P, R]
    calc _ = (2 : ℝ) ^ (1 / (m - 1) + (d : ℝ) - 1) *
          (((d : ℝ) * Metric.unitBallVolume d * Real.Gamma ((d : ℝ) / 2)) *
            Real.Gamma (1 / (m - 1) + (d : ℝ) / 2) /
            Real.Gamma (1 / (m - 1) + (d : ℝ))) := by ring
      _ = _ := by rw [hball, inv_div]; ring
  have h2_rpow : ((2 : ℝ) ^ (1 / (m - 1) + (d : ℝ) - 1)) ^ (m - 1) =
      (2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) := by
    rw [← Real.rpow_mul two_pos.le]; congr 1; field_simp [hm0.ne']; ring
  have hdP_rpow : ((d : ℝ) * Metric.unitBallVolume d * P) ^ (m - 1) =
      ((2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) * TauCeti.roundSphereVolume d ^ (m - 1)) *
        (R ^ (m - 1))⁻¹ := by
    rw [hdP, Real.mul_rpow (by positivity) (inv_nonneg.mpr hR_pos.le),
      Real.mul_rpow (by positivity) hv.le, h2_rpow, Real.inv_rpow hR_pos.le]
  set T := (2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) * TauCeti.roundSphereVolume d ^ (m - 1)
  have hT_pos : 0 < T := mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hv _)
  rw [kappa2_def, hH_neg1, hdP_rpow, mul_inv, inv_div]
  field_simp [hm0.ne', (by linarith : m ≠ 0), (by positivity : 1 + (d : ℝ) * (m - 1) ≠ 0),
    hT_pos.ne', (Real.rpow_pos_of_pos hR_pos _).ne']
  dsimp [T]; ring_nf

/-- `Real.log ∘ Real.Gamma` is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_log_Gamma : StrictConvexOn ℝ (Ioi 0) (Real.log ∘ Real.Gamma) := by
  have hcont : ContinuousOn (Real.log ∘ Real.Gamma) (Ioi 0) := fun x hx ↦
    (Real.differentiableAt_log_Gamma fun k ↦ by
      linarith [mem_Ioi.mp hx, Nat.cast_nonneg (α := ℝ) k]).continuousAt.continuousWithinAt
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) hcont ?_
  rw [interior_Ioi]
  exact Real.strictMonoOn_digamma_Ioi.congr fun x hx ↦ Real.digamma_eq_deriv_log_Gamma fun k ↦ by
    linarith [mem_Ioi.mp hx, Nat.cast_nonneg (α := ℝ) k]

/-- Strict log-convexity inequality for the Gamma factors in $\kappa_2$. -/
theorem log_Gamma_ineq_kappa2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    Real.log (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2)) +
        Real.log (Real.Gamma (((d : ℝ) + 1) / 2)) <
      Real.log (Real.Gamma (1 / 2)) + Real.log (Real.Gamma (1 / (m - 1) + (d : ℝ))) := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hα : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
  let x₁ : ℝ := 1 / 2
  let x₂ : ℝ := ((d : ℝ) + 1) / 2
  let x₃ : ℝ := 1 / (m - 1) + (d : ℝ) / 2
  let x₄ : ℝ := 1 / (m - 1) + (d : ℝ)
  have hx₁ : x₁ ∈ Ioi (0 : ℝ) := by rw [mem_Ioi]; dsimp [x₁]; norm_num
  have hx₄ : x₄ ∈ Ioi (0 : ℝ) := by rw [mem_Ioi]; dsimp [x₄]; linarith
  have h14 : x₁ < x₄ := by dsimp [x₁, x₄]; linarith
  have hden : x₄ - x₁ ≠ 0 := sub_ne_zero.mpr h14.ne'
  let t : ℝ := (x₂ - x₁) / (x₄ - x₁)
  have ht0 : 0 < t := div_pos (by dsimp [x₁, x₂]; linarith) (by linarith)
  have ht1 : 0 < 1 - t := by
    dsimp [t]; rw [sub_pos, div_lt_one (by linarith)]; dsimp [x₁, x₂, x₄]; linarith
  have hcomb2 : (1 - t) • x₁ + t • x₄ = x₂ := by
    simp only [smul_eq_mul]; dsimp [t]; field_simp [hden]; ring
  have hcomb3 : t • x₁ + (1 - t) • x₄ = x₃ := by
    simp only [smul_eq_mul]
    refine mul_left_cancel₀ hden ?_
    have ht_mul : (x₄ - x₁) * t = x₂ - x₁ := mul_div_cancel₀ _ hden
    have h1t_mul : (x₄ - x₁) * (1 - t) = x₄ - x₂ := by linear_combination -ht_mul
    calc (x₄ - x₁) * (t * x₁ + (1 - t) * x₄)
        = ((x₄ - x₁) * t) * x₁ + ((x₄ - x₁) * (1 - t)) * x₄ := by ring
      _ = (x₂ - x₁) * x₁ + (x₄ - x₂) * x₄ := by rw [ht_mul, h1t_mul]
      _ = (x₄ - x₁) * x₃ := by dsimp [x₁, x₂, x₃, x₄]; ring
  have hc1 := strictConvexOn_log_Gamma.2 hx₁ hx₄ h14.ne ht1 ht0 (by ring)
  have hc2 := strictConvexOn_log_Gamma.2 hx₁ hx₄ h14.ne ht0 ht1 (by ring)
  rw [hcomb2] at hc1; rw [hcomb3] at hc2
  simp only [Function.comp_apply, smul_eq_mul] at hc1 hc2
  dsimp [x₁, x₂, x₃, x₄] at hc1 hc2
  linarith

/-- For $d \ge 1$ and $m > 1$, the Gamma-ratio power factor in $\kappa_2$ strictly exceeds $1$. -/
theorem one_lt_gamma_ratio_rpow_kappa2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    1 < ((Real.Gamma (1 / 2) * Real.Gamma (1 / (m - 1) + (d : ℝ))) /
      (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2))) ^ (m - 1) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  have hG1 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hG2 := Real.Gamma_pos_of_pos (by positivity : 0 < 1 / (m - 1) + (d : ℝ))
  have hG3 := Real.Gamma_pos_of_pos (by positivity : 0 < 1 / (m - 1) + (d : ℝ) / 2)
  have hG4 := Real.Gamma_pos_of_pos (by positivity : 0 < ((d : ℝ) + 1) / 2)
  have hlog := log_Gamma_ineq_kappa2 hd hm
  rw [← Real.log_mul hG3.ne' hG4.ne', ← Real.log_mul hG1.ne' hG2.ne'] at hlog
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log (mul_pos hG3 hG4), Real.exp_log (mul_pos hG1 hG2)] at hexp
  exact Real.one_lt_rpow ((one_lt_div (mul_pos hG3 hG4)).mpr hexp) hm0

/-- Linear-diffusion divergence $\lim_{m \to 1^+} \kappa_2(d, m) = +\infty$ for $d \ge 1$. -/
theorem tendsto_kappa2_nhdsGT_one {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (kappa2 d) (𝓝[>] 1) atTop := by
  let L : ℝ → ℝ := fun m ↦ m * (1 + (d : ℝ) * (m - 1)) /
    ((m - 1) * (2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) * TauCeti.roundSphereVolume d ^ (m - 1))
  have hnum : Tendsto (fun m : ℝ ↦ m * (1 + (d : ℝ) * (m - 1))) (𝓝[>] 1) (𝓝 1) := by
    have hc : Continuous fun m : ℝ ↦ m * (1 + (d : ℝ) * (m - 1)) := by fun_prop
    simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hv := TauCeti.roundSphereVolume_pos d
  have hden_cont : Continuous fun m : ℝ ↦
      (m - 1) * (2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) *
        TauCeti.roundSphereVolume d ^ (m - 1) := by fun_prop
  have hden_zero : Tendsto (fun m : ℝ ↦ (m - 1) * (2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) *
      TauCeti.roundSphereVolume d ^ (m - 1)) (𝓝[>] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hden_cont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with m hm
          exact mul_pos (mul_pos (sub_pos.mpr hm) (Real.rpow_pos_of_pos two_pos _))
            (Real.rpow_pos_of_pos hv _))
  have hinv : Tendsto (fun m : ℝ ↦
      ((m - 1) * (2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) *
        TauCeti.roundSphereVolume d ^ (m - 1))⁻¹) (𝓝[>] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_zero
  have hL_top : Tendsto L (𝓝[>] 1) atTop := by
    simpa only [L, div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop zero_lt_one hnum hinv
  refine tendsto_atTop_mono' _ ?_ hL_top
  filter_upwards [self_mem_nhdsWithin] with m hm
  rw [kappa2_eq_gamma hd hm]
  have hm1 : 1 < m := hm
  have hm0 : 0 < m - 1 := sub_pos.mpr hm1
  have hR := (one_lt_gamma_ratio_rpow_kappa2 hd hm).le
  exact le_mul_of_one_le_right (by dsimp [L]; positivity) hR

end Papers.arxiv_2509_23227
