module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Antonio González Layja, "Evaluating
   Six Apéry-like Series of Weight $5$", arXiv:2510.15008, https://arxiv.org/abs/2510.15008,
   DOI: https://doi.org/10.1080/10652469.2025.2507205. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15008.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2510_15008.PolylogLogTrigIntegrals

/-!
# Complex Polylogarithmic Integrals for Section 2 Equations `(2.12)` and `(2.17)`

This module formalizes the improper integrability and closed-form evaluations of the two
fourth-power complex logarithmic half-line integrals occurring in Lemma 7 of Jorge Antonio
González Layja, *Evaluating Six Apéry-like Series of Weight $5$*, `arXiv:2510.15008v1`, under
standard Lean axioms on canonical shared carriers (`TauCeti.Polylog.polylog`,
`MultipleZeta.polylog`, `riemannZeta`, `Real.log`, and `Complex.log`).

## Main declarations

- `Papers.arxiv_2510_15008.integrableOn_eq_2_17` and
  `Papers.arxiv_2510_15008.integrableOn_eq_2_12`: improper integrability on $(0, \infty)$ of
  $\ln^4(1 + ix)/(1 + x^2)$ and $\ln^4(1 + ix)/(x(1 + x^2))$.
- `Papers.arxiv_2510_15008.integral_complex_log_one_add_I_mul_pow_four_div_one_add_sq` and
  `Papers.arxiv_2510_15008.eq_2_17`: exact evaluation
  $\int_0^\infty \frac{\ln^4(1 + ix)}{1 + x^2}\,dx = 12i\,\mathrm{Li}_5(2)$ and its imaginary part.
- `Papers.arxiv_2510_15008.integral_complex_log_one_add_I_mul_pow_four_div_mul_one_add_sq` and
  `Papers.arxiv_2510_15008.eq_2_12`: exact evaluation
  $\int_0^\infty \frac{\ln^4(1 + ix)}{x(1 + x^2)}\,dx = 24\zeta(5) - 12\mathrm{Li}_5(2)$ and its
  real part.

## Source correspondence

- `main.tex` (`arXiv:2510.15008v1`), Section 2 (Lemma 7):
  - Complex evaluation and Equation `(2.12)` (`\label{2.x8}`, `main.tex:309,312`):
    `integrableOn_eq_2_12`, `integral_complex_log_one_add_I_mul_pow_four_div_mul_one_add_sq`,
    `eq_2_12`
  - Complex evaluation and Equation `(2.17)` (`\label{2.x13}`, `main.tex:347,350`):
    `integrableOn_eq_2_17`, `integral_complex_log_one_add_I_mul_pow_four_div_one_add_sq`,
    `eq_2_17`
-/

public section

namespace Papers.arxiv_2510_15008

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Asymptotic Bounds and Improper Integrability -/

private lemma arctan_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) volume 0 x :=
    Continuous.intervalIntegrable (continuous_const.div (by fun_prop) fun _ ↦ by positivity) 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ Real.hasDerivAt_arctan t) hint1
  rw [Real.arctan_zero, sub_zero] at hftc
  have hle := intervalIntegral.integral_mono_on hx hint1 intervalIntegrable_const fun t _ ↦
    div_le_one_of_le₀ (by nlinarith) (by positivity)
  rwa [hftc, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle

private lemma log_one_add_sq_le_rpow_eighth {x : ℝ} (hx : 1 ≤ x) :
    Real.log (1 + x ^ 2) ≤ 32 * x ^ (1 / 8 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : Real.log (1 + x ^ 2) ≤ (1 + x ^ 2) ^ (1 / 16 : ℝ) / (1 / 16 : ℝ) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have h3 : (1 + x ^ 2) ^ (1 / 16 : ℝ) ≤ ((2 * x) ^ (2 : ℕ)) ^ (1 / 16 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
  rw [← Real.rpow_natCast (2 * x) 2, ← Real.rpow_mul (by positivity)] at h3
  norm_num at h1 h3
  have h4 : (2 * x) ^ (1 / 8 : ℝ) ≤ 2 * x ^ (1 / 8 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hx0.le]
    have h2le := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
      (by norm_num : (1 / 8 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h2le
    exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hx0.le _)
  linarith

private lemma continuous_complex_log_one_add_I_mul :
    Continuous (fun x : ℝ ↦ Complex.log (1 + Complex.I * (x : ℂ))) := by
  rw [funext log_one_add_I_mul_ofReal]
  have hlog : Continuous (fun x : ℝ ↦ Real.log (1 + x ^ 2)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).log fun _ ↦ by positivity
  exact (Complex.continuous_ofReal.comp (continuous_const.mul hlog)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_arctan))

private lemma norm_complex_log_one_add_I_mul_le {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ≤
      1 / 2 * Real.log (1 + x ^ 2) + Real.arctan x := by
  have hlog_nn : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith)
  have ha_nn : 0 ≤ Real.arctan x := Real.arctan_nonneg.mpr hx
  rw [log_one_add_I_mul_ofReal x]
  refine (norm_add_le _ _).trans_eq ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg ha_nn]

private lemma norm_complex_log_one_add_I_mul_le_two_mul {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ≤ 2 * x := by
  have hlog : Real.log (1 + x ^ 2) ≤ x ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ 2)]
  nlinarith [norm_complex_log_one_add_I_mul_le hx, arctan_le_of_nonneg hx]

private lemma norm_complex_log_one_add_I_mul_le_rpow {x : ℝ} (hx : 1 ≤ x) :
    ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ≤ 20 * x ^ (1 / 8 : ℝ) := by
  have hrpow1 : (1 : ℝ) ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hpi_le : Real.arctan x ≤ 4 * x ^ (1 / 8 : ℝ) := by
    linarith [Real.pi_le_four, Real.arctan_lt_pi_div_two x]
  exact (norm_complex_log_one_add_I_mul_le (by linarith)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (log_one_add_sq_le_rpow_eighth hx) (by norm_num))
      hpi_le).trans_eq (by ring))

private lemma one_add_sq_ofReal (x : ℝ) :
    (1 : ℂ) + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) := by
  push_cast; ring

private lemma one_add_sq_eq_mul_I (x : ℝ) :
    (1 : ℂ) + (x : ℂ) ^ 2 = (1 + Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ)) := by
  calc (1 : ℂ) + (x : ℂ) ^ 2 = 1 - Complex.I ^ 2 * (x : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    _ = (1 + Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ)) := by ring

private lemma integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a : ℝ} {l₀ m : E}
    (ha : Tendsto f (𝓝[>] a) (𝓝 l₀)) (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (f'int : IntegrableOn f' (Ioi a)) (hf : Tendsto f atTop (𝓝 m)) :
    ∫ x in Ioi a, f' x = m - l₀ := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (intervalIntegral_tendsto_integral_Ioi a f'int tendsto_id) (hf.sub_const l₀) ?_
  filter_upwards [Ioi_mem_atTop a] with R (hR : a < R)
  have hintR : IntervalIntegrable f' volume a R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr (f'int.mono_set Ioc_subset_Ioi_self)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR (fun y hy ↦ hderiv y hy.1)
    hintR ha (hderiv R hR).continuousAt.continuousWithinAt.tendsto

/-- Improper integrability of $\frac{\ln^4(1 + ix)}{1 + x^2}$ on $(0, \infty)$. -/
theorem integrableOn_eq_2_17 :
    IntegrableOn
      (fun x : ℝ ↦ (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (1 + (x : ℂ) ^ 2))
      (Set.Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun x : ℝ ↦
      (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (1 + (x : ℂ) ^ 2)) :=
    (continuous_complex_log_one_add_I_mul.pow 4).div
      (continuous_const.add (Complex.continuous_ofReal.pow 2)) fun x ↦ by
        rw [one_add_sq_ofReal]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_const (C := 16) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hpow := pow_le_pow_left₀ (norm_nonneg _)
      (norm_complex_log_one_add_I_mul_le_two_mul hx.1.le hx.2) 4
    rw [norm_div, norm_pow, one_add_sq_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ 4 / (1 + x ^ 2)
        ≤ (2 * x) ^ 4 / 1 := div_le_div₀ (by positivity) hpow (by positivity) (by nlinarith)
      _ = 16 * x ^ 4 := by ring
      _ ≤ 16 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1.le hx.2) (by norm_num)
      _ = 16 := by ring
  · have hdom := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1)
      zero_lt_one).const_mul ((20 : ℝ) ^ 4)
    refine hdom.mono' (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hpow : ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ 4 ≤ (20 : ℝ) ^ 4 * x ^ (1 / 2 : ℝ) := by
      calc ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ 4
          ≤ (20 * x ^ (1 / 8 : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_complex_log_one_add_I_mul_le_rpow hx.le) 4
        _ = (20 : ℝ) ^ 4 * x ^ (1 / 2 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le]; norm_num
    rw [norm_div, norm_pow, one_add_sq_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ 4 / (1 + x ^ 2)
        ≤ ((20 : ℝ) ^ 4 * x ^ (1 / 2 : ℝ)) / x ^ 2 :=
          div_le_div₀ (by positivity) hpow (sq_pos_of_pos hx0) (by linarith)
      _ = (20 : ℝ) ^ 4 * x ^ (-3 / 2 : ℝ) := by
          rw [div_eq_mul_inv, show x ^ 2 = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_neg hx0.le,
            mul_assoc, ← Real.rpow_add hx0]; norm_num

/-- Improper integrability of $\frac{\ln^4(1 + ix)}{x(1 + x^2)}$ on $(0, \infty)$. -/
theorem integrableOn_eq_2_12 :
    IntegrableOn
      (fun x : ℝ ↦
        (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / ((x : ℂ) * (1 + (x : ℂ) ^ 2)))
      (Set.Ioi (0 : ℝ)) := by
  have hmeas : ∀ s : Set ℝ, s ⊆ Ioi 0 → MeasurableSet s → AEStronglyMeasurable
      (fun x : ℝ ↦ (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / ((x : ℂ) * (1 + (x : ℂ) ^ 2)))
      (volume.restrict s) := fun s hs hms ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ hms
    refine ContinuousOn.div (continuous_complex_log_one_add_I_mul.continuousOn.pow 4)
      (Complex.continuous_ofReal.continuousOn.mul
        (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.pow 2))) fun x hx ↦ ?_
    have hx0 : (0 : ℝ) < x := hs hx
    rw [one_add_sq_ofReal, ← Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_const (C := 16) (hs := measure_Ioc_lt_top.ne)).mono'
      (hmeas _ Ioc_subset_Ioi_self measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hpow := pow_le_pow_left₀ (norm_nonneg _)
      (norm_complex_log_one_add_I_mul_le_two_mul hx0.le hx.2) 4
    rw [norm_div, norm_pow, one_add_sq_ofReal, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ 4 / (x * (1 + x ^ 2))
        ≤ (2 * x) ^ 4 / x := div_le_div₀ (by positivity) hpow hx0 (by nlinarith)
      _ = 16 * x ^ 3 := by field_simp [hx0.ne']; ring
      _ ≤ 16 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le hx.2) (by norm_num)
      _ = 16 := by ring
  · refine ((integrableOn_eq_2_17.mono_set (Ioi_subset_Ioi zero_le_one)).norm).mono'
      (hmeas _ (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [norm_div, norm_div, norm_pow, one_add_sq_ofReal, ← Complex.ofReal_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-! ### Telescoping Polylogarithmic Antiderivative and Derivatives -/

private noncomputable def polylogPath (c : ℝ) (x : ℝ) : ℂ :=
  (c : ℂ) / (1 + Complex.I * (x : ℂ))

private lemma one_add_I_mul_ne_zero (x : ℝ) : 1 + Complex.I * (x : ℂ) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; simp at hre

private lemma one_sub_I_mul_ne_zero (x : ℝ) : 1 - Complex.I * (x : ℂ) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; simp at hre

private lemma polylogPath_ne_zero {c : ℝ} (hc : c ≠ 0) (x : ℝ) : polylogPath c x ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr hc) (one_add_I_mul_ne_zero x)

private lemma one_sub_polylogPath_eq (c x : ℝ) :
    1 - polylogPath c x =
      (((1 - c + x ^ 2 : ℝ) : ℂ) + Complex.I * ((c * x : ℝ) : ℂ)) / ((1 + x ^ 2 : ℝ) : ℂ) := by
  have h1x2 : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  dsimp [polylogPath]
  field_simp [one_add_I_mul_ne_zero x, h1x2]
  rw [← one_add_sq_ofReal, one_add_sq_eq_mul_I]
  push_cast
  calc (1 + Complex.I * (x : ℂ) - (c : ℂ)) * ((1 + Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ)))
      = (1 + Complex.I * (x : ℂ)) *
          ((1 - (c : ℂ) + (x : ℂ) ^ 2) - (x : ℂ) ^ 2 - Complex.I ^ 2 * (x : ℂ) ^ 2 +
            Complex.I * ((c : ℂ) * (x : ℂ))) := by ring
    _ = (1 + Complex.I * (x : ℂ)) *
          ((1 - (c : ℂ) + (x : ℂ) ^ 2) + Complex.I * ((c : ℂ) * (x : ℂ))) := by
        rw [Complex.I_sq]; ring

private lemma one_sub_polylogPath_im (c x : ℝ) :
    (1 - polylogPath c x).im = c * x / (1 + x ^ 2) := by
  rw [one_sub_polylogPath_eq, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]

private lemma one_sub_polylogPath_mem_slitPlane {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    1 - polylogPath c x ∈ Complex.slitPlane := by
  refine Or.inr ?_; rw [one_sub_polylogPath_im]; positivity

private lemma norm_polylogPath (c x : ℝ) :
    ‖polylogPath c x‖ = |c| / Real.sqrt (1 + x ^ 2) := by
  dsimp [polylogPath]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.one_im,
    Complex.mul_im, Complex.ofReal_re, zero_add]
  ring_nf

private lemma hasDerivAt_one_add_I_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + Complex.I * (t : ℂ)) Complex.I x :=
  ((((hasDerivAt_id x).ofReal_comp).const_mul Complex.I).const_add 1).congr_deriv
    (by simp only [Complex.ofReal_one, mul_one])

private lemma hasDerivAt_polylogPath (c x : ℝ) :
    HasDerivAt (polylogPath c)
      (-(Complex.I / (1 + Complex.I * (x : ℂ))) * polylogPath c x) x := by
  have hd := (hasDerivAt_const x (c : ℂ)).div (hasDerivAt_one_add_I_mul x) (one_add_I_mul_ne_zero x)
  refine hd.congr_deriv ?_
  dsimp [polylogPath]; field_simp [one_add_I_mul_ne_zero x]; ring

private noncomputable def polylogAntideriv (c : ℝ) (x : ℝ) : ℂ :=
  let L := Complex.log (1 + Complex.I * (x : ℂ))
  let w := polylogPath c x
  L ^ 4 * (-Complex.log (1 - w)) +
    4 * L ^ 3 * TauCeti.Polylog.polylog 2 w +
    12 * L ^ 2 * TauCeti.Polylog.polylog 3 w +
    24 * L * TauCeti.Polylog.polylog 4 w +
    24 * TauCeti.Polylog.polylog 5 w

private lemma hasDerivAt_polylogAntideriv {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (polylogAntideriv c)
      ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 *
        (-(Complex.I / (1 + Complex.I * (x : ℂ))) * polylogPath c x /
          (1 - polylogPath c x))) x := by
  let Lf : ℝ → ℂ := fun t ↦ Complex.log (1 + Complex.I * (t : ℂ))
  let L : ℂ := Lf x
  let dL : ℂ := Complex.I / (1 + Complex.I * (x : ℂ))
  let w : ℂ := polylogPath c x
  have hslitL : 1 + Complex.I * (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
  have hslitW : 1 - w ∈ Complex.slitPlane := one_sub_polylogPath_mem_slitPlane hc hx
  have hw_ne : w ≠ 0 := polylogPath_ne_zero hc.ne' x
  have hdL : HasDerivAt Lf dL x :=
    ((hasDerivAt_one_add_I_mul x).clog_real hslitL).congr_deriv rfl
  have hdW : HasDerivAt (polylogPath c) (-dL * w) x := hasDerivAt_polylogPath c x
  have hdLogW : HasDerivAt (fun t ↦ -Complex.log (1 - polylogPath c t))
      ((-dL * w) / (1 - w)) x := by
    have h1mw := ((hasDerivAt_const x (1 : ℂ)).sub hdW).clog_real (by simpa using hslitW)
    exact h1mw.neg.congr_deriv (by dsimp [Pi.sub_apply]; ring)
  have hdLi : ∀ k : ℕ, HasDerivAt (fun t ↦ TauCeti.Polylog.polylog (k + 2 : ℕ) (polylogPath c t))
      (-dL * TauCeti.Polylog.polylog (k + 1 : ℕ) w) x := fun k ↦ by
    refine ((hasDerivAt_tauCeti_polylog_succ k hslitW hw_ne).comp x hdW).congr_deriv ?_
    field_simp [hw_ne]
  have hd0 := (hdL.pow 4).mul hdLogW
  have hd1 := ((hdL.pow 3).const_mul (4 : ℂ)).mul (hdLi 0)
  have hd2 := ((hdL.pow 2).const_mul (12 : ℂ)).mul (hdLi 1)
  have hd3 := (hdL.const_mul (24 : ℂ)).mul (hdLi 2)
  have hd4 := (hdLi 3).const_mul (24 : ℂ)
  rw [show ((0 + 1 : ℕ) : ℤ) = 1 from rfl, TauCeti.Polylog.polylog_one] at hd1
  refine ((((hd0.add hd1).add hd2).add hd3).add hd4).congr_deriv ?_
  dsimp [Lf, L, dL, w]; ring

private lemma one_sub_polylogPath_two (x : ℝ) :
    1 - polylogPath 2 x = -(1 - Complex.I * (x : ℂ)) / (1 + Complex.I * (x : ℂ)) := by
  dsimp [polylogPath]; field_simp [one_add_I_mul_ne_zero x]; ring

private lemma one_sub_polylogPath_one (x : ℝ) :
    1 - polylogPath 1 x = Complex.I * (x : ℂ) / (1 + Complex.I * (x : ℂ)) := by
  dsimp [polylogPath]; field_simp [one_add_I_mul_ne_zero x]; ring

private lemma hasDerivAt_antideriv_eq_2_17 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (-Complex.I / 2) * polylogAntideriv 2 t)
      ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (1 + (x : ℂ) ^ 2)) x := by
  refine ((hasDerivAt_polylogAntideriv (by norm_num : (0 : ℝ) < 2) hx).const_mul
    (-Complex.I / 2)).congr_deriv ?_
  have h1 : 1 + Complex.I * (x : ℂ) ≠ 0 := one_add_I_mul_ne_zero x
  have h1m : 1 - Complex.I * (x : ℂ) ≠ 0 := one_sub_I_mul_ne_zero x
  have h3 : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    rw [one_add_sq_ofReal]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [one_sub_polylogPath_two, polylogPath, one_add_sq_eq_mul_I]
  rw [one_add_sq_eq_mul_I] at h3
  field_simp [h1, h1m, h3]
  rw [Complex.I_sq]; push_cast; ring

private lemma hasDerivAt_antideriv_eq_2_12 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ -polylogAntideriv 1 t + (1 / 2 : ℂ) * polylogAntideriv 2 t)
      ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / ((x : ℂ) * (1 + (x : ℂ) ^ 2))) x := by
  have hd1 := (hasDerivAt_polylogAntideriv zero_lt_one hx).neg
  have hd2 := (hasDerivAt_polylogAntideriv (by norm_num : (0 : ℝ) < 2) hx).const_mul (1 / 2 : ℂ)
  refine (hd1.add hd2).congr_deriv ?_
  have h1 : 1 + Complex.I * (x : ℂ) ≠ 0 := one_add_I_mul_ne_zero x
  have h1m : 1 - Complex.I * (x : ℂ) ≠ 0 := one_sub_I_mul_ne_zero x
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h3 : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    rw [one_add_sq_ofReal]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [one_sub_polylogPath_one, one_sub_polylogPath_two, polylogPath, polylogPath,
    one_add_sq_eq_mul_I]
  rw [one_add_sq_eq_mul_I] at h3
  field_simp [h1, h1m, hx_ne, h3]
  push_cast; ring

/-! ### Asymptotics at $+\infty$ and $0^+$ -/

private lemma ae_ne_real (a : ℝ) : ∀ᵐ t : ℝ ∂volume, t ≠ a :=
  ae_iff.mpr (by simp)

private lemma norm_tauCeti_polylog_nat_add_two_le (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖TauCeti.Polylog.polylog (k + 2 : ℕ) z‖ ≤ 3 / 2 * ‖z‖ := by
  rw [TauCeti.Polylog.polylog_nat_add_two, norm_mul, norm_inv, Complex.norm_natCast]
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ (3 / 2 * ‖z‖) * (-Real.log t) ^ k) volume 0 1 := by
    have hpow := (intervalIntegrable_pow_mul_log_pow 0 k).const_mul ((3 / 2 * ‖z‖) * (-1 : ℝ) ^ k)
    refine hpow.congr fun t _ ↦ ?_
    rw [pow_zero, one_mul, show -Real.log t = (-1 : ℝ) * Real.log t by ring, mul_pow]; ring
  have hnorm_le : ‖∫ t : ℝ in (0 : ℝ)..1,
        ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)‖ ≤
      ∫ t : ℝ in (0 : ℝ)..1, (3 / 2 * ‖z‖) * (-Real.log t) ^ k := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hint_g
    filter_upwards [ae_ne_real 1] with t ht1 ht_ioc
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 ht1⟩
    have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
    have htz : ‖-((t : ℂ) * z)‖ ≤ 1 / 2 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.1, ht.2, hz]
    have hlog1 : ‖-Complex.log (1 - (t : ℂ) * z)‖ ≤ 3 / 2 * (t * ‖z‖) := by
      rw [norm_neg, show (1 : ℂ) - (t : ℂ) * z = 1 + (-((t : ℂ) * z)) by ring]
      refine (Complex.norm_log_one_add_half_le_self htz).trans_eq ?_
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg ht.1.le]
    calc (-Real.log t) ^ k * ‖-Complex.log (1 - (t : ℂ) * z)‖ / t
        ≤ (-Real.log t) ^ k * (3 / 2 * (t * ‖z‖)) / t :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog1 (pow_nonneg hlog_nn k)) ht.1.le
      _ = (3 / 2 * ‖z‖) * (-Real.log t) ^ k := by field_simp [ht.1.ne']
  have heval_g : ∫ t : ℝ in (0 : ℝ)..1, (3 / 2 * ‖z‖) * (-Real.log t) ^ k =
      3 / 2 * ‖z‖ * (k.factorial : ℝ) := by
    have hcongr : ∫ t : ℝ in (0 : ℝ)..1, (3 / 2 * ‖z‖) * (-Real.log t) ^ k =
        (3 / 2 * ‖z‖ * (-1 : ℝ) ^ k) * ∫ t : ℝ in (0 : ℝ)..1, t ^ 0 * (Real.log t) ^ k := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [pow_zero, one_mul, show -Real.log t = (-1 : ℝ) * Real.log t by ring, mul_pow]; ring
    rw [hcongr, integral_pow_mul_log_pow 0 k]
    norm_num
    calc 3 / 2 * ‖z‖ * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (k.factorial : ℝ))
        = 3 / 2 * ‖z‖ * (((-1 : ℝ) * -1) ^ k * (k.factorial : ℝ)) := by rw [mul_pow]; ring
      _ = 3 / 2 * ‖z‖ * (k.factorial : ℝ) := by norm_num
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  calc ((k.factorial : ℝ))⁻¹ * ‖∫ t : ℝ in (0 : ℝ)..1,
        ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)‖
      ≤ ((k.factorial : ℝ))⁻¹ * (3 / 2 * ‖z‖ * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hnorm_le.trans_eq heval_g) (inv_nonneg.mpr hfac.le)
    _ = 3 / 2 * ‖z‖ := by field_simp [hfac.ne']

private lemma tendsto_polylogAntideriv_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (polylogAntideriv c) atTop (𝓝 0) := by
  have hL_pow_le : ∀ (j : ℕ) {x : ℝ}, j ≤ 4 → 2 ≤ x →
      ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ j ≤ (20 : ℝ) ^ j * x ^ (1 / 2 : ℝ) := by
    intro j x hj hx
    have hx0 : 0 < x := by positivity
    have hj4 : (j : ℝ) ≤ 4 := by exact_mod_cast hj
    calc ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ j
        ≤ (20 * x ^ (1 / 8 : ℝ)) ^ j :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_complex_log_one_add_I_mul_le_rpow (by linarith)) j
      _ = (20 : ℝ) ^ j * x ^ ((j : ℝ) / 8) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le]; congr 2; ring
      _ ≤ (20 : ℝ) ^ j * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
            (by positivity)
  have hw_le : ∀ {x : ℝ}, max (2 * c) 2 ≤ x →
      ‖polylogPath c x‖ ≤ 1 / 2 ∧ ‖polylogPath c x‖ ≤ c * x⁻¹ := fun {x} hx ↦ by
    have hx2c : 2 * c ≤ x := (le_max_left _ _).trans hx
    have hx0 : 0 < x := by linarith
    have hsxx : x ≤ Real.sqrt (1 + x ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hx0.le]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [norm_polylogPath, abs_of_pos hc]
    have hcx : c / Real.sqrt (1 + x ^ 2) ≤ c / x := div_le_div_of_nonneg_left hc.le hx0 hsxx
    have hhalf : c / x ≤ 1 / 2 := by rw [div_le_div_iff₀ hx0 two_pos]; linarith
    exact ⟨hcx.trans hhalf, by simpa only [div_eq_mul_inv] using hcx⟩
  have hterm : ∀ (C : ℝ) (j : ℕ) (g : ℂ → ℂ), j ≤ 4 →
      (∀ {z : ℂ}, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ 3 / 2 * ‖z‖) →
      Tendsto (fun x : ℝ ↦ (C : ℂ) * (Complex.log (1 + Complex.I * (x : ℂ))) ^ j *
        g (polylogPath c x)) atTop (𝓝 0) := by
    intro C j g hj hg
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ (3 / 2 * c * |C| * (20 : ℝ) ^ j) * x ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (3 / 2 * c * |C| * (20 : ℝ) ^ j)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [Ici_mem_atTop (max (2 * c) 2)] with x hx
    have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
    have hx0 : 0 < x := by linarith
    obtain ⟨hw_half, hw_inv⟩ := hw_le hx
    have hg_le : ‖g (polylogPath c x)‖ ≤ 3 / 2 * (c * x⁻¹) :=
      (hg hw_half).trans (mul_le_mul_of_nonneg_left hw_inv (by norm_num))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have hrpow : x ^ (1 / 2 : ℝ) * x⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]; norm_num
    calc |C| * ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ j * ‖g (polylogPath c x)‖
        ≤ |C| * ((20 : ℝ) ^ j * x ^ (1 / 2 : ℝ)) * (3 / 2 * (c * x⁻¹)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hL_pow_le j hj hx2) (abs_nonneg C))
            hg_le (norm_nonneg _) (by positivity)
      _ = (3 / 2 * c * |C| * (20 : ℝ) ^ j) * (x ^ (1 / 2 : ℝ) * x⁻¹) := by ring
      _ = (3 / 2 * c * |C| * (20 : ℝ) ^ j) * x ^ (-(1 / 2 : ℝ)) := by rw [hrpow]
  have h0 := hterm 1 4 (fun z ↦ -Complex.log (1 - z)) le_rfl (fun {z} hz ↦ by
    rw [norm_neg, show (1 : ℂ) - z = 1 + (-z) by ring]
    exact (Complex.norm_log_one_add_half_le_self (by rw [norm_neg]; exact hz)).trans_eq
      (by rw [norm_neg]))
  have h1 := hterm 4 3 (TauCeti.Polylog.polylog 2) (by omega)
    (fun {z} hz ↦ norm_tauCeti_polylog_nat_add_two_le 0 hz)
  have h2 := hterm 12 2 (TauCeti.Polylog.polylog 3) (by omega)
    (fun {z} hz ↦ norm_tauCeti_polylog_nat_add_two_le 1 hz)
  have h3 := hterm 24 1 (TauCeti.Polylog.polylog 4) (by omega)
    (fun {z} hz ↦ norm_tauCeti_polylog_nat_add_two_le 2 hz)
  have h4 := hterm 24 0 (TauCeti.Polylog.polylog 5) (by omega)
    (fun {z} hz ↦ norm_tauCeti_polylog_nat_add_two_le 3 hz)
  rw [show (0 : ℂ) = 0 + 0 + 0 + 0 + 0 by ring]
  refine ((((h0.add h1).add h2).add h3).add h4).congr fun _ ↦ ?_
  dsimp [polylogAntideriv]; simp only [one_mul, pow_one, pow_zero, mul_one]

private lemma tendsto_log_pow_four_mul_neg_log_one_sub_polylogPath {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun x : ℝ ↦
        (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 * (-Complex.log (1 - polylogPath c x)))
      (𝓝[>] 0) (𝓝 0) := by
  have hL_lim : Tendsto (fun x : ℝ ↦ Complex.log (1 + Complex.I * (x : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, Complex.log_one] using
      (continuous_complex_log_one_add_I_mul.continuousAt (x := 0)).continuousWithinAt.tendsto
  rcases eq_or_ne c 1 with rfl | hc1
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto
        (fun x : ℝ ↦
          16 * ‖Real.log x * x ^ (4 : ℝ)‖ + 16 * (Real.log 2 + Real.pi) * x ^ 4)
        (𝓝[>] 0) (𝓝 0) := by
      have ha1 := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 4)).norm.const_mul 16
      have ha2 : Tendsto (fun x : ℝ ↦ 16 * (Real.log 2 + Real.pi) * x ^ 4) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_pow (by omega : 4 ≠ 0), mul_zero] using
          (by fun_prop : ContinuousAt
            (fun x : ℝ ↦ 16 * (Real.log 2 + Real.pi) * x ^ 4) 0).continuousWithinAt.tendsto
      simpa only [mul_zero, norm_zero, add_zero] using ha1.add ha2
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ ?_) hlim
    have hx0 : 0 < x := hx.1
    have hnorm_w : ‖1 - polylogPath 1 x‖ = x / Real.sqrt (1 + x ^ 2) := by
      rw [one_sub_polylogPath_one, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hx0.le, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im,
        Complex.one_im, Complex.mul_im, Complex.ofReal_re, zero_add]
      ring_nf
    have hpl : ‖-Complex.log (1 - polylogPath 1 x)‖ ≤ |Real.log x| + (Real.log 2 + Real.pi) := by
      rw [norm_neg]
      set z : ℂ := 1 - polylogPath 1 x
      have hz_norm_le : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
        calc ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ ≤ |Real.log ‖z‖| + Real.pi := by
              rw [Complex.log_re, Complex.log_im]; linarith [Complex.abs_arg_le_pi z]
      have hsx_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsx_le : Real.sqrt (1 + x ^ 2) ≤ 2 :=
        (by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] :
          Real.sqrt 4 = 2) ▸ Real.sqrt_le_sqrt (by nlinarith [hx.2])
      have hlog_sqrt_nn : 0 ≤ Real.log (Real.sqrt (1 + x ^ 2)) :=
        Real.log_nonneg (by rw [Real.le_sqrt' (by norm_num)]; nlinarith)
      have hlog_sqrt_le : Real.log (Real.sqrt (1 + x ^ 2)) ≤ Real.log 2 :=
        Real.log_le_log hsx_pos hsx_le
      rw [hnorm_w, Real.log_div hx0.ne' hsx_pos.ne'] at hz_norm_le
      linarith [abs_sub (Real.log x) (Real.log (Real.sqrt (1 + x ^ 2))),
        abs_of_nonneg hlog_sqrt_nn]
    have hpow4 : ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ 4 ≤ 16 * x ^ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _)
        (norm_complex_log_one_add_I_mul_le_two_mul hx0.le hx.2.le) 4).trans_eq (by ring)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_mul, Real.rpow_ofNat,
      abs_of_pos (pow_pos hx0 4)]
    calc ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ 4 * ‖-Complex.log (1 - polylogPath 1 x)‖
        ≤ (16 * x ^ 4) * (|Real.log x| + (Real.log 2 + Real.pi)) :=
          mul_le_mul hpow4 hpl (norm_nonneg _) (by positivity)
      _ = 16 * (|Real.log x| * x ^ 4) + 16 * (Real.log 2 + Real.pi) * x ^ 4 := by ring
  · have hw_lim : Tendsto (fun x : ℝ ↦ 1 - polylogPath c x) (𝓝[>] 0) (𝓝 (1 - (c : ℂ))) := by
      have hc0 : ContinuousAt (fun x : ℝ ↦ 1 - polylogPath c x) 0 :=
        continuousAt_const.sub (continuousAt_const.div
          (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))
          (by simp))
      simpa only [polylogPath, Complex.ofReal_zero, mul_zero, add_zero, div_one] using
        hc0.continuousWithinAt.tendsto
    have hlog_lim : Tendsto (fun x : ℝ ↦ -Complex.log (1 - polylogPath c x)) (𝓝[>] 0)
        (𝓝 (-Complex.log (1 - (c : ℂ)))) := by
      rcases lt_or_gt_of_ne hc1 with hlt | hgt
      · exact (hw_lim.clog (Or.inl (by simp; linarith))).neg
      · have hw_within : Tendsto (fun x : ℝ ↦ 1 - polylogPath c x) (𝓝[>] 0)
            (𝓝[{w : ℂ | 0 ≤ w.im}] (1 - (c : ℂ))) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_lim ?_
          filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          rw [one_sub_polylogPath_im]; positivity
        have hcont : ContinuousWithinAt Complex.log {w : ℂ | 0 ≤ w.im} (1 - (c : ℂ)) :=
          Complex.continuousWithinAt_log_of_re_neg_of_im_zero (by simp; linarith) (by simp)
        exact (hcont.tendsto.comp hw_within).neg
    simpa only [zero_pow (by omega : 4 ≠ 0), zero_mul] using (hL_lim.pow 4).mul hlog_lim

private lemma tendsto_tauCeti_polylog_comp_polylogPath {c : ℝ} (hc : 1 ≤ c) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ TauCeti.Polylog.polylog (k + 2 : ℕ) (polylogPath c x)) (𝓝[>] 0)
      (𝓝 (TauCeti.Polylog.polylog (k + 2 : ℕ) (c : ℂ))) := by
  have hc0 : 0 < c := by linarith
  simp_rw [TauCeti.Polylog.polylog_nat_add_two]
  refine Tendsto.const_mul _ ?_
  let F : ℝ → ℝ → ℂ := fun x t ↦
    ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * polylogPath c x)) / (t : ℂ)
  let f : ℝ → ℂ := fun t ↦
    ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * (c : ℂ))) / (t : ℂ)
  let bound : ℝ → ℝ := fun t ↦
    (3 / 2 * c) * (-Real.log t) ^ k +
      (2 * c * (Real.log (2 * c)) ^ k) *
        (|Real.log (1 - c * t)| + Real.log (Real.sqrt 2) + Real.log (1 + c) + Real.pi)
  have hint_logk : IntervalIntegrable (fun t : ℝ ↦ (3 / 2 * c) * (-Real.log t) ^ k)
      volume 0 1 := by
    have h := (intervalIntegrable_pow_mul_log_pow 0 k).const_mul ((3 / 2 * c) * (-1 : ℝ) ^ k)
    refine h.congr fun t _ ↦ ?_
    rw [pow_zero, one_mul, show -Real.log t = (-1 : ℝ) * Real.log t by ring, mul_pow]; ring
  have hint_log1c : IntervalIntegrable (fun t : ℝ ↦ |Real.log (1 - c * t)|) volume 0 1 := by
    have h1 := ((intervalIntegral.intervalIntegrable_log' (a := 1 - c) (b := 1)).comp_sub_left
      1).symm.comp_mul_left (c := c)
    rw [sub_self, zero_div, sub_sub_cancel, div_self hc0.ne'] at h1
    simpa only [Real.norm_eq_abs] using h1.norm
  have hbound_int : IntervalIntegrable bound volume 0 1 :=
    hint_logk.add (((((hint_log1c.add intervalIntegrable_const).add
      intervalIntegrable_const).add intervalIntegrable_const).const_mul
      (2 * c * (Real.log (2 * c)) ^ k)))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
    ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hcont : ContinuousOn (F x) (Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.div (ContinuousOn.mul ?_ (ContinuousOn.neg ?_))
        Complex.continuous_ofReal.continuousOn (fun t ht ↦ Complex.ofReal_ne_zero.mpr ht.1.ne')
      · exact (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.neg (Real.continuousOn_log.mono
            fun (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ht.1.ne'))).pow k
      · refine ContinuousOn.clog (continuousOn_const.sub
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) fun t ht ↦ ?_
        rw [show 1 - (t : ℂ) * polylogPath c x = 1 - polylogPath (t * c) x by
          dsimp [polylogPath]; push_cast; ring]
        exact one_sub_polylogPath_mem_slitPlane (mul_pos ht.1 hc0) hx
    rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    filter_upwards [ae_ne_real 1, ae_ne_real (1 / c)] with t ht1 htc ht_uIoc
    rw [uIoc_of_le zero_le_one] at ht_uIoc
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 ht1⟩
    have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
    have hsx_ge : 1 ≤ Real.sqrt (1 + x ^ 2) := by
      rw [Real.le_sqrt' (by norm_num)]; nlinarith
    have hlog_sqrt2_nn : 0 ≤ Real.log (Real.sqrt 2) :=
      Real.log_nonneg (show 1 ≤ Real.sqrt 2 by rw [Real.le_sqrt' (by norm_num)]; norm_num)
    have hlog1c_nn : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
    have hlog2c_nn : 0 ≤ Real.log (2 * c) := Real.log_nonneg (by linarith)
    have hterm1_nn : 0 ≤ (3 / 2 * c) * (-Real.log t) ^ k := by positivity
    have hterm2_nn : 0 ≤ (2 * c * (Real.log (2 * c)) ^ k) *
        (|Real.log (1 - c * t)| + Real.log (Real.sqrt 2) + Real.log (1 + c) + Real.pi) := by
      have := Real.pi_pos; positivity
    dsimp [F, bound]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg ht.1.le]
    rcases le_or_gt t (1 / (2 * c)) with hth | hth
    · have htz : ‖-((t : ℂ) * polylogPath c x)‖ ≤ 1 / 2 := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_polylogPath,
          abs_of_pos hc0]
        calc t * (c / Real.sqrt (1 + x ^ 2)) ≤ t * c :=
              mul_le_mul_of_nonneg_left (div_le_self hc0.le hsx_ge) ht.1.le
          _ ≤ 1 / (2 * c) * c := mul_le_mul_of_nonneg_right hth hc0.le
          _ = 1 / 2 := by field_simp [hc0.ne']
      have hlog1 : ‖-Complex.log (1 - (t : ℂ) * polylogPath c x)‖ ≤ 3 / 2 * (t * c) := by
        rw [norm_neg, show (1 : ℂ) - (t : ℂ) * polylogPath c x =
          1 + (-((t : ℂ) * polylogPath c x)) by ring]
        refine (Complex.norm_log_one_add_half_le_self htz).trans ?_
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_polylogPath,
          abs_of_pos hc0]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (div_le_self hc0.le hsx_ge) ht.1.le) (by norm_num)
      have hpart1 : (-Real.log t) ^ k * ‖-Complex.log (1 - (t : ℂ) * polylogPath c x)‖ / t ≤
          (3 / 2 * c) * (-Real.log t) ^ k := by
        calc (-Real.log t) ^ k * ‖-Complex.log (1 - (t : ℂ) * polylogPath c x)‖ / t
            ≤ (-Real.log t) ^ k * (3 / 2 * (t * c)) / t :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog1 (pow_nonneg hlog_nn k)) ht.1.le
          _ = (3 / 2 * c) * (-Real.log t) ^ k := by field_simp [ht.1.ne']
      linarith
    · set z : ℂ := 1 - (t : ℂ) * polylogPath c x
      have hzeq : z =
          (((1 - c * t : ℝ) : ℂ) + Complex.I * (x : ℂ)) / (1 + Complex.I * (x : ℂ)) := by
        dsimp [z, polylogPath]; field_simp [one_add_I_mul_ne_zero x]; push_cast; ring
      have hznorm_eq : ‖z‖ = Real.sqrt ((1 - c * t) ^ 2 + x ^ 2) / Real.sqrt (1 + x ^ 2) := by
        rw [hzeq, norm_div, Complex.norm_def, Complex.normSq_apply, Complex.norm_def,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, zero_add, Complex.one_re, Complex.one_im]
        ring_nf
      have hct_ne : 1 - c * t ≠ 0 := fun h ↦ htc (by
        have h1 : c * t = 1 := by linarith
        field_simp [hc0.ne']; linarith)
      have hz_lower : |1 - c * t| / Real.sqrt 2 ≤ ‖z‖ := by
        rw [hznorm_eq]
        have hnum : |1 - c * t| ≤ Real.sqrt ((1 - c * t) ^ 2 + x ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
        exact div_le_div₀ (Real.sqrt_nonneg _) hnum (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2]))
      have hz_upper : ‖z‖ ≤ 1 + c := by
        calc ‖1 - (t : ℂ) * polylogPath c x‖
            ≤ 1 + ‖(t : ℂ) * polylogPath c x‖ := by
              simpa only [norm_one] using norm_sub_le (1 : ℂ) ((t : ℂ) * polylogPath c x)
          _ ≤ 1 + c := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_polylogPath,
                abs_of_pos hc0]
              nlinarith [div_le_self hc0.le hsx_ge, ht.1, ht.2]
      have hz_pos : 0 < ‖z‖ :=
        lt_of_lt_of_le (div_pos (abs_pos.mpr hct_ne) (Real.sqrt_pos.mpr two_pos)) hz_lower
      have hre_log : |Real.log ‖z‖| ≤
          |Real.log (1 - c * t)| + Real.log (Real.sqrt 2) + Real.log (1 + c) := by
        have h1 := Real.log_le_log (div_pos (abs_pos.mpr hct_ne) (Real.sqrt_pos.mpr two_pos))
          hz_lower
        have h2 := Real.log_le_log hz_pos hz_upper
        rw [Real.log_div (abs_ne_zero.mpr hct_ne) (Real.sqrt_pos.mpr two_pos).ne',
          Real.log_abs] at h1
        exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (1 - c * t))],
          by linarith [abs_nonneg (Real.log (1 - c * t))]⟩
      have hlogz : ‖-Complex.log z‖ ≤
          |Real.log (1 - c * t)| + Real.log (Real.sqrt 2) + Real.log (1 + c) + Real.pi := by
        rw [norm_neg]
        calc ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ ≤ |Real.log ‖z‖| + Real.pi := by
              rw [Complex.log_re, Complex.log_im]; linarith [Complex.abs_arg_le_pi z]
          _ ≤ _ := by linarith
      have hlogt_pow : (-Real.log t) ^ k ≤ (Real.log (2 * c)) ^ k := by
        have hlt := Real.log_le_log (by positivity : 0 < 1 / (2 * c)) hth.le
        rw [one_div, Real.log_inv] at hlt
        exact pow_le_pow_left₀ hlog_nn (by linarith) k
      have htinv : 1 / t ≤ 2 * c := by
        rw [div_le_iff₀ ht.1]; rw [div_lt_iff₀ (by positivity : 0 < 2 * c)] at hth; linarith
      have hpart2 : (-Real.log t) ^ k * ‖-Complex.log z‖ / t ≤
          (2 * c * (Real.log (2 * c)) ^ k) *
            (|Real.log (1 - c * t)| + Real.log (Real.sqrt 2) + Real.log (1 + c) + Real.pi) := by
        calc (-Real.log t) ^ k * ‖-Complex.log z‖ / t
            = (1 / t) * (-Real.log t) ^ k * ‖-Complex.log z‖ := by ring
          _ ≤ (2 * c) * (Real.log (2 * c)) ^ k *
                (|Real.log (1 - c * t)| + Real.log (Real.sqrt 2) + Real.log (1 + c) + Real.pi) :=
              mul_le_mul (mul_le_mul htinv hlogt_pow (pow_nonneg hlog_nn k) (by positivity))
                hlogz (norm_nonneg _) (by positivity)
          _ = _ := by ring
      linarith
  · filter_upwards [ae_ne_real 1, ae_ne_real (1 / c)] with t ht1 htc ht_uIoc
    rw [uIoc_of_le zero_le_one] at ht_uIoc
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 ht1⟩
    have hw_lim : Tendsto (fun x : ℝ ↦ 1 - (t : ℂ) * polylogPath c x) (𝓝[>] 0)
        (𝓝 (1 - (t : ℂ) * (c : ℂ))) := by
      have hc0 : ContinuousAt (fun x : ℝ ↦ 1 - (t : ℂ) * polylogPath c x) 0 :=
        continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.div
          (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))
          (by simp)))
      simpa only [polylogPath, Complex.ofReal_zero, mul_zero, add_zero, div_one] using
        hc0.continuousWithinAt.tendsto
    have hct_ne : 1 - c * t ≠ 0 := fun h ↦ htc (by
      have h1 : c * t = 1 := by linarith
      field_simp [hc0.ne']; linarith)
    have hlog_lim : Tendsto (fun x : ℝ ↦ -Complex.log (1 - (t : ℂ) * polylogPath c x)) (𝓝[>] 0)
        (𝓝 (-Complex.log (1 - (t : ℂ) * (c : ℂ)))) := by
      rcases lt_or_gt_of_ne hct_ne with hlt | hgt
      · have hw_within : Tendsto (fun x : ℝ ↦ 1 - (t : ℂ) * polylogPath c x) (𝓝[>] 0)
            (𝓝[{w : ℂ | 0 ≤ w.im}] (1 - (t : ℂ) * (c : ℂ))) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_lim ?_
          filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          rw [show 1 - (t : ℂ) * polylogPath c x = 1 - polylogPath (t * c) x by
            dsimp [polylogPath]; push_cast; ring, one_sub_polylogPath_im]
          have ht0 : 0 < t := ht.1
          positivity
        have hcont : ContinuousWithinAt Complex.log {w : ℂ | 0 ≤ w.im} (1 - (t : ℂ) * (c : ℂ)) :=
          Complex.continuousWithinAt_log_of_re_neg_of_im_zero (by simp; linarith) (by simp)
        exact (hcont.tendsto.comp hw_within).neg
      · exact (hw_lim.clog (Or.inl (by simp; linarith))).neg
    exact (tendsto_const_nhds.mul hlog_lim).div_const (t : ℂ)

private lemma tendsto_polylogAntideriv_nhdsGT_zero {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (polylogAntideriv c) (𝓝[>] 0) (𝓝 (24 * TauCeti.Polylog.polylog 5 (c : ℂ))) := by
  have hL_lim : Tendsto (fun x : ℝ ↦ Complex.log (1 + Complex.I * (x : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, Complex.log_one] using
      (continuous_complex_log_one_add_I_mul.continuousAt (x := 0)).continuousWithinAt.tendsto
  have h0 := tendsto_log_pow_four_mul_neg_log_one_sub_polylogPath (by linarith : 0 < c)
  have h1 : Tendsto (fun x : ℝ ↦
      4 * (Complex.log (1 + Complex.I * (x : ℂ))) ^ 3 *
        TauCeti.Polylog.polylog 2 (polylogPath c x)) (𝓝[>] 0) (𝓝 0) := by
    have ht := tendsto_tauCeti_polylog_comp_polylogPath hc 0
    rw [show ((0 + 2 : ℕ) : ℤ) = 2 from rfl] at ht
    simpa only [zero_pow (by omega : 3 ≠ 0), mul_zero, zero_mul] using
      ((hL_lim.pow 3).const_mul 4).mul ht
  have h2 : Tendsto (fun x : ℝ ↦
      12 * (Complex.log (1 + Complex.I * (x : ℂ))) ^ 2 *
        TauCeti.Polylog.polylog 3 (polylogPath c x)) (𝓝[>] 0) (𝓝 0) := by
    have ht := tendsto_tauCeti_polylog_comp_polylogPath hc 1
    rw [show ((1 + 2 : ℕ) : ℤ) = 3 from rfl] at ht
    simpa only [zero_pow (by omega : 2 ≠ 0), mul_zero, zero_mul] using
      ((hL_lim.pow 2).const_mul 12).mul ht
  have h3 : Tendsto (fun x : ℝ ↦
      24 * Complex.log (1 + Complex.I * (x : ℂ)) *
        TauCeti.Polylog.polylog 4 (polylogPath c x)) (𝓝[>] 0) (𝓝 0) := by
    have ht := tendsto_tauCeti_polylog_comp_polylogPath hc 2
    rw [show ((2 + 2 : ℕ) : ℤ) = 4 from rfl] at ht
    simpa only [mul_zero, zero_mul] using (hL_lim.const_mul 24).mul ht
  have h4 := (tendsto_tauCeti_polylog_comp_polylogPath hc 3).const_mul (24 : ℂ)
  rw [show ((3 + 2 : ℕ) : ℤ) = 5 from rfl] at h4
  rw [show (24 : ℂ) * TauCeti.Polylog.polylog 5 (c : ℂ) =
      0 + 0 + 0 + 0 + 24 * TauCeti.Polylog.polylog 5 (c : ℂ) by ring]
  exact (((h0.add h1).add h2).add h3).add h4

/-! ### Closed-Form Evaluations `(2.17)` and `(2.12)` -/

/-- Exact complex evaluation
$\int_0^\infty \frac{\ln^4(1 + ix)}{1 + x^2}\,dx = 12i\,\mathrm{Li}_5(2)$ (`main.tex:347`). -/
theorem integral_complex_log_one_add_I_mul_pow_four_div_one_add_sq :
    ∫ x in Set.Ioi (0 : ℝ),
      (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (1 + (x : ℂ) ^ 2) =
      Complex.I * (12 * TauCeti.Polylog.polylog 5 2) := by
  have ha := (tendsto_polylogAntideriv_nhdsGT_zero (by norm_num : (1 : ℝ) ≤ 2)).const_mul
    (-Complex.I / 2)
  have hinf := (tendsto_polylogAntideriv_atTop (by norm_num : (0 : ℝ) < 2)).const_mul
    (-Complex.I / 2)
  rw [mul_zero] at hinf
  rw [integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT ha
    (fun _ hx ↦ hasDerivAt_antideriv_eq_2_17 hx) integrableOn_eq_2_17 hinf]
  norm_num; ring

/-- Imaginary-part evaluation (`\label{2.x13}`, `main.tex:350`):
$$\Im\left\{\int_0^\infty \frac{\ln^4(1 + ix)}{1 + x^2}\,dx\right\} =
  12\,\mathrm{Li}_5\!\left(\frac{1}{2}\right) + 24\ln(2)\zeta(4) + 4\ln^3(2)\zeta(2) -
  \frac{1}{10}\ln^5(2).$$ -/
theorem eq_2_17 :
    (∫ x in Set.Ioi (0 : ℝ),
      (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (1 + (x : ℂ) ^ 2)).im =
      12 * MultipleZeta.polylog 5 (1 / 2) + 24 * Real.log 2 * (riemannZeta 4).re +
        4 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 1 / 10 * (Real.log 2) ^ 5 := by
  rw [integral_complex_log_one_add_I_mul_pow_four_div_one_add_sq, tauCeti_polylog_five_two]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Exact complex evaluation
$\int_0^\infty \frac{\ln^4(1 + ix)}{x(1 + x^2)}\,dx = 24\zeta(5) - 12\,\mathrm{Li}_5(2)$
(`main.tex:309`). -/
theorem integral_complex_log_one_add_I_mul_pow_four_div_mul_one_add_sq :
    ∫ x in Set.Ioi (0 : ℝ),
      (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / ((x : ℂ) * (1 + (x : ℂ) ^ 2)) =
      24 * riemannZeta 5 - 12 * TauCeti.Polylog.polylog 5 2 := by
  have ha1 := (tendsto_polylogAntideriv_nhdsGT_zero (le_rfl : (1 : ℝ) ≤ 1)).neg
  have ha2 := (tendsto_polylogAntideriv_nhdsGT_zero (by norm_num : (1 : ℝ) ≤ 2)).const_mul
    (1 / 2 : ℂ)
  have hinf1 := (tendsto_polylogAntideriv_atTop zero_lt_one).neg
  have hinf2 := (tendsto_polylogAntideriv_atTop (by norm_num : (0 : ℝ) < 2)).const_mul (1 / 2 : ℂ)
  rw [neg_zero] at hinf1
  rw [mul_zero] at hinf2
  have hinf : Tendsto (fun x : ℝ ↦ -polylogAntideriv 1 x + (1 / 2 : ℂ) * polylogAntideriv 2 x)
      atTop (𝓝 0) := by simpa only [add_zero] using hinf1.add hinf2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT (ha1.add ha2)
    (fun _ hx ↦ hasDerivAt_antideriv_eq_2_12 hx) integrableOn_eq_2_12 hinf]
  have hz5 : TauCeti.Polylog.polylog 5 1 = riemannZeta 5 := by
    simpa using tauCeti_polylog_nat_add_two_one 3
  norm_num; rw [hz5]; ring

/-- Real-part evaluation (`\label{2.x8}`, `main.tex:312`):
$$\Re\left\{\int_0^\infty \frac{\ln^4(1 + ix)}{x(1 + x^2)}\,dx\right\} =
  24\zeta(5) - 12\,\mathrm{Li}_5\!\left(\frac{1}{2}\right) - 24\ln(2)\zeta(4) -
  4\ln^3(2)\zeta(2) + \frac{1}{10}\ln^5(2).$$ -/
theorem eq_2_12 :
    (∫ x in Set.Ioi (0 : ℝ),
      (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / ((x : ℂ) * (1 + (x : ℂ) ^ 2))).re =
      24 * (riemannZeta 5).re - 12 * MultipleZeta.polylog 5 (1 / 2) -
        24 * Real.log 2 * (riemannZeta 4).re - 4 * (Real.log 2) ^ 3 * (riemannZeta 2).re +
        1 / 10 * (Real.log 2) ^ 5 := by
  rw [integral_complex_log_one_add_I_mul_pow_four_div_mul_one_add_sq, tauCeti_polylog_five_two]
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, sub_self]
  ring

end Papers.arxiv_2510_15008
