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

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2510_15008.CubicLogTrigIntegrals
import Papers.arxiv_2510_15008.FourierLogTrig
import Papers.arxiv_2510_15008.LowerWeightAndCotangent

/-!
# Real Logarithmic-Trigonometric Reductions for Lemma 7

This module formalizes the real algebraic, integrability, substitution, and polygamma/moment
reductions used in Lemma 7 of Jorge Antonio González Layja, *Evaluating Six
Apéry-like Series of Weight $5$*, `arXiv:2510.15008v1`, under standard Lean axioms on canonical
shared carriers (`Real.cot`, `Real.sin`, `Real.cos`, `Real.arctan`, `Real.log`, `Complex.log`,
`Real.polygamma`, and `riemannZeta`).

## Main declarations

- `Papers.arxiv_2510_15008.im_log_one_add_I_mul_pow_four`: imaginary part expansion of
  $\ln^4(1 + ix)$ for $x \in \mathbb{R}$.
- `Papers.arxiv_2510_15008.intervalIntegrable_lemma7_i`,
  `Papers.arxiv_2510_15008.integrableOn_eq_2_8`, `Papers.arxiv_2510_15008.eq_2_8`:
  integrability and $\arctan$-substitution reduction of
  $\int_0^{\pi/2} x^2 \cot(x) \ln^2(\cos x)\,dx$.
- `Papers.arxiv_2510_15008.integrableOn_eq_2_10`, `Papers.arxiv_2510_15008.eq_2_10`:
  integrability and evaluation of
  $\int_0^\infty \frac{\ln^4(1 + x^2)}{x(1 + x^2)}\,dx = 12\zeta(5)$ via
  $u = (1 + x^2)^{-1}$ and `real_polygamma_eq_neg_integral_unitInterval`.
- `Papers.arxiv_2510_15008.integrableOn_eq_2_11`, `Papers.arxiv_2510_15008.eq_2_11`:
  integrability and evaluation of
  $\int_0^\infty \frac{\arctan^4(x)}{x(1 + x^2)}\,dx$ via $x \mapsto \arctan x$, integration by
  parts, and `lemma3_vii`.
- `Papers.arxiv_2510_15008.intervalIntegrable_lemma7_ii`,
  `Papers.arxiv_2510_15008.integrableOn_eq_2_13`, `Papers.arxiv_2510_15008.eq_2_13`,
  `Papers.arxiv_2510_15008.eq_2_15`,
  `Papers.arxiv_2510_15008.integrableOn_eq_2_16`, `Papers.arxiv_2510_15008.eq_2_16`:
  integrability and reductions for
  $\int_0^{\pi/2} x \ln^3(\sin x)\,dx$.

## Source correspondence

- `main.tex` (`arXiv:2510.15008v1`), Section 2, Lemma 7
  (`\label{lma7}`, `main.tex:269-343`):
  - Equation `(2.8)` (`\label{2.x4}`, `main.tex:279`): `intervalIntegrable_lemma7_i`,
    `integrableOn_eq_2_8`, `eq_2_8`
  - Equation `(2.10)` (`\label{2.x6}`, `main.tex:292`): `integrableOn_eq_2_10`, `eq_2_10`
  - Equation `(2.11)` (`\label{2.x7}`, `main.tex:299`): `integrableOn_eq_2_11`, `eq_2_11`
  - Equation `(2.13)` (`\label{2.x9}`, `main.tex:321`): `intervalIntegrable_lemma7_ii`,
    `integrableOn_eq_2_13`, `eq_2_13`
  - Imaginary-part identity (`main.tex:325`): `im_log_one_add_I_mul_pow_four`
  - Equation `(2.15)` (`\label{2.x11}`, `main.tex:334`): `eq_2_15`
  - Equation `(2.16)` (`\label{2.x12}`, `main.tex:341`): `integrableOn_eq_2_16`, `eq_2_16`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15008

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Change-of-Variable and Asymptotic Helpers -/

private lemma image_arctan_Ioi : Real.arctan '' Ioi (0 : ℝ) = Ioo (0 : ℝ) (Real.pi / 2) := by
  ext y; simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.arctan_pos.mpr hu, Real.arctan_lt_pi_div_two u⟩,
    fun ⟨hy0, hy1⟩ ↦ ⟨Real.tan y, Real.tan_pos_of_pos_of_lt_pi_div_two hy0 hy1,
      Real.arctan_tan (by linarith [Real.pi_pos]) hy1⟩⟩

private lemma image_inv_one_add_sq_Ioi :
    (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext u; simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hgt : 1 < 1 + x ^ 2 := by nlinarith [sq_pos_of_pos hx]
    exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hgt⟩
  · rintro ⟨hu0, hu1⟩
    have hsub : 0 < u⁻¹ - 1 := sub_pos.mpr (one_lt_inv₀ hu0 |>.mpr hu1)
    refine ⟨Real.sqrt (u⁻¹ - 1), Real.sqrt_pos.mpr hsub, ?_⟩
    rw [Real.sq_sqrt hsub.le, add_sub_cancel, inv_inv]

private lemma injOn_inv_one_add_sq_Ioi :
    InjOn (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hsq : x ^ 2 = y ^ 2 := by linarith [inv_inj.mp hxy]
  nlinarith [hx.out, hy.out]

private lemma hasDerivWithinAt_inv_one_add_sq_Ioi :
    ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (-2 * x / (1 + x ^ 2) ^ 2)
        (Ioi (0 : ℝ)) x := fun x _ ↦
  (((hasDerivAt_pow 2 x).const_add 1).inv (by positivity : 1 + x ^ 2 ≠ 0)).congr_deriv
    (by push_cast; ring) |>.hasDerivWithinAt

private lemma tendsto_rpow_mul_log_pow_nhdsGT_zero {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ x ^ a * (Real.log x) ^ k) (𝓝[>] 0) (𝓝 0) := by
  have hbase :=
    (tendsto_log_mul_rpow_nhdsGT_zero (div_pos ha (by positivity : 0 < (k : ℝ)))).pow k
  rw [zero_pow (by omega)] at hbase
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx.le,
    div_mul_cancel₀ _ (by positivity), mul_comm]

private lemma tendsto_pow_mul_log_sin_nhdsGT_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun u : ℝ ↦ u ^ m * Real.log (Real.sin u)) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim1 : Tendsto (fun u : ℝ ↦ |Real.log (2 / Real.pi)| * u ^ m) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun u : ℝ ↦ |Real.log (2 / Real.pi)| * u ^ m) 0 := by fun_prop
    simpa [zero_pow (by omega : m ≠ 0)] using h0.continuousWithinAt.tendsto
  have hlim2 := tendsto_rpow_mul_log_pow_nhdsGT_zero (a := (m : ℝ)) (by positivity)
    (k := 1) le_rfl
  have hsum : Tendsto
      (fun u : ℝ ↦ |Real.log (2 / Real.pi)| * u ^ m + ‖u ^ (m : ℝ) * (Real.log u) ^ 1‖)
      (𝓝[>] 0) (𝓝 0) := by simpa only [norm_zero, add_zero] using hlim1.add hlim2.norm
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (0 : ℝ) 1 ∧ u ≤ Real.pi / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity : (0 : ℝ) < Real.pi / 2))]
      with u hu
    exact ⟨⟨hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩, (hu.2.trans_le (min_le_right _ _)).le⟩
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
    (hev.mono fun u ⟨hu_Ioo, hu_pi⟩ ↦ ?_) hsum
  have hs_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu_Ioo.1 (by linarith [Real.pi_pos])
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog_ge : Real.log (2 / Real.pi * u) ≤ Real.log (Real.sin u) :=
    Real.log_le_log (mul_pos (div_pos two_pos hpi_pos) hu_Ioo.1)
      (Real.mul_le_sin hu_Ioo.1.le hu_pi)
  have habs_log : |Real.log (Real.sin u)| ≤ |Real.log (2 / Real.pi)| + |Real.log u| := by
    rw [abs_of_nonpos (Real.log_nonpos hs_pos.le (Real.sin_le_one u))]
    rw [Real.log_mul (div_pos two_pos hpi_pos).ne' hu_Ioo.1.ne'] at hlog_ge
    linarith [neg_le_abs (Real.log (2 / Real.pi)), neg_le_abs (Real.log u)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hu_Ioo.1 m), Real.rpow_natCast, pow_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hu_Ioo.1 m)]
  nlinarith [pow_pos hu_Ioo.1 m]

private lemma intervalIntegrable_pow_mul_cos_div_sin {m : ℕ} (hm : 1 ≤ m) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ m * Real.cos u / Real.sin u)
      volume (0 : ℝ) (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
  refine (integrableOn_const (C := (Real.pi / 2) ^ m) (hs := measure_Ioo_lt_top.ne)).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2])
  have hc_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hu.1 (r + 1)), abs_of_pos hc_pos,
    abs_of_pos hs_pos]
  have hquot : u / Real.sin u ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hs_pos]
    have hs_lower := Real.mul_le_sin hu.1.le hu.2.le
    have hmul : Real.pi / 2 * (2 / Real.pi * u) = u := by field_simp [Real.pi_ne_zero]
    nlinarith
  have hpow_le : u ^ r ≤ (Real.pi / 2) ^ r := pow_le_pow_left₀ hu.1.le hu.2.le r
  have hmul1 : u ^ r * Real.cos u ≤ (Real.pi / 2) ^ r := by
    have hcos_le : Real.cos u ≤ 1 := Real.cos_le_one u
    calc u ^ r * Real.cos u
        ≤ u ^ r * 1 := mul_le_mul_of_nonneg_left hcos_le (pow_nonneg hu.1.le r)
      _ ≤ (Real.pi / 2) ^ r := by linarith
  have hpi2 : 0 ≤ (Real.pi / 2) ^ r := pow_nonneg (by positivity) r
  calc u ^ (r + 1) * Real.cos u / Real.sin u
      = (u ^ r * Real.cos u) * (u / Real.sin u) := by rw [pow_succ]; ring
    _ ≤ (Real.pi / 2) ^ r * (Real.pi / 2) :=
        mul_le_mul hmul1 hquot (div_nonneg hu.1.le hs_pos.le) hpi2
    _ = (Real.pi / 2) ^ (r + 1) := by rw [pow_succ]

private lemma integral_pow_mul_cos_div_sin {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in (0 : ℝ)..(Real.pi / 2), u ^ m * Real.cos u / Real.sin u =
      -(m : ℝ) * ∫ u in (0 : ℝ)..(Real.pi / 2), u ^ (m - 1) * Real.log (Real.sin u) := by
  let f : ℝ → ℝ := fun u ↦ u ^ m * Real.log (Real.sin u)
  let f' : ℝ → ℝ := fun u ↦
    (m : ℝ) * (u ^ (m - 1) * Real.log (Real.sin u)) + u ^ m * Real.cos u / Real.sin u
  have hd : ∀ u ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt f (f' u) u := fun u hu ↦ by
    have hs : Real.sin u ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])).ne'
    exact ((hasDerivAt_pow m u).mul
      (((Real.hasDerivAt_sin u).log hs).congr_deriv rfl)).congr_deriv (by dsimp [f']; ring)
  have hint1 := (intervalIntegrable_pow_mul_log_sin (m - 1)).const_mul (m : ℝ)
  have hint2 := intervalIntegrable_pow_mul_cos_div_sin hm
  have hb : Tendsto f (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have hcont : ContinuousAt f (Real.pi / 2) := (continuousAt_id.pow m).mul
      ((Real.continuousAt_log (by rw [Real.sin_pi_div_two]; exact one_ne_zero)).comp
        Real.continuous_sin.continuousAt)
    exact (show f (Real.pi / 2) = 0 by simp [f]) ▸ hcont.continuousWithinAt.tendsto
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by positivity : (0 : ℝ) < Real.pi / 2) hd (hint1.add hint2)
    (tendsto_pow_mul_log_sin_nhdsGT_zero hm) hb
  dsimp [f'] at hibp
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    sub_zero] at hibp
  linarith

/-! ### Imaginary Part of $\ln^4(1 + ix)$ -/

/-- Imaginary part of the fourth power of $\ln(1 + ix)$ for $x \in \mathbb{R}$:
$$\Im\{\ln^4(1 + ix)\}
  = \frac{1}{2}\arctan(x)\ln^3(1 + x^2) - 2\arctan^3(x)\ln(1 + x^2).$$ -/
theorem im_log_one_add_I_mul_pow_four (x : ℝ) :
    ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).im =
      1 / 2 * Real.arctan x * (Real.log (1 + x ^ 2)) ^ 3 -
        2 * (Real.arctan x) ^ 3 * Real.log (1 + x ^ 2) := by
  rw [log_one_add_I_mul_ofReal x]
  set a : ℝ := 1 / 2 * Real.log (1 + x ^ 2)
  set b : ℝ := Real.arctan x
  have hexp : (((a : ℂ) + Complex.I * (b : ℂ)) ^ 4) =
      ((a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 : ℝ) : ℂ) +
        Complex.I * ((4 * a ^ 3 * b - 4 * a * b ^ 3 : ℝ) : ℂ) := by
    push_cast
    calc ((a : ℂ) + Complex.I * (b : ℂ)) ^ 4
        = (a : ℂ) ^ 4 + 4 * (a : ℂ) ^ 3 * (b : ℂ) * Complex.I +
            6 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * Complex.I ^ 2 +
            4 * (a : ℂ) * (b : ℂ) ^ 3 * (Complex.I ^ 2 * Complex.I) +
            (b : ℂ) ^ 4 * (Complex.I ^ 2) ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hexp]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_re, zero_add]
  dsimp [a, b]; ring

/-! ### Reductions for Lemma 7 `(i)`: Equations `(2.8)`, `(2.10)`, and `(2.11)` -/

/-- Interval integrability of $x^2 \cot(x) \ln^2(\cos x)$ on $[0, \pi / 2]$. -/
theorem intervalIntegrable_lemma7_i :
    IntervalIntegrable (fun x : ℝ ↦ x ^ 2 * Real.cot x * (Real.log (Real.cos x)) ^ 2)
      MeasureTheory.volume (0 : ℝ) (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
  have h4 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
    intervalIntegrable_lemma4_iv
  have hmeas : Measurable (fun x : ℝ ↦ x ^ 2 * Real.cot x * (Real.log (Real.cos x)) ^ 2) := by
    simp_rw [Real.cot_eq_cos_div_sin]
    fun_prop
  refine (h4.norm.const_mul ((Real.pi / 2) ^ 2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [mul_assoc, norm_mul, Real.norm_of_nonneg (sq_nonneg x)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le 2) (norm_nonneg _)

private lemma cot_sq_log_cos_sq_arctan_pullback {x : ℝ} (hx : 0 < x) :
    |1 / (1 + x ^ 2)| •
        ((Real.arctan x) ^ 2 * Real.cot (Real.arctan x) *
          (Real.log (Real.cos (Real.arctan x))) ^ 2) =
      1 / 4 * ((Real.arctan x) ^ 2 * (Real.log (1 + x ^ 2)) ^ 2 / (x * (1 + x ^ 2))) := by
  have h1x2 : 0 < 1 + x ^ 2 := by positivity
  have hsx : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1x2).ne'
  rw [abs_of_pos (by positivity), smul_eq_mul, Real.cot_eq_cos_div_sin, Real.cos_arctan,
    Real.sin_arctan, show (1 : ℝ) / Real.sqrt (1 + x ^ 2) = (Real.sqrt (1 + x ^ 2))⁻¹ from
      one_div _, Real.log_inv, Real.log_sqrt h1x2.le]
  field_simp [hx.ne', hsx, h1x2.ne']
  ring

/-- Improper integrability of $\frac{\arctan^2(x)\ln^2(1 + x^2)}{x(1 + x^2)}$ on $(0, \infty)$. -/
theorem integrableOn_eq_2_8 :
    IntegrableOn
      (fun x : ℝ ↦ (Real.arctan x) ^ 2 * (Real.log (1 + x ^ 2)) ^ 2 / (x * (1 + x ^ 2)))
      (Set.Ioi (0 : ℝ)) := by
  have h7 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
    intervalIntegrable_lemma7_i
  rw [← image_arctan_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn] at h7
  refine IntegrableOn.congr_fun (h7.const_mul 4) (fun x hx ↦ ?_) measurableSet_Ioi
  rw [cot_sq_log_cos_sq_arctan_pullback hx]; ring

/-- Substitution identity transforming
$\int_0^{\pi/2} x^2 \cot(x)\ln^2(\cos x)\,dx$ via $x \mapsto \arctan x$:
$$\int_0^{\pi/2} x^2 \cot(x)\ln^2(\cos x)\,dx
  = \frac{1}{4}\int_0^\infty \frac{\arctan^2(x)\ln^2(1 + x^2)}{x(1 + x^2)}\,dx.$$ -/
theorem eq_2_8 :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 2 * Real.cot x * (Real.log (Real.cos x)) ^ 2 =
      1 / 4 * ∫ x in Set.Ioi (0 : ℝ),
        (Real.arctan x) ^ 2 * (Real.log (1 + x ^ 2)) ^ 2 / (x * (1 + x ^ 2)) := by
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    ← image_arctan_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ cot_sq_log_cos_sq_arctan_pullback hx

private lemma log_pow_four_div_one_sub_inv_one_add_sq_pullback {x : ℝ} (hx : 0 < x) :
    |-2 * x / (1 + x ^ 2) ^ 2| •
        ((Real.log ((1 + x ^ 2)⁻¹)) ^ 4 / (1 - (1 + x ^ 2)⁻¹)) =
      2 * ((Real.log (1 + x ^ 2)) ^ 4 / (x * (1 + x ^ 2))) := by
  have h1x2 : 0 < 1 + x ^ 2 := by positivity
  have hneg : -2 * x / (1 + x ^ 2) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos h1x2)
  have hsub : 1 - (1 + x ^ 2)⁻¹ = x ^ 2 / (1 + x ^ 2) := by
    field_simp [h1x2.ne']; ring
  rw [abs_of_neg hneg, smul_eq_mul, Real.log_inv, hsub,
    show (-Real.log (1 + x ^ 2)) ^ 4 = (Real.log (1 + x ^ 2)) ^ 4 by ring]
  field_simp [hx.ne', h1x2.ne']

/-- Improper integrability of $\frac{\ln^4(1 + x^2)}{x(1 + x^2)}$ on $(0, \infty)$. -/
theorem integrableOn_eq_2_10 :
    IntegrableOn (fun x : ℝ ↦ (Real.log (1 + x ^ 2)) ^ 4 / (x * (1 + x ^ 2)))
      (Set.Ioi (0 : ℝ)) := by
  have hunit : IntegrableOn (fun u : ℝ ↦ (Real.log u) ^ 4 / (1 - u)) (Ioo (0 : ℝ) 1) :=
    IntegrableOn.congr_fun
      (integrableOn_real_polygamma_unitInterval (m := 4) (by norm_num) (z := 1) zero_lt_one)
      (fun _ _ ↦ by rw [sub_self, Real.rpow_zero, one_mul]) measurableSet_Ioo
  rw [← image_inv_one_add_sq_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hasDerivWithinAt_inv_one_add_sq_Ioi injOn_inv_one_add_sq_Ioi] at hunit
  refine IntegrableOn.congr_fun (hunit.const_mul (1 / 2)) (fun x hx ↦ ?_) measurableSet_Ioi
  rw [log_pow_four_div_one_sub_inv_one_add_sq_pullback hx]; ring

/-- Closed-form evaluation:
$$\int_0^\infty \frac{\ln^4(1 + x^2)}{x(1 + x^2)}\,dx = 12\zeta(5).$$ -/
theorem eq_2_10 :
    ∫ x in Set.Ioi (0 : ℝ), (Real.log (1 + x ^ 2)) ^ 4 / (x * (1 + x ^ 2)) =
      12 * (riemannZeta 5).re := by
  have hsub : ∫ u in (0 : ℝ)..1, (Real.log u) ^ 4 / (1 - u) =
      2 * ∫ x in Set.Ioi (0 : ℝ), (Real.log (1 + x ^ 2)) ^ 4 / (x * (1 + x ^ 2)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← image_inv_one_add_sq_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hasDerivWithinAt_inv_one_add_sq_Ioi injOn_inv_one_add_sq_Ioi, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi
      fun x hx ↦ log_pow_four_div_one_sub_inv_one_add_sq_pullback hx
  have hpg1 := real_polygamma_eq_neg_integral_unitInterval (m := 4) (by norm_num) (z := 1)
    zero_lt_one
  simp only [sub_self, Real.rpow_zero, one_mul] at hpg1
  have hpg2 := real_polygamma_nat_add_one (m := 4) (by norm_num) 0
  rw [Nat.cast_zero, zero_add, Harmonic.genHarmonic_zero_left, sub_zero] at hpg2
  norm_num [Nat.factorial] at hpg2
  linarith

private lemma pow_four_mul_cos_div_sin_arctan_pullback {x : ℝ} (hx : 0 < x) :
    |1 / (1 + x ^ 2)| •
        ((Real.arctan x) ^ 4 * Real.cos (Real.arctan x) / Real.sin (Real.arctan x)) =
      (Real.arctan x) ^ 4 / (x * (1 + x ^ 2)) := by
  have hsx : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1x2 : 1 + x ^ 2 ≠ 0 := by positivity
  rw [abs_of_pos (by positivity), smul_eq_mul, Real.cos_arctan, Real.sin_arctan]
  field_simp [hx.ne', hsx, h1x2]

/-- Improper integrability of $\frac{\arctan^4(x)}{x(1 + x^2)}$ on $(0, \infty)$. -/
theorem integrableOn_eq_2_11 :
    IntegrableOn (fun x : ℝ ↦ (Real.arctan x) ^ 4 / (x * (1 + x ^ 2))) (Set.Ioi (0 : ℝ)) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
    (intervalIntegrable_pow_mul_cos_div_sin (m := 4) (by norm_num))
  rw [← image_arctan_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn] at h
  exact IntegrableOn.congr_fun h (fun x hx ↦ pow_four_mul_cos_div_sin_arctan_pullback hx)
    measurableSet_Ioi

/-- Closed-form evaluation:
$$\int_0^\infty \frac{\arctan^4(x)}{x(1 + x^2)}\,dx
  = \frac{93}{32}\zeta(5) - \frac{27}{8}\zeta(2)\zeta(3) + \frac{45}{8}\ln(2)\zeta(4).$$ -/
theorem eq_2_11 :
    ∫ x in Set.Ioi (0 : ℝ), (Real.arctan x) ^ 4 / (x * (1 + x ^ 2)) =
      93 / 32 * (riemannZeta 5).re - 27 / 8 * (riemannZeta 2).re * (riemannZeta 3).re +
        45 / 8 * Real.log 2 * (riemannZeta 4).re := by
  have hsub : ∫ x in Set.Ioi (0 : ℝ), (Real.arctan x) ^ 4 / (x * (1 + x ^ 2)) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), u ^ 4 * Real.cos u / Real.sin u := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← image_arctan_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn]
    exact (setIntegral_congr_fun measurableSet_Ioi
      fun x hx ↦ pow_four_mul_cos_div_sin_arctan_pullback hx).symm
  rw [hsub, integral_pow_mul_cos_div_sin (m := 4) (by norm_num),
    show (4 - 1 : ℕ) = 3 from rfl, Nat.cast_ofNat, lemma3_vii]
  ring

/-! ### Reductions for Lemma 7 `(ii)`: Equations `(2.13)`, `(2.15)`, and `(2.16)` -/

/-- Interval integrability of $x \ln^3(\sin x)$ on $[0, \pi / 2]$. -/
theorem intervalIntegrable_lemma7_ii :
    IntervalIntegrable (fun x : ℝ ↦ x * (Real.log (Real.sin x)) ^ 3)
      MeasureTheory.volume (0 : ℝ) (Real.pi / 2) :=
  intervalIntegrable_log_sin_cube.continuousOn_mul continuousOn_id

private lemma intervalIntegrable_log_cos_cube :
    IntervalIntegrable (fun x : ℝ ↦ (Real.log (Real.cos x)) ^ 3)
      volume (0 : ℝ) (Real.pi / 2) := by
  have h := intervalIntegrable_log_sin_cube.comp_sub_left (Real.pi / 2)
  rw [sub_zero, sub_self] at h
  exact h.symm.congr fun x _ ↦ by rw [Real.sin_pi_div_two_sub]

private lemma intervalIntegrable_mul_log_cos_cube :
    IntervalIntegrable (fun x : ℝ ↦ x * (Real.log (Real.cos x)) ^ 3)
      volume (0 : ℝ) (Real.pi / 2) := by
  simpa only [id_eq] using intervalIntegrable_log_cos_cube.continuousOn_mul continuousOn_id

private lemma mul_log_cos_cube_arctan_pullback {x : ℝ} (_hx : 0 < x) :
    |1 / (1 + x ^ 2)| • (Real.arctan x * (Real.log (Real.cos (Real.arctan x))) ^ 3) =
      -(1 / 8) * (Real.arctan x * (Real.log (1 + x ^ 2)) ^ 3 / (1 + x ^ 2)) := by
  have h1x2 : 0 < 1 + x ^ 2 := by positivity
  rw [abs_of_pos (by positivity), smul_eq_mul, Real.cos_arctan,
    show (1 : ℝ) / Real.sqrt (1 + x ^ 2) = (Real.sqrt (1 + x ^ 2))⁻¹ from one_div _,
    Real.log_inv, Real.log_sqrt h1x2.le]
  ring

/-- Improper integrability of $\frac{\arctan(x)\ln^3(1 + x^2)}{1 + x^2}$ on $(0, \infty)$. -/
theorem integrableOn_eq_2_13 :
    IntegrableOn
      (fun x : ℝ ↦ Real.arctan x * (Real.log (1 + x ^ 2)) ^ 3 / (1 + x ^ 2))
      (Set.Ioi (0 : ℝ)) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
    intervalIntegrable_mul_log_cos_cube
  rw [← image_arctan_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn] at h
  refine IntegrableOn.congr_fun (h.const_mul (-8)) (fun x hx ↦ ?_) measurableSet_Ioi
  rw [mul_log_cos_cube_arctan_pullback hx]; ring

/-- Reduction identity for $\int_0^{\pi/2} x \ln^3(\sin x)\,dx$:
$$\int_0^{\pi/2} x \ln^3(\sin x)\,dx
  = \frac{\pi}{2}\int_0^{\pi/2} \ln^3(\sin x)\,dx
    + \frac{1}{8}\int_0^\infty \frac{\arctan(x)\ln^3(1 + x^2)}{1 + x^2}\,dx.$$ -/
theorem eq_2_13 :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 3 =
      Real.pi / 2 * (∫ x in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin x)) ^ 3) +
        1 / 8 * ∫ x in Set.Ioi (0 : ℝ),
          Real.arctan x * (Real.log (1 + x ^ 2)) ^ 3 / (1 + x ^ 2) := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ ↦ x * (Real.log (Real.sin x)) ^ 3) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
  rw [sub_self, sub_zero] at hcomp
  have h1 := intervalIntegrable_log_cos_cube.const_mul (Real.pi / 2)
  have h2 := intervalIntegrable_mul_log_cos_cube
  have hsplit : ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 3 =
      Real.pi / 2 * (∫ x in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.cos x)) ^ 3) -
        ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.cos x)) ^ 3 := by
    rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [Real.sin_pi_div_two_sub]; ring
  have hcos_sin : ∫ x in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.cos x)) ^ 3 =
      ∫ x in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin x)) ^ 3 := by
    have hs := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ (Real.log (Real.sin x)) ^ 3) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    rw [sub_self, sub_zero] at hs
    rw [← hs]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [Real.sin_pi_div_two_sub]
  have hcos_arctan : ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.cos x)) ^ 3 =
      -(1 / 8) * ∫ x in Set.Ioi (0 : ℝ),
        Real.arctan x * (Real.log (1 + x ^ 2)) ^ 3 / (1 + x ^ 2) := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← image_arctan_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ mul_log_cos_cube_arctan_pullback hx
  rw [hsplit, hcos_sin, hcos_arctan]; ring

/-- Closed-form evaluation:
$$\frac{\pi}{2}\int_0^{\pi/2} \ln^3(\sin x)\,dx
  = -\frac{9}{4}\zeta(2)\zeta(3) - \frac{45}{8}\ln(2)\zeta(4) - \frac{3}{2}\ln^3(2)\zeta(2).$$ -/
theorem eq_2_15 :
    Real.pi / 2 * (∫ x in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin x)) ^ 3) =
      -9 / 4 * (riemannZeta 2).re * (riemannZeta 3).re -
        45 / 8 * Real.log 2 * (riemannZeta 4).re -
        3 / 2 * (Real.log 2) ^ 3 * (riemannZeta 2).re := by
  have hpi2 : Real.pi ^ 2 = 6 * (riemannZeta 2).re := by linarith [Harmonic.riemannZeta_two_re]
  have hpi4 : Real.pi ^ 4 = 90 * (riemannZeta 4).re := by linarith [Harmonic.riemannZeta_four_re]
  have hexp :
      Real.pi / 2 * (-3 * Real.pi / 4 * (riemannZeta 3).re - Real.pi ^ 3 / 8 * Real.log 2 -
          Real.pi / 2 * (Real.log 2) ^ 3) =
        -(3 / 8) * Real.pi ^ 2 * (riemannZeta 3).re - 1 / 16 * Real.pi ^ 4 * Real.log 2 -
          1 / 4 * Real.pi ^ 2 * (Real.log 2) ^ 3 := by ring
  rw [lemma5_i, hexp, hpi2, hpi4]
  ring

private lemma cube_mul_log_cos_arctan_pullback {x : ℝ} (_hx : 0 < x) :
    |1 / (1 + x ^ 2)| • ((Real.arctan x) ^ 3 * Real.log (Real.cos (Real.arctan x))) =
      -(1 / 2) * ((Real.arctan x) ^ 3 * Real.log (1 + x ^ 2) / (1 + x ^ 2)) := by
  have h1x2 : 0 < 1 + x ^ 2 := by positivity
  rw [abs_of_pos (by positivity), smul_eq_mul, Real.cos_arctan,
    show (1 : ℝ) / Real.sqrt (1 + x ^ 2) = (Real.sqrt (1 + x ^ 2))⁻¹ from one_div _,
    Real.log_inv, Real.log_sqrt h1x2.le]
  ring

/-- Improper integrability of $\frac{\arctan^3(x)\ln(1 + x^2)}{1 + x^2}$ on $(0, \infty)$. -/
theorem integrableOn_eq_2_16 :
    IntegrableOn
      (fun x : ℝ ↦ (Real.arctan x) ^ 3 * Real.log (1 + x ^ 2) / (1 + x ^ 2))
      (Set.Ioi (0 : ℝ)) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
    (intervalIntegrable_pow_mul_log_cos 3)
  rw [← image_arctan_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn] at h
  refine IntegrableOn.congr_fun (h.const_mul (-2)) (fun x hx ↦ ?_) measurableSet_Ioi
  rw [cube_mul_log_cos_arctan_pullback hx]; ring

/-- Closed-form evaluation:
$$\int_0^\infty \frac{\arctan^3(x)\ln(1 + x^2)}{1 + x^2}\,dx
  = -\frac{93}{64}\zeta(5) + \frac{9}{4}\zeta(2)\zeta(3) + \frac{45}{16}\ln(2)\zeta(4).$$ -/
theorem eq_2_16 :
    ∫ x in Set.Ioi (0 : ℝ), (Real.arctan x) ^ 3 * Real.log (1 + x ^ 2) / (1 + x ^ 2) =
      -93 / 64 * (riemannZeta 5).re + 9 / 4 * (riemannZeta 2).re * (riemannZeta 3).re +
        45 / 16 * Real.log 2 * (riemannZeta 4).re := by
  have hsub : ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 3 * Real.log (Real.cos x) =
      -(1 / 2) * ∫ x in Set.Ioi (0 : ℝ),
        (Real.arctan x) ^ 3 * Real.log (1 + x ^ 2) / (1 + x ^ 2) := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← image_arctan_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ cube_mul_log_cos_arctan_pullback hx
  rw [lemma3_viii] at hsub
  linarith

end Papers.arxiv_2510_15008
