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

import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

import Papers.arxiv_2510_15008.CubicLogTrigIntegrals
import Papers.arxiv_2510_15008.FourierLogTrig
import Papers.arxiv_2510_15008.GeneratingAndLogMoments

/-!
# Lower-Weight Apéry-Like Series and Cotangent-Cosecant Logarithmic Integrals

This module formalizes Lemma 4 and Lemma 6 (`\label{lma6}`, together with
Equations `(2.2)`–`(2.7)`) of Jorge Antonio González Layja, *Evaluating Six Apéry-like Series of
Weight $5$*, `arXiv:2510.15008v1`, under standard Lean axioms on canonical shared carriers
(`Nat.centralBinom`, `harmonic`, `riemannZeta`, `Real.cot`, `Real.sin`, `Real.cos`, `Real.log`,
`Real.arctan`, `Complex.log`, and `Complex.I`).

## Main declarations

- `Papers.arxiv_2510_15008.summable_lemma4_i`, `Papers.arxiv_2510_15008.lemma4_i`,
  `Papers.arxiv_2510_15008.summable_lemma4_ii`, `Papers.arxiv_2510_15008.lemma4_ii`,
  `Papers.arxiv_2510_15008.summable_lemma4_iii`, `Papers.arxiv_2510_15008.lemma4_iii`:
  unconditional summability and closed-form evaluations of the weight-$2$ and weight-$3$
  Apéry-like central-binomial series.
- `Papers.arxiv_2510_15008.intervalIntegrable_lemma4_iv`,
  `Papers.arxiv_2510_15008.lemma4_iv`: interval integrability and evaluation of
  $\int_0^{\pi/2} \cot(x)\ln^2(\cos x)\,dx = \frac{1}{4}\zeta(3)$.
- `Papers.arxiv_2510_15008.integrableOn_arctan_sq_mul_log_one_add_sq_div_sq`,
  `Papers.arxiv_2510_15008.integrableOn_log_one_add_sq_pow_four_div_sq`,
  `Papers.arxiv_2510_15008.integrableOn_arctan_pow_four_div_sq`,
  `Papers.arxiv_2510_15008.integrableOn_complex_log_one_add_I_mul_pow_four_div_sq`:
  improper integrability on $(0, \infty)$ of the four rational-logarithmic-arctangent kernels.
- `Papers.arxiv_2510_15008.eq_2_2`, `Papers.arxiv_2510_15008.eq_2_3`,
  `Papers.arxiv_2510_15008.eq_2_4`, `Papers.arxiv_2510_15008.eq_2_5`,
  `Papers.arxiv_2510_15008.eq_2_6`,
  `Papers.arxiv_2510_15008.integral_complex_log_one_add_I_mul_pow_four_div_sq`,
  `Papers.arxiv_2510_15008.eq_2_7`: half-line arctangent-logarithm reductions and closed-form
  evaluations.
- `Papers.arxiv_2510_15008.intervalIntegrable_lemma6_i`, `Papers.arxiv_2510_15008.lemma6_i`,
  `Papers.arxiv_2510_15008.intervalIntegrable_lemma6_ii`, `Papers.arxiv_2510_15008.lemma6_ii`:
  interval integrability and closed forms of $\int_0^{\pi/2} x^2 \csc^2(x)\ln^2(\cos x)\,dx$ and
  $\int_0^{\pi/2} x \cot(x)\ln^2(\cos x)\,dx$.

## Source correspondence

- `main.tex` (`arXiv:2510.15008v1`), Section 2:
  - Lemma 4 `(i)` (`\label{lma4}`, `main.tex:145,151`): `summable_lemma4_i`, `lemma4_i`
  - Lemma 4 `(ii)` (`\label{lma4}`, `main.tex:146,153-157`): `summable_lemma4_ii`, `lemma4_ii`
  - Lemma 4 `(iii)` (`\label{lma4}`, `main.tex:147,159-163`): `summable_lemma4_iii`, `lemma4_iii`
  - Lemma 4 `(iv)` (`\label{lma4}`, `main.tex:148,165-167`): `intervalIntegrable_lemma4_iv`,
    `lemma4_iv`
  - Equation `(2.2)` (`\label{2.x14}`, `main.tex:222-226`):
    `integrableOn_arctan_sq_mul_log_one_add_sq_div_sq`, `eq_2_2`
  - Equation `(2.3)` (`\label{2.x15}`, `main.tex:227-231`): `eq_2_3`
  - Equation `(2.4)` (`\label{2.x16}`, `main.tex:232-237`):
    `integrableOn_log_one_add_sq_pow_four_div_sq`, `integrableOn_arctan_pow_four_div_sq`,
    `integrableOn_complex_log_one_add_I_mul_pow_four_div_sq`, `eq_2_4`
  - Equation `(2.5)` (`\label{2.x17}`, `main.tex:238-244`): `eq_2_5`
  - Equation `(2.6)` (`\label{2.x18}`, `main.tex:245-251`): `eq_2_6`
  - Equation `(2.7)` (`\label{2.x19}`, `main.tex:252-260`):
    `integral_complex_log_one_add_I_mul_pow_four_div_sq`, `eq_2_7`
  - Lemma 6 `(i)` (`\label{lma6}`, `main.tex:218,222-261`): `intervalIntegrable_lemma6_i`,
    `lemma6_i`
  - Lemma 6 `(ii)` (`\label{lma6}`, `main.tex:219,263-266`): `intervalIntegrable_lemma6_ii`,
    `lemma6_ii`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15008

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Change-of-Variable and Asymptotic Helpers -/

private lemma image_sin_Ioo : Real.sin '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
  ext y; simp only [mem_image, mem_Ioo]
  refine ⟨?_, fun ⟨hy0, hy1⟩ ↦ ⟨Real.arcsin y,
    ⟨Real.arcsin_pos.mpr hy0, Real.arcsin_lt_pi_div_two.mpr hy1⟩,
    Real.sin_arcsin (by linarith) hy1.le⟩⟩
  rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos]), ?_⟩
  rw [← Real.sin_pi_div_two]
  exact Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos], hu1.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hu1

private lemma injOn_sin_Ioo : InjOn Real.sin (Ioo (0 : ℝ) (Real.pi / 2)) :=
  fun _ hx _ hy hxy ↦ Real.strictMonoOn_sin.injOn
    ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩ ⟨by linarith [hy.1, Real.pi_pos], hy.2.le⟩ hxy

private lemma image_sq_Ioo : (fun y : ℝ ↦ y ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  ext x; simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨y, ⟨hy0, hy1⟩, h⟩ ↦ h ▸ ⟨sq_pos_of_pos hy0, by nlinarith⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  have hs1 : Real.sqrt x < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hx0.le hx1
  exact ⟨Real.sqrt x, ⟨Real.sqrt_pos.mpr hx0, hs1⟩, Real.sq_sqrt hx0.le⟩

private lemma injOn_sq_Ioo : InjOn (fun y : ℝ ↦ y ^ 2) (Ioo (0 : ℝ) 1) :=
  fun x hx y hy hxy ↦ by nlinarith [hx.1, hy.1, show x ^ 2 = y ^ 2 from hxy]

private lemma image_cos_sq_Ioo :
    (fun x : ℝ ↦ (Real.cos x) ^ 2) '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
  ext t; simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    have hc0 : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx1⟩
    have hc1 : Real.cos x < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos
      ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx0.le, by linarith [Real.pi_pos]⟩ hx0
    exact ⟨sq_pos_of_pos hc0, by nlinarith⟩
  · rintro ⟨ht0, ht1⟩
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hs1 : Real.sqrt t < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt ht0.le ht1
    exact ⟨Real.arccos (Real.sqrt t),
      ⟨Real.arccos_pos.mpr hs1, Real.arccos_lt_pi_div_two.mpr hs0⟩,
      by rw [Real.cos_arccos (by linarith) hs1.le, Real.sq_sqrt ht0.le]⟩

private lemma injOn_cos_sq_Ioo :
    InjOn (fun x : ℝ ↦ (Real.cos x) ^ 2) (Ioo (0 : ℝ) (Real.pi / 2)) := by
  intro x hx y hy hxy
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  exact Real.strictAntiOn_cos.injOn ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩
    ⟨hy.1.le, by linarith [hy.2, Real.pi_pos]⟩
    (by nlinarith [show (Real.cos x) ^ 2 = (Real.cos y) ^ 2 from hxy])

private lemma hasDerivWithinAt_cos_sq_Ioo :
    ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt (fun u : ℝ ↦ (Real.cos u) ^ 2) (-2 * Real.sin x * Real.cos x)
        (Ioo (0 : ℝ) (Real.pi / 2)) x :=
  fun x _ ↦ (((Real.hasDerivAt_cos x).pow 2).congr_deriv (by ring)).hasDerivWithinAt

private lemma image_arctan_Ioi : Real.arctan '' Ioi (0 : ℝ) = Ioo (0 : ℝ) (Real.pi / 2) := by
  ext y; simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.arctan_pos.mpr hu, Real.arctan_lt_pi_div_two u⟩,
    fun ⟨hy0, hy1⟩ ↦ ⟨Real.tan y, Real.tan_pos_of_pos_of_lt_pi_div_two hy0 hy1,
      Real.arctan_tan (by linarith [Real.pi_pos]) hy1⟩⟩

private lemma integral_Ioo_tsum_of_nonneg (F : ℕ → ℝ → ℝ)
    (hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo (0 : ℝ) 1))
    (hF_nn : ∀ (k : ℕ), ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ F k x)
    (hsum : Summable (fun k : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1, F k x)) :
    ∫ x in Ioo (0 : ℝ) 1, ∑' k : ℕ, F k x = ∑' k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x := by
  have hnorm : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, ‖F k x‖ = ∫ x in Ioo (0 : ℝ) 1, F k x :=
    fun k ↦ setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ Real.norm_of_nonneg (hF_nn k x hx)
  refine integral_tsum (fun k ↦ (hF_int k).aestronglyMeasurable) ?_
  have hterm : (fun k : ℕ ↦ ∫⁻ x in Ioo (0 : ℝ) 1, ‖F k x‖ₑ) =
      fun k : ℕ ↦ ENNReal.ofReal (∫ x in Ioo (0 : ℝ) 1, F k x) := by
    ext k; rw [← hnorm k]; exact (ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)).symm
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ setIntegral_nonneg measurableSet_Ioo (hF_nn k)) hsum]
  exact ENNReal.ofReal_ne_top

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

/-! ### Lower-Weight Apéry-Like Series and Cotangent Log-Square Integral -/

/-- Unconditional summability of $\sum_{k=1}^\infty \frac{4^k}{k^2 \binom{2k}{k}}$. -/
theorem summable_lemma4_i :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) :=
  (summable_aperyHarmonicTerm [] (fun _ hm ↦ False.elim (List.not_mem_nil hm))
    (by norm_num : 2 ≤ 2)).congr fun k ↦ by
      simp only [aperyHarmonicTerm_apply, List.map_nil, List.prod_nil, mul_one, Nat.cast_add,
        Nat.cast_one]

/-- Closed-form evaluation $\sum_{k=1}^\infty \frac{4^k}{k^2 \binom{2k}{k}} = 3\zeta(2)$. -/
theorem lemma4_i :
    (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      3 * (riemannZeta 2).re := by
  have h := lemma1_ii (x := (1 : ℝ)) (by norm_num)
  simp only [one_pow, mul_one, Real.arcsin_one] at h
  linarith [Harmonic.riemannZeta_two_re]

/-- Unconditional summability of $\sum_{k=1}^\infty \frac{4^k}{k^3 \binom{2k}{k}}$. -/
theorem summable_lemma4_ii :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) :=
  (summable_aperyHarmonicTerm [] (fun _ hm ↦ False.elim (List.not_mem_nil hm))
    (by norm_num : 2 ≤ 3)).congr fun k ↦ by
      simp only [aperyHarmonicTerm_apply, List.map_nil, List.prod_nil, mul_one, Nat.cast_add,
        Nat.cast_one]

/-- Closed-form evaluation
$\sum_{k=1}^\infty \frac{4^k}{k^3 \binom{2k}{k}} = -\frac{7}{2}\zeta(3) + 6\ln(2)\zeta(2)$. -/
theorem lemma4_ii :
    (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) =
      -7 / 2 * (riemannZeta 3).re + 6 * Real.log 2 * (riemannZeta 2).re := by
  let F : ℕ → ℝ → ℝ := fun k x ↦
    (4 : ℝ) ^ (k + 1) * x ^ (2 * k + 1) /
      (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo (0 : ℝ) 1) := fun k ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) 0 1)
  have hF_eval : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x =
      1 / 2 * ((4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) := fun k ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have heq : (∫ x in (0 : ℝ)..1, F k x) =
        ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) *
          ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [F]; ring
    rw [heq, integral_pow, one_pow, zero_pow (by omega), sub_zero,
      show ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
    field_simp [hk1, hcb]
  have hswap := integral_Ioo_tsum_of_nonneg F hF_int
    (fun k x hx ↦ by
      dsimp [F]
      have hcb : (0 : ℝ) < (Nat.centralBinom (k + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.centralBinom_pos (k + 1))
      have hx0 : 0 < x := hx.1
      positivity)
    (by simp_rw [hF_eval]; exact summable_lemma4_ii.mul_left (1 / 2))
  have htsum_pt : ∀ x ∈ Ioo (0 : ℝ) 1, (∑' k : ℕ, F k x) = 2 * (Real.arcsin x) ^ 2 / x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.1.ne'
    have h1 := lemma1_ii (x := x) (by rw [abs_of_pos hx.1]; exact hx.2.le)
    have hfac : (∑' k : ℕ, F k x) = (1 / x) *
        ∑' k : ℕ, (4 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1)) /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp [F]; rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; field_simp [hx_ne]
      ring
    rw [hfac, show (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1)) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
        2 * (Real.arcsin x) ^ 2 by linarith]
    ring
  have hstep1 : (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) =
      4 * ∫ x in Ioo (0 : ℝ) 1, (Real.arcsin x) ^ 2 / x := by
    have hlhs : 1 / 2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
          (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) =
        ∑' k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x := by simp_rw [hF_eval]; rw [tsum_mul_left]
    have hrhs : ∫ x in Ioo (0 : ℝ) 1, ∑' k : ℕ, F k x =
        2 * ∫ x in Ioo (0 : ℝ) 1, (Real.arcsin x) ^ 2 / x := by
      rw [setIntegral_congr_fun measurableSet_Ioo htsum_pt, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    linarith
  have hstep2 : ∫ x in Ioo (0 : ℝ) 1, (Real.arcsin x) ^ 2 / x =
      -2 * ∫ u in (0 : ℝ)..(Real.pi / 2), u * Real.log (Real.sin u) := by
    rw [← image_sin_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) injOn_sin_Ioo]
    have hcongr : ∫ u in Ioo (0 : ℝ) (Real.pi / 2),
        |Real.cos u| • ((Real.arcsin (Real.sin u)) ^ 2 / Real.sin u) =
        ∫ u in (0 : ℝ)..(Real.pi / 2), u ^ 2 * Real.cos u / Real.sin u := by
      rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
      rw [abs_of_pos hc, smul_eq_mul, Real.arcsin_sin (by linarith [hu.1, Real.pi_pos]) hu.2.le]
      ring
    rw [hcongr, integral_pow_mul_cos_div_sin (m := 2) (by norm_num)]; norm_num
  rw [hstep1, hstep2, lemma3_iii]; ring

/-- Unconditional summability of $\sum_{k=1}^\infty \frac{4^k H_k}{k^2 \binom{2k}{k}}$. -/
theorem summable_lemma4_iii :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) :=
  (summable_aperyHarmonicTerm [1] (fun m hm ↦ by
    simp only [List.mem_singleton] at hm; omega) (by norm_num : 2 ≤ 2)).congr fun k ↦ by
      simp only [aperyHarmonicTerm_apply, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Nat.cast_one, Harmonic.genHarmonic_one, Nat.cast_add]

/-- Closed-form evaluation
$\sum_{k=1}^\infty \frac{4^k H_k}{k^2 \binom{2k}{k}} = \frac{7}{2}\zeta(3) + 6\ln(2)\zeta(2)$. -/
theorem lemma4_iii :
    (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      7 / 2 * (riemannZeta 3).re + 6 * Real.log 2 * (riemannZeta 2).re := by
  let G : ℕ → ℝ → ℝ := fun k x ↦
    -((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ))) *
      (x ^ k * Real.log (1 - x))
  have hG_int : ∀ k : ℕ, IntegrableOn (G k) (Ioo (0 : ℝ) 1) := fun k ↦ by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hbase := (intervalIntegrable_lemma2_i (Nat.succ_pos k)).const_mul
      (-((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ))))
    simpa only [Nat.succ_sub_one] using hbase
  have hG_eval : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, G k x =
      (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) := fun k ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [G]; rw [intervalIntegral.integral_const_mul]
    have hl2 := lemma2_i (k := k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hl2
    rw [hl2]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
    field_simp [hk1, hcb]
  have hswap := integral_Ioo_tsum_of_nonneg G hG_int
    (fun k x hx ↦ by
      dsimp [G]
      have hcb : (0 : ℝ) < (Nat.centralBinom (k + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.centralBinom_pos (k + 1))
      have hx_pow : 0 < x ^ k := pow_pos hx.1 k
      have hlog_neg : Real.log (1 - x) < 0 := Real.log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])
      have hc_pos : 0 < (4 : ℝ) ^ (k + 1) /
          (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) := by positivity
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc_pos.le)
        (mul_nonpos_of_nonneg_of_nonpos hx_pow.le hlog_neg.le))
    (by simp_rw [hG_eval]; exact summable_lemma4_iii)
  have hstep1 : (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      ∫ x in Ioo (0 : ℝ) 1, ∑' k : ℕ, G k x := by rw [hswap]; exact (tsum_congr hG_eval).symm
  have hstep2 : ∫ x in Ioo (0 : ℝ) 1, ∑' k : ℕ, G k x =
      ∫ y in Ioo (0 : ℝ) 1,
        -4 * (Real.arcsin y / Real.sqrt (1 - y ^ 2)) * Real.log (1 - y ^ 2) := by
    have hd_sq : ∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * y) (Ioo (0 : ℝ) 1) y := fun y _ ↦
      ((hasDerivAt_pow 2 y).congr_deriv
        (show ((2 : ℕ) : ℝ) * y ^ (2 - 1) = 2 * y by push_cast; ring)).hasDerivWithinAt
    have himg : ∫ x in (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1, ∑' k : ℕ, G k x =
        ∫ y in Ioo (0 : ℝ) 1, |2 * y| • ∑' k : ℕ, G k (y ^ 2) :=
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd_sq injOn_sq_Ioo
        (fun x ↦ ∑' k : ℕ, G k x)
    rw [show ∫ x in Ioo (0 : ℝ) 1, ∑' k : ℕ, G k x =
        ∫ x in (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1, ∑' k : ℕ, G k x by rw [image_sq_Ioo], himg]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy_abs : |y| < 1 := by rw [abs_of_pos hy.1]; exact hy.2
    rw [abs_of_pos (mul_pos two_pos hy.1), smul_eq_mul]
    have htsum_y : 2 * y * (∑' k : ℕ, G k (y ^ 2)) =
        (-2 * Real.log (1 - y ^ 2)) *
          ∑' k : ℕ, (4 : ℝ) ^ (k + 1) * y ^ (2 * (k + 1) - 1) /
            (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp [G]; rw [← pow_mul, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ]; ring
    rw [htsum_y, (hasSum_lemma1_i hy_abs).tsum_eq]; ring
  have hstep3 : ∫ y in Ioo (0 : ℝ) 1,
        -4 * (Real.arcsin y / Real.sqrt (1 - y ^ 2)) * Real.log (1 - y ^ 2) =
      -8 * ∫ u in (0 : ℝ)..(Real.pi / 2), u * Real.log (Real.cos u) := by
    rw [← image_sin_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) injOn_sin_Ioo,
      intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have h1 : 1 - (Real.sin u) ^ 2 = (Real.cos u) ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
    rw [abs_of_pos hc, smul_eq_mul, h1, Real.sqrt_sq hc.le,
      Real.arcsin_sin (by linarith [hu.1, Real.pi_pos]) hu.2.le, Real.log_pow]
    push_cast; field_simp [hc.ne']; ring
  rw [hstep1, hstep2, hstep3, lemma3_iv]; ring

private lemma cot_mul_log_cos_sq_pullback {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    |-2 * Real.sin x * Real.cos x| •
        ((Real.log ((Real.cos x) ^ 2)) ^ 2 / (1 - (Real.cos x) ^ 2)) =
      8 * (Real.cot x * (Real.log (Real.cos x)) ^ 2) := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have h1 : 1 - (Real.cos x) ^ 2 = (Real.sin x) ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  rw [abs_of_neg (by nlinarith), smul_eq_mul, h1, Real.log_pow, Real.cot_eq_cos_div_sin]
  push_cast; field_simp [hs.ne']; ring

/-- Interval integrability of $\cot(x)\ln^2(\cos x)$ on $[0, \pi / 2]$. -/
theorem intervalIntegrable_lemma4_iv :
    IntervalIntegrable (fun x : ℝ ↦ Real.cot x * (Real.log (Real.cos x)) ^ 2)
      MeasureTheory.volume (0 : ℝ) (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
  have hunit : IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ 2 / (1 - t)) (Ioo (0 : ℝ) 1) :=
    IntegrableOn.congr_fun
      (integrableOn_real_polygamma_unitInterval (m := 2) (by norm_num) (z := 1) zero_lt_one)
      (fun _ _ ↦ by rw [sub_self, Real.rpow_zero, one_mul]) measurableSet_Ioo
  rw [← image_cos_sq_Ioo, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hasDerivWithinAt_cos_sq_Ioo injOn_cos_sq_Ioo] at hunit
  have h8 := IntegrableOn.congr_fun hunit (fun x hx ↦ cot_mul_log_cos_sq_pullback hx)
    measurableSet_Ioo
  exact IntegrableOn.congr_fun (h8.const_mul (1 / 8)) (fun _ _ ↦ by ring) measurableSet_Ioo

/-- Closed-form evaluation $\int_0^{\pi/2} \cot(x)\ln^2(\cos x)\,dx = \frac{1}{4}\zeta(3)$. -/
theorem lemma4_iv :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cot x * (Real.log (Real.cos x)) ^ 2 =
      1 / 4 * (riemannZeta 3).re := by
  have hsub : ∫ t in (0 : ℝ)..1, (Real.log t) ^ 2 / (1 - t) =
      8 * ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cot x * (Real.log (Real.cos x)) ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← image_cos_sq_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        hasDerivWithinAt_cos_sq_Ioo injOn_cos_sq_Ioo,
      intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ cot_mul_log_cos_sq_pullback hx
  have hpg1 := real_polygamma_eq_neg_integral_unitInterval (m := 2) (by norm_num) (z := 1)
    zero_lt_one
  simp only [sub_self, Real.rpow_zero, one_mul] at hpg1
  have hpg2 := real_polygamma_nat_add_one (m := 2) (by norm_num) 0
  rw [Nat.cast_zero, zero_add, Harmonic.genHarmonic_zero_left, sub_zero] at hpg2
  norm_num [Nat.factorial] at hpg2; linarith

/-! ### Improper Integrability and Half-Line Reductions for Cotangent-Cosecant Integrals -/

private lemma arctan_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) volume 0 x :=
    Continuous.intervalIntegrable (continuous_const.div (by fun_prop) fun _ ↦ by positivity) 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ Real.hasDerivAt_arctan t) hint1
  rw [Real.arctan_zero, sub_zero] at hftc
  have hle := intervalIntegral.integral_mono_on hx hint1 intervalIntegrable_const fun t _ ↦
    div_le_one_of_le₀ (by nlinarith) (by positivity)
  rwa [hftc, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle

private lemma log_one_add_sq_le_sq (x : ℝ) : Real.log (1 + x ^ 2) ≤ x ^ 2 := by
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ 2)]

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

/-- Improper integrability of $\frac{\ln^4(1 + x^2)}{x^2}$ on $(0, \infty)$. -/
theorem integrableOn_log_one_add_sq_pow_four_div_sq :
    IntegrableOn (fun x : ℝ ↦ (Real.log (1 + x ^ 2)) ^ 4 / x ^ 2) (Set.Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hlog_nn : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith)
    have hlog_le := pow_le_pow_left₀ hlog_nn (log_one_add_sq_le_sq x) 4
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (Real.log (1 + x ^ 2)) ^ 4 / x ^ 2
        ≤ (x ^ 2) ^ 4 / x ^ 2 := div_le_div_of_nonneg_right hlog_le (sq_nonneg x)
      _ = x ^ 6 := by field_simp [hx0.ne']
      _ ≤ 1 := pow_le_one₀ hx0.le hx.2
  · have hdom := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1)
      zero_lt_one).const_mul ((32 : ℝ) ^ 4)
    refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlog_nn : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith)
    have hpow : (Real.log (1 + x ^ 2)) ^ 4 ≤ (32 : ℝ) ^ 4 * x ^ (1 / 2 : ℝ) := by
      calc (Real.log (1 + x ^ 2)) ^ 4
          ≤ (32 * x ^ (1 / 8 : ℝ)) ^ 4 :=
            pow_le_pow_left₀ hlog_nn (log_one_add_sq_le_rpow_eighth hx.le) 4
        _ = (32 : ℝ) ^ 4 * x ^ (1 / 2 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le]; norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right hpow (sq_nonneg x) |>.trans_eq (by
      rw [div_eq_mul_inv, show x ^ 2 = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_neg hx0.le,
        mul_assoc, ← Real.rpow_add hx0]; norm_num)

/-- Improper integrability of $\frac{\arctan^4(x)}{x^2}$ on $(0, \infty)$. -/
theorem integrableOn_arctan_pow_four_div_sq :
    IntegrableOn (fun x : ℝ ↦ (Real.arctan x) ^ 4 / x ^ 2) (Set.Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have ha_nn : 0 ≤ Real.arctan x := (Real.arctan_pos.mpr hx0).le
    have hpow := pow_le_pow_left₀ ha_nn (arctan_le_of_nonneg hx0.le) 4
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (Real.arctan x) ^ 4 / x ^ 2
        ≤ x ^ 4 / x ^ 2 := div_le_div_of_nonneg_right hpow (sq_nonneg x)
      _ = x ^ 2 := by field_simp [hx0.ne']
      _ ≤ 1 := pow_le_one₀ hx0.le hx.2
  · have hdom := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      zero_lt_one).const_mul ((Real.pi / 2) ^ 4)
    refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    have ha_nn : 0 ≤ Real.arctan x := (Real.arctan_pos.mpr hx0).le
    have hpow := pow_le_pow_left₀ ha_nn (Real.arctan_lt_pi_div_two x).le 4
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (Real.arctan x) ^ 4 / x ^ 2
        ≤ (Real.pi / 2) ^ 4 / x ^ 2 := div_le_div_of_nonneg_right hpow (sq_nonneg x)
      _ = (Real.pi / 2) ^ 4 * x ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring

/-- Improper integrability of $\frac{\arctan^2(x)\ln^2(1 + x^2)}{x^2}$ on $(0, \infty)$. -/
theorem integrableOn_arctan_sq_mul_log_one_add_sq_div_sq :
    IntegrableOn (fun x : ℝ ↦ (Real.arctan x) ^ 2 * (Real.log (1 + x ^ 2)) ^ 2 / x ^ 2)
      (Set.Ioi (0 : ℝ)) := by
  have hdom := (integrableOn_arctan_pow_four_div_sq.add
    integrableOn_log_one_add_sq_pow_four_div_sq).const_mul (1 / 2)
  refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  dsimp only [Pi.add_apply]
  have hamgm : (Real.arctan x) ^ 2 * (Real.log (1 + x ^ 2)) ^ 2 ≤
      1 / 2 * ((Real.arctan x) ^ 4 + (Real.log (1 + x ^ 2)) ^ 4) := by
    nlinarith [sq_nonneg ((Real.arctan x) ^ 2 - (Real.log (1 + x ^ 2)) ^ 2)]
  calc (Real.arctan x) ^ 2 * (Real.log (1 + x ^ 2)) ^ 2 / x ^ 2
      ≤ (1 / 2 * ((Real.arctan x) ^ 4 + (Real.log (1 + x ^ 2)) ^ 4)) / x ^ 2 :=
        div_le_div_of_nonneg_right hamgm (sq_nonneg x)
    _ = 1 / 2 * ((Real.arctan x) ^ 4 / x ^ 2 + (Real.log (1 + x ^ 2)) ^ 4 / x ^ 2) := by ring

/-- Improper integrability of $\frac{\ln^4(1 + ix)}{x^2}$ on $(0, \infty)$. -/
theorem integrableOn_complex_log_one_add_I_mul_pow_four_div_sq :
    IntegrableOn (fun x : ℝ ↦ (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (x : ℂ) ^ 2)
      (Set.Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (x : ℂ) ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (ContinuousOn.div (continuous_complex_log_one_add_I_mul.continuousOn.pow 4)
      (Complex.continuous_ofReal.continuousOn.pow 2) fun _ hx ↦
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))).aestronglyMeasurable
      measurableSet_Ioi
  have hdom := (integrableOn_log_one_add_sq_pow_four_div_sq.const_mul (1 / 2)).add
    (integrableOn_arctan_pow_four_div_sq.const_mul 8)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  dsimp only [Pi.add_apply]
  have hpow4 : ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ 4 ≤
      1 / 2 * (Real.log (1 + x ^ 2)) ^ 4 + 8 * (Real.arctan x) ^ 4 := by
    set a : ℝ := 1 / 2 * Real.log (1 + x ^ 2)
    set b : ℝ := Real.arctan x
    have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have hab : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    have hle := (pow_le_pow_left₀ (norm_nonneg _)
      (norm_complex_log_one_add_I_mul_le hx.le) 4).trans hab
    have ha4 : 8 * a ^ 4 = 1 / 2 * (Real.log (1 + x ^ 2)) ^ 4 := by dsimp [a]; ring
    linarith
  rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]
  calc ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ 4 / x ^ 2
      ≤ (1 / 2 * (Real.log (1 + x ^ 2)) ^ 4 + 8 * (Real.arctan x) ^ 4) / x ^ 2 :=
        div_le_div_of_nonneg_right hpow4 (sq_nonneg x)
    _ = 1 / 2 * ((Real.log (1 + x ^ 2)) ^ 4 / x ^ 2) + 8 * ((Real.arctan x) ^ 4 / x ^ 2) := by
        ring

private lemma csc_sq_log_cos_sq_arctan_pullback {x : ℝ} (hx : 0 < x) :
    |1 / (1 + x ^ 2)| •
        ((Real.arctan x) ^ 2 * (Real.sin (Real.arctan x))⁻¹ ^ 2 *
          (Real.log (Real.cos (Real.arctan x))) ^ 2) =
      1 / 4 * ((Real.arctan x) ^ 2 * (Real.log (1 + x ^ 2)) ^ 2 / x ^ 2) := by
  have h1x2_pos : 0 < 1 + x ^ 2 := by positivity
  rw [abs_of_pos (by positivity), smul_eq_mul, Real.sin_arctan, Real.cos_arctan]
  simp only [one_div]
  rw [Real.log_inv, Real.log_sqrt h1x2_pos.le,
    show ((x / Real.sqrt (1 + x ^ 2))⁻¹) ^ 2 = (1 + x ^ 2) / x ^ 2 by
      rw [inv_div, div_pow, Real.sq_sqrt h1x2_pos.le]]
  field_simp [hx.ne', h1x2_pos.ne']; ring

/-- Interval integrability of $x^2 \csc^2(x) \ln^2(\cos x)$ on $[0, \pi / 2]$. -/
theorem intervalIntegrable_lemma6_i :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ 2 * (Real.sin x)⁻¹ ^ 2 * (Real.log (Real.cos x)) ^ 2)
      MeasureTheory.volume (0 : ℝ) (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity), ← image_arctan_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn]
  exact IntegrableOn.congr_fun
    (integrableOn_arctan_sq_mul_log_one_add_sq_div_sq.const_mul (1 / 4))
    (fun x (hx : 0 < x) ↦ (csc_sq_log_cos_sq_arctan_pullback hx).symm) measurableSet_Ioi

/-- Substitution identity transforming $\int_0^{\pi/2} x^2 \csc^2(x)\ln^2(\cos x)\,dx$ into a
half-line integral via $x \mapsto \arctan x$:
$$\int_0^{\pi/2} x^2 \csc^2(x)\ln^2(\cos x)\,dx
  = \frac{1}{4} \int_0^\infty \frac{\arctan^2(x)\ln^2(1 + x^2)}{x^2}\,dx.$$ -/
theorem eq_2_2 :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 2 * (Real.sin x)⁻¹ ^ 2 * (Real.log (Real.cos x)) ^ 2 =
      1 / 4 * ∫ x in Set.Ioi (0 : ℝ),
        (Real.arctan x) ^ 2 * (Real.log (1 + x ^ 2)) ^ 2 / x ^ 2 := by
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    ← image_arctan_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ csc_sq_log_cos_sq_arctan_pullback hx

/-- Real part of the fourth power of $\ln(1 + ix)$ for $x \in \mathbb{R}$:
$$\Re\{\ln^4(1 + ix)\} = \frac{1}{16}\ln^4(1 + x^2) - \frac{3}{2}\arctan^2(x)\ln^2(1 + x^2)
  + \arctan^4(x).$$ -/
theorem eq_2_3 (x : ℝ) :
    ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).re =
      1 / 16 * (Real.log (1 + x ^ 2)) ^ 4 -
        3 / 2 * (Real.arctan x) ^ 2 * (Real.log (1 + x ^ 2)) ^ 2 +
        (Real.arctan x) ^ 4 := by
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
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_im, zero_sub]
  dsimp [a, b]; ring

/-- Linear decomposition of $\int_0^{\pi/2} x^2 \csc^2(x)\ln^2(\cos x)\,dx$ into three half-line
integrals:
$$\int_0^{\pi/2} x^2 \csc^2(x)\ln^2(\cos x)\,dx =
  \frac{1}{96}\int_0^\infty \frac{\ln^4(1 + x^2)}{x^2}\,dx +
  \frac{1}{6}\int_0^\infty \frac{\arctan^4(x)}{x^2}\,dx -
  \frac{1}{6}\Re\left\{\int_0^\infty \frac{\ln^4(1 + ix)}{x^2}\,dx\right\}.$$ -/
theorem eq_2_4 :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 2 * (Real.sin x)⁻¹ ^ 2 * (Real.log (Real.cos x)) ^ 2 =
      1 / 96 * (∫ x in Set.Ioi (0 : ℝ), (Real.log (1 + x ^ 2)) ^ 4 / x ^ 2) +
        1 / 6 * (∫ x in Set.Ioi (0 : ℝ), (Real.arctan x) ^ 4 / x ^ 2) -
        1 / 6 * (∫ x in Set.Ioi (0 : ℝ),
          (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (x : ℂ) ^ 2).re := by
  have hre_int : (∫ x in Ioi (0 : ℝ),
        (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (x : ℂ) ^ 2).re =
      ∫ x in Ioi (0 : ℝ), (((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).re / x ^ 2) := by
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM
      integrableOn_complex_log_one_add_I_mul_pow_four_div_sq
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
  have hint_re : IntegrableOn
      (fun x : ℝ ↦ ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).re / x ^ 2) (Ioi (0 : ℝ)) := by
    have hr := ContinuousLinearMap.integrable_comp Complex.reCLM
      integrableOn_complex_log_one_add_I_mul_pow_four_div_sq
    refine IntegrableOn.congr_fun hr (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [Complex.reCLM_apply]
    rw [show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
  have h1 := integrableOn_log_one_add_sq_pow_four_div_sq.const_mul (1 / 96)
  have h2 := integrableOn_arctan_pow_four_div_sq.const_mul (1 / 6)
  have h3 := hint_re.const_mul (1 / 6)
  have hadd := integral_add h1 h2
  have hsub := integral_sub (h1.add h2) h3
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  have hc1 : 1 / 96 * ∫ x in Ioi (0 : ℝ), (Real.log (1 + x ^ 2)) ^ 4 / x ^ 2 =
      ∫ x in Ioi (0 : ℝ), 1 / 96 * ((Real.log (1 + x ^ 2)) ^ 4 / x ^ 2) :=
    (integral_const_mul _ _).symm
  have hc2 : 1 / 6 * ∫ x in Ioi (0 : ℝ), (Real.arctan x) ^ 4 / x ^ 2 =
      ∫ x in Ioi (0 : ℝ), 1 / 6 * ((Real.arctan x) ^ 4 / x ^ 2) := (integral_const_mul _ _).symm
  have hc3 : 1 / 6 *
      ∫ x in Ioi (0 : ℝ), ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).re / x ^ 2 =
      ∫ x in Ioi (0 : ℝ), 1 / 6 * (((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4).re / x ^ 2) :=
    (integral_const_mul _ _).symm
  rw [eq_2_2, hre_int, hc1, hc2, hc3, ← hadd, ← hsub, ← integral_const_mul]
  exact (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [eq_2_3 x]; ring).symm

private lemma complex_log_one_add_I_mul_rpow_le {x : ℝ} (hx : 1 ≤ x) :
    (Real.log (1 + x ^ 2)) ^ 4 ≤ (32 : ℝ) ^ 4 * x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  calc (Real.log (1 + x ^ 2)) ^ 4
      ≤ (32 * x ^ (1 / 8 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) (log_one_add_sq_le_rpow_eighth hx) 4
    _ = (32 : ℝ) ^ 4 * x ^ (1 / 2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le]; norm_num

private lemma mul_rpow_neg_one {C a x : ℝ} (hx : 0 < x) (h : a ≤ C * x ^ (1 / 2 : ℝ)) :
    a / x ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  calc a / x
      ≤ (C * x ^ (1 / 2 : ℝ)) / x := div_le_div_of_nonneg_right h hx.le
    _ = C * (x ^ (1 / 2 : ℝ) * x ^ (-1 : ℝ)) := by rw [Real.rpow_neg hx.le, Real.rpow_one]; ring
    _ = C * x ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hx]; norm_num

/-- Closed-form evaluation
$\int_0^\infty \frac{\ln^4(1 + x^2)}{x^2}\,dx = 48\pi\zeta(3) + 8\pi^3\ln(2) + 32\pi\ln^3(2)$. -/
theorem eq_2_5 :
    ∫ x in Set.Ioi (0 : ℝ), (Real.log (1 + x ^ 2)) ^ 4 / x ^ 2 =
      48 * Real.pi * (riemannZeta 3).re + 8 * Real.pi ^ 3 * Real.log 2 +
        32 * Real.pi * (Real.log 2) ^ 3 := by
  have hint_cos_cube : IntegrableOn (fun u : ℝ ↦ (Real.log (Real.cos u)) ^ 3)
      (Ioo (0 : ℝ) (Real.pi / 2)) := by
    have hcomp := intervalIntegrable_log_sin_cube.comp_sub_left (Real.pi / 2)
    rw [sub_zero, sub_self] at hcomp
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
      (hcomp.symm.congr fun u _ ↦ by rw [Real.sin_pi_div_two_sub])
  have hsub_pullback : ∀ x : ℝ, 0 < x →
      |1 / (1 + x ^ 2)| • (Real.log (Real.cos (Real.arctan x))) ^ 3 =
        -(1 / 8) * ((Real.log (1 + x ^ 2)) ^ 3 / (1 + x ^ 2)) := fun x _ ↦ by
    have h1x2 : 0 < 1 + x ^ 2 := by positivity
    rw [abs_of_pos (by positivity), smul_eq_mul, Real.cos_arctan]
    simp only [one_div]; rw [Real.log_inv, Real.log_sqrt h1x2.le]; ring
  have hint_rhs : IntegrableOn (fun x : ℝ ↦ 8 * ((Real.log (1 + x ^ 2)) ^ 3 / (1 + x ^ 2)))
      (Ioi (0 : ℝ)) := by
    rw [← image_arctan_Ioi,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt)
        Real.arctan_injective.injOn] at hint_cos_cube
    refine IntegrableOn.congr_fun (hint_cos_cube.const_mul (-64))
      (fun x hx ↦ by rw [hsub_pullback x hx]; ring) measurableSet_Ioi
  let F : ℝ → ℝ := fun x ↦ -(Real.log (1 + x ^ 2)) ^ 4 / x
  let F' : ℝ → ℝ := fun x ↦
    (Real.log (1 + x ^ 2)) ^ 4 / x ^ 2 - 8 * ((Real.log (1 + x ^ 2)) ^ 3 / (1 + x ^ 2))
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x := fun x (hx : 0 < x) ↦ by
    have h1x2 : 1 + x ^ 2 ≠ 0 := by positivity
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t ^ 2)) (2 * x / (1 + x ^ 2)) x :=
      (((hasDerivAt_pow 2 x).const_add 1).log h1x2).congr_deriv (by push_cast; ring)
    have hd_num : HasDerivAt (fun t : ℝ ↦ -(Real.log (1 + t ^ 2)) ^ 4)
        (-8 * x * (Real.log (1 + x ^ 2)) ^ 3 / (1 + x ^ 2)) x :=
      ((hd_log.pow 4).neg).congr_deriv (by push_cast; field_simp [h1x2]; ring)
    exact (hd_num.div (hasDerivAt_id x) hx.ne').congr_deriv
      (by dsimp [F']; field_simp [hx.ne', h1x2]; ring)
  have ha : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ x ^ 7) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_pow (by omega : 7 ≠ 0)] using
        (by fun_prop : ContinuousAt (fun x : ℝ ↦ x ^ 7) 0).continuousWithinAt.tendsto
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_) hlim
    rw [Real.norm_eq_abs]; dsimp [F]
    have hlog_nn : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith)
    have hpow := pow_le_pow_left₀ hlog_nn (log_one_add_sq_le_sq x) 4
    rw [abs_div, abs_neg, abs_of_nonneg (pow_nonneg hlog_nn 4), abs_of_pos hx]
    calc (Real.log (1 + x ^ 2)) ^ 4 / x
        ≤ (x ^ 2) ^ 4 / x := div_le_div_of_nonneg_right hpow hx.le
      _ = x ^ 7 := by field_simp [hx.ne']
  have hinf : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ (32 : ℝ) ^ 4 * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul ((32 : ℝ) ^ 4)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with x (hx : 1 ≤ x)
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [Real.norm_eq_abs]; dsimp [F]
    have hlog_nn : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith)
    rw [abs_div, abs_neg, abs_of_nonneg (pow_nonneg hlog_nn 4), abs_of_pos hx0]
    exact mul_rpow_neg_one hx0 (complex_log_one_add_I_mul_rpow_le hx)
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT ha hd
    (integrableOn_log_one_add_sq_pow_four_div_sq.sub hint_rhs) hinf
  dsimp [F'] at hibp
  rw [integral_sub integrableOn_log_one_add_sq_pow_four_div_sq hint_rhs, integral_const_mul,
    sub_zero] at hibp
  have himg : ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.cos u)) ^ 3 =
      -(1 / 8) * ∫ x in Ioi (0 : ℝ), (Real.log (1 + x ^ 2)) ^ 3 / (1 + x ^ 2) := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← image_arctan_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hsub_pullback x hx
  have hcos_sin : ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.cos u)) ^ 3 =
      ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin u)) ^ 3 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (Real.log (Real.sin u)) ^ 3) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    rw [sub_self, sub_zero] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [Real.sin_pi_div_two_sub]
  rw [hcos_sin, lemma5_i] at himg; linarith

/-- Closed-form evaluation
$\int_0^\infty \frac{\arctan^4(x)}{x^2}\,dx = -\frac{9\pi}{4}\zeta(3) + \frac{\pi^3}{2}\ln(2)$. -/
theorem eq_2_6 :
    ∫ x in Set.Ioi (0 : ℝ), (Real.arctan x) ^ 4 / x ^ 2 =
      -9 * Real.pi / 4 * (riemannZeta 3).re + Real.pi ^ 3 / 2 * Real.log 2 := by
  have hint_u3 : IntegrableOn (fun u : ℝ ↦ u ^ 3 * Real.cos u / Real.sin u)
      (Ioo (0 : ℝ) (Real.pi / 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
      (intervalIntegrable_pow_mul_cos_div_sin (by norm_num))
  have hpul : ∀ x : ℝ, 0 < x →
      |1 / (1 + x ^ 2)| •
        ((Real.arctan x) ^ 3 * Real.cos (Real.arctan x) / Real.sin (Real.arctan x)) =
      (Real.arctan x) ^ 3 / (x * (1 + x ^ 2)) := fun x hx ↦ by
    have hsx : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1x2 : 1 + x ^ 2 ≠ 0 := by positivity
    rw [abs_of_pos (by positivity), smul_eq_mul, Real.cos_arctan, Real.sin_arctan]
    field_simp [hx.ne', hsx, h1x2]
  have hint_rhs : IntegrableOn (fun x : ℝ ↦ 4 * ((Real.arctan x) ^ 3 / (x * (1 + x ^ 2))))
      (Ioi (0 : ℝ)) := by
    rw [← image_arctan_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn]
      at hint_u3
    exact (IntegrableOn.congr_fun hint_u3 (fun x hx ↦ hpul x hx) measurableSet_Ioi).const_mul 4
  let G : ℝ → ℝ := fun x ↦ -(Real.arctan x) ^ 4 / x
  let G' : ℝ → ℝ := fun x ↦
    (Real.arctan x) ^ 4 / x ^ 2 - 4 * ((Real.arctan x) ^ 3 / (x * (1 + x ^ 2)))
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G (G' x) x := fun x (hx : 0 < x) ↦ by
    have h1x2 : 1 + x ^ 2 ≠ 0 := by positivity
    have hd_num : HasDerivAt (fun t : ℝ ↦ -(Real.arctan t) ^ 4)
        (-4 * (Real.arctan x) ^ 3 / (1 + x ^ 2)) x :=
      (((Real.hasDerivAt_arctan x).pow 4).neg).congr_deriv (by push_cast; field_simp [h1x2])
    exact (hd_num.div (hasDerivAt_id x) hx.ne').congr_deriv
      (by dsimp [G']; field_simp [hx.ne', h1x2]; ring)
  have ha : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ x ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_pow (by omega : 3 ≠ 0)] using
        (by fun_prop : ContinuousAt (fun x : ℝ ↦ x ^ 3) 0).continuousWithinAt.tendsto
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_) hlim
    rw [Real.norm_eq_abs]; dsimp [G]
    have ha_nn : 0 ≤ Real.arctan x := (Real.arctan_pos.mpr hx).le
    have hpow := pow_le_pow_left₀ ha_nn (arctan_le_of_nonneg hx.le) 4
    rw [abs_div, abs_neg, abs_of_nonneg (pow_nonneg ha_nn 4), abs_of_pos hx]
    calc (Real.arctan x) ^ 4 / x ≤ x ^ 4 / x := div_le_div_of_nonneg_right hpow hx.le
      _ = x ^ 3 := by field_simp [hx.ne']
  have hinf : Tendsto G atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ (Real.pi / 2) ^ 4 * x⁻¹) atTop (𝓝 0) := by
      have hm := tendsto_inv_atTop_zero.const_mul ((Real.pi / 2) ^ 4)
      rwa [mul_zero] at hm
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x (hx : 0 < x)
    rw [Real.norm_eq_abs]; dsimp [G]
    have ha_nn : 0 ≤ Real.arctan x := (Real.arctan_pos.mpr hx).le
    have hpow := pow_le_pow_left₀ ha_nn (Real.arctan_lt_pi_div_two x).le 4
    rw [abs_div, abs_neg, abs_of_nonneg (pow_nonneg ha_nn 4), abs_of_pos hx, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hx.le)
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT ha hd
    (integrableOn_arctan_pow_four_div_sq.sub hint_rhs) hinf
  dsimp [G'] at hibp
  rw [integral_sub integrableOn_arctan_pow_four_div_sq hint_rhs, integral_const_mul,
    sub_zero] at hibp
  have hstep2 : ∫ x in Ioi (0 : ℝ), (Real.arctan x) ^ 3 / (x * (1 + x ^ 2)) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), u ^ 3 * Real.cos u / Real.sin u := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← image_arctan_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) Real.arctan_injective.injOn]
    exact (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hpul x hx).symm
  rw [hstep2, integral_pow_mul_cos_div_sin (m := 3) (by norm_num)] at hibp
  norm_num at hibp; rw [lemma3_v] at hibp; linarith

private noncomputable def complexReciprocalPath (x : ℝ) : ℂ := (1 + Complex.I * (x : ℂ))⁻¹

private lemma complexReciprocalPath_ne_zero (x : ℝ) : complexReciprocalPath x ≠ 0 :=
  inv_ne_zero fun h ↦ by have := congrArg Complex.re h; simp at this

private lemma norm_complexReciprocalPath_eq (x : ℝ) :
    ‖complexReciprocalPath x‖ = 1 / Real.sqrt (1 + x ^ 2) := by
  rw [complexReciprocalPath, norm_inv, one_div, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.one_im,
    Complex.mul_im, Complex.ofReal_re, zero_add]
  ring_nf

private lemma norm_complexReciprocalPath_lt_one {x : ℝ} (hx : 0 < x) :
    ‖complexReciprocalPath x‖ < 1 := by
  rw [norm_complexReciprocalPath_eq, div_lt_one (Real.sqrt_pos.mpr (by positivity)),
    Real.lt_sqrt zero_le_one]
  nlinarith

private lemma hasDerivAt_one_add_I_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + Complex.I * (t : ℂ)) Complex.I x :=
  ((((hasDerivAt_id x).ofReal_comp).const_mul Complex.I).const_add 1).congr_deriv
    (by simp only [Complex.ofReal_one, mul_one])

private lemma hasDerivAt_complex_log_one_add_I_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.log (1 + Complex.I * (t : ℂ)))
      (Complex.I * complexReciprocalPath x) x := by
  have hslit : 1 + Complex.I * (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
  refine ((Complex.hasDerivAt_log hslit).comp x (hasDerivAt_one_add_I_mul x)).congr_deriv ?_
  dsimp [complexReciprocalPath]; ring

private lemma hasDerivAt_polylog_comp_reciprocal (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Complex.polylog s (complexReciprocalPath t))
      (-Complex.I * complexReciprocalPath x *
        Complex.polylog (s - 1) (complexReciprocalPath x)) x := by
  have h1ix : 1 + Complex.I * (x : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  have hw_ne : complexReciprocalPath x ≠ 0 := inv_ne_zero h1ix
  have hd_w : HasDerivAt complexReciprocalPath (-Complex.I * (complexReciprocalPath x) ^ 2) x :=
    ((hasDerivAt_one_add_I_mul x).inv h1ix).congr_deriv
      (by dsimp [complexReciprocalPath]; field_simp [h1ix])
  exact ((Complex.hasDerivAt_polylog s (norm_complexReciprocalPath_lt_one hx) hw_ne).comp x
    hd_w).congr_deriv (by field_simp [hw_ne])

private noncomputable def complexLogFourthAntideriv (x : ℝ) : ℂ :=
  -(Complex.log (1 + Complex.I * (x : ℂ)) ^ 4) / (x : ℂ) -
    4 * Complex.I * Complex.log (1 + Complex.I * (x : ℂ)) ^ 3 *
      Complex.polylog 1 (complexReciprocalPath x) -
    12 * Complex.I * Complex.log (1 + Complex.I * (x : ℂ)) ^ 2 *
      Complex.polylog 2 (complexReciprocalPath x) -
    24 * Complex.I * Complex.log (1 + Complex.I * (x : ℂ)) *
      Complex.polylog 3 (complexReciprocalPath x) -
    24 * Complex.I * Complex.polylog 4 (complexReciprocalPath x)

private lemma hasDerivAt_complexLogFourthAntideriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt complexLogFourthAntideriv
      ((Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (x : ℂ) ^ 2) x := by
  let Lf : ℝ → ℂ := fun t ↦ Complex.log (1 + Complex.I * (t : ℂ))
  let L : ℂ := Lf x
  let w : ℂ := complexReciprocalPath x
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h1ix_ne : 1 + Complex.I * (x : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  have hdL : HasDerivAt Lf (Complex.I * w) x := hasDerivAt_complex_log_one_add_I_mul x
  have hdL_pow : ∀ k : ℕ, k ≠ 0 →
      HasDerivAt (fun t : ℝ ↦ Lf t ^ k) ((k : ℂ) * L ^ (k - 1) * (Complex.I * w)) x :=
    fun k _ ↦ (hdL.pow k).congr_deriv (by dsimp [L])
  have hdw1 := hasDerivAt_polylog_comp_reciprocal 1 hx
  have hdw2 := hasDerivAt_polylog_comp_reciprocal 2 hx
  have hdw3 := hasDerivAt_polylog_comp_reciprocal 3 hx
  have hdw4 := hasDerivAt_polylog_comp_reciprocal 4 hx
  rw [sub_self] at hdw1; rw [show (2 : ℂ) - 1 = 1 by norm_num] at hdw2
  rw [show (3 : ℂ) - 1 = 2 by norm_num] at hdw3; rw [show (4 : ℂ) - 1 = 3 by norm_num] at hdw4
  have hd_t0 : HasDerivAt (fun t : ℝ ↦ -(Lf t ^ 4) / (t : ℂ))
      (L ^ 4 / (x : ℂ) ^ 2 - 4 * Complex.I * L ^ 3 * w / (x : ℂ)) x :=
    (((hdL_pow 4 (by norm_num)).neg).div (hasDerivAt_id x).ofReal_comp hx_ne).congr_deriv
      (by dsimp [L]; field_simp [hx_ne]; ring)
  have hd_t1 : HasDerivAt
      (fun t : ℝ ↦ 4 * Complex.I * Lf t ^ 3 * Complex.polylog 1 (complexReciprocalPath t))
      (12 * Complex.I * L ^ 2 * (Complex.I * w) * Complex.polylog 1 w +
        4 * Complex.I * L ^ 3 * (-Complex.I * w * Complex.polylog 0 w)) x :=
    (((hdL_pow 3 (by norm_num)).const_mul (4 * Complex.I)).mul hdw1).congr_deriv
      (by dsimp [L]; ring)
  have hd_t2 : HasDerivAt
      (fun t : ℝ ↦ 12 * Complex.I * Lf t ^ 2 * Complex.polylog 2 (complexReciprocalPath t))
      (24 * Complex.I * L * (Complex.I * w) * Complex.polylog 2 w +
        12 * Complex.I * L ^ 2 * (-Complex.I * w * Complex.polylog 1 w)) x :=
    (((hdL_pow 2 (by norm_num)).const_mul (12 * Complex.I)).mul hdw2).congr_deriv
      (by dsimp [L]; ring)
  have hd_t3 : HasDerivAt
      (fun t : ℝ ↦ 24 * Complex.I * Lf t * Complex.polylog 3 (complexReciprocalPath t))
      (24 * Complex.I * (Complex.I * w) * Complex.polylog 3 w +
        24 * Complex.I * L * (-Complex.I * w * Complex.polylog 2 w)) x :=
    ((hdL.const_mul (24 * Complex.I)).mul hdw3).congr_deriv rfl
  have hd_t4 : HasDerivAt
      (fun t : ℝ ↦ 24 * Complex.I * Complex.polylog 4 (complexReciprocalPath t))
      (24 * Complex.I * (-Complex.I * w * Complex.polylog 3 w)) x :=
    hdw4.const_mul (24 * Complex.I)
  have hd_comb := ((((hd_t0.sub hd_t1).sub hd_t2).sub hd_t3).sub hd_t4)
  refine (hd_comb.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hw0 := Complex.polylog_zero_weight_eq (norm_complexReciprocalPath_lt_one hx)
  have h1mw : 1 - w = Complex.I * (x : ℂ) * w := by
    dsimp [w, complexReciprocalPath]; field_simp [h1ix_ne]; ring
  have hw_ne : w ≠ 0 := complexReciprocalPath_ne_zero x
  have hrel : -4 * Complex.I * L ^ 3 * w / (x : ℂ) -
      4 * Complex.I * L ^ 3 * (-Complex.I * w * Complex.polylog 0 w) = 0 := by
    rw [hw0, h1mw]
    have hprod : -Complex.I * w * (w / (Complex.I * (x : ℂ) * w)) = -(w / (x : ℂ)) := by
      have hden_ne : Complex.I * (x : ℂ) * w ≠ 0 :=
        mul_ne_zero (mul_ne_zero Complex.I_ne_zero hx_ne) hw_ne
      field_simp [hx_ne, hden_ne]
    rw [hprod]; ring
  dsimp [L]; linear_combination hrel

private lemma norm_polylog_nat_le_zeta {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.polylog (m : ℂ) z‖ ≤ (riemannZeta (m : ℂ)).re := by
  rw [Complex.polylog_def]
  have hs_real := Harmonic.hasSum_one_div_nat_add_one_pow hm
  have hbd : ∀ n : ℕ, ‖z ^ (n + 1) / ((n + 1 : ℂ) ^ (m : ℂ))‖ ≤ 1 / ((n : ℝ) + 1) ^ m := fun n ↦ by
    rw [norm_div, norm_pow, show (n + 1 : ℂ) ^ (m : ℂ) = (n + 1 : ℂ) ^ m by norm_cast, norm_pow,
      show ‖(n + 1 : ℂ)‖ = ((n + 1 : ℕ) : ℝ) by exact_mod_cast Complex.norm_natCast _]
    push_cast; exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz) (by positivity)
  have hsum := hs_real.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  exact (norm_tsum_le_tsum_norm hsum).trans
    (hs_real.tsum_eq ▸ Summable.tsum_le_tsum hbd hsum hs_real.summable)

private lemma norm_polylog_pos_nat_le_two_mul_norm {m : ℕ} (_hm : 1 ≤ m) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) : ‖Complex.polylog (m : ℂ) z‖ ≤ 2 * ‖z‖ := by
  rw [Complex.polylog_def]
  have hgeom : HasSum (fun n : ℕ ↦ ‖z‖ * (1 / 2 : ℝ) ^ n) (2 * ‖z‖) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ‖z‖
    norm_num at hg; rwa [mul_comm] at hg
  have hterm_le : ∀ n : ℕ,
      ‖z ^ (n + 1) / ((n + 1 : ℂ) ^ (m : ℂ))‖ ≤ ‖z‖ * (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [norm_div, norm_pow, show (n + 1 : ℂ) ^ (m : ℂ) = (n + 1 : ℂ) ^ m by norm_cast, norm_pow,
      show ‖(n + 1 : ℂ)‖ = ((n + 1 : ℕ) : ℝ) by exact_mod_cast Complex.norm_natCast _]
    have hpow : ‖z‖ ^ (n + 1) ≤ ‖z‖ * (1 / 2 : ℝ) ^ n := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (norm_nonneg z)
    exact (div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast Nat.succ_pos n))).trans hpow
  have hsum_norm := hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    (hgeom.tsum_eq ▸ Summable.tsum_le_tsum hterm_le hsum_norm hgeom.summable)

private lemma tendsto_complexLogFourthAntideriv_nhdsGT_zero :
    Tendsto complexLogFourthAntideriv (𝓝[>] 0) (𝓝 (-24 * Complex.I * riemannZeta 4)) := by
  have hw_lim : Tendsto complexReciprocalPath (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt complexReciprocalPath 0 := ContinuousAt.inv₀
      (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))
      (by simp)
    simpa only [complexReciprocalPath, Complex.ofReal_zero, mul_zero, add_zero, inv_one] using
      hc.continuousWithinAt.tendsto
  have hL_lim : Tendsto (fun x : ℝ ↦ Complex.log (1 + Complex.I * (x : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, Complex.log_one] using
      (continuous_complex_log_one_add_I_mul.continuousAt (x := 0)).continuousWithinAt.tendsto
  have hnorm_L_two : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 →
      ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ≤ 2 * x := fun {x} hx ↦ by
    nlinarith [norm_complex_log_one_add_I_mul_le hx.1.le, log_one_add_sq_le_sq x,
      arctan_le_of_nonneg hx.1.le, hx.1, hx.2]
  have h0 : Tendsto
      (fun x : ℝ ↦ -(Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ 16 * x ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_pow (by omega : 3 ≠ 0), mul_zero] using
        (by fun_prop : ContinuousAt (fun x : ℝ ↦ 16 * x ^ 3) 0).continuousWithinAt.tendsto
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ ?_) hlim
    have hpow4 := pow_le_pow_left₀ (norm_nonneg _) (hnorm_L_two hx) 4
    rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    calc ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ 4 / x
        ≤ (2 * x) ^ 4 / x := div_le_div_of_nonneg_right hpow4 hx.1.le
      _ = 16 * x ^ 3 := by field_simp [hx.1.ne']; ring
  have h1 : Tendsto
      (fun x : ℝ ↦ 4 * Complex.I * (Complex.log (1 + Complex.I * (x : ℂ))) ^ 3 *
        Complex.polylog 1 (complexReciprocalPath x)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto
        (fun x : ℝ ↦ 32 * ‖x ^ (3 : ℝ) * (Real.log x) ^ 1‖ +
          32 * (Real.log 2 + Real.pi) * x ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have ha1 := (tendsto_rpow_mul_log_pow_nhdsGT_zero (a := 3) (by norm_num)
        (k := 1) le_rfl).norm.const_mul 32
      have ha2 : Tendsto (fun x : ℝ ↦ 32 * (Real.log 2 + Real.pi) * x ^ 3) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_pow (by omega : 3 ≠ 0), mul_zero] using
          (by fun_prop : ContinuousAt
            (fun x : ℝ ↦ 32 * (Real.log 2 + Real.pi) * x ^ 3) 0).continuousWithinAt.tendsto
      simpa only [mul_zero, norm_zero, add_zero] using ha1.add ha2
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ ?_) hlim
    have hx0 : 0 < x := hx.1
    have h1mw_norm : ‖1 - complexReciprocalPath x‖ = x / Real.sqrt (1 + x ^ 2) := by
      have h1ix_ne : 1 + Complex.I * (x : ℂ) ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h; simp at hre
      have heq : 1 - complexReciprocalPath x = Complex.I * (x : ℂ) * complexReciprocalPath x := by
        dsimp [complexReciprocalPath]; field_simp [h1ix_ne]; ring
      rw [heq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hx0.le, norm_complexReciprocalPath_eq]; ring
    have hpl1 : ‖Complex.polylog 1 (complexReciprocalPath x)‖ ≤
        |Real.log x| + (Real.log 2 + Real.pi) := by
      rw [Complex.polylog_one_eq (norm_complexReciprocalPath_lt_one hx0), norm_neg]
      set z : ℂ := 1 - complexReciprocalPath x
      have hz_norm_le : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
        calc ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ ≤ |Real.log ‖z‖| + Real.pi := by
              rw [Complex.log_re, Complex.log_im]; linarith [Complex.abs_arg_le_pi z]
      have hsx_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsx_le : Real.sqrt (1 + x ^ 2) ≤ 2 := hs4 ▸ Real.sqrt_le_sqrt (by nlinarith [hx.2])
      have hlog_sqrt_nn : 0 ≤ Real.log (Real.sqrt (1 + x ^ 2)) :=
        Real.log_nonneg (by rw [Real.le_sqrt' (by norm_num)]; nlinarith)
      have hlog_sqrt_le : Real.log (Real.sqrt (1 + x ^ 2)) ≤ Real.log 2 :=
        Real.log_le_log hsx_pos hsx_le
      rw [h1mw_norm, Real.log_div hx0.ne' hsx_pos.ne'] at hz_norm_le
      linarith [abs_sub (Real.log x) (Real.log (Real.sqrt (1 + x ^ 2))),
        abs_of_nonneg hlog_sqrt_nn]
    have hpow3 : ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ 3 ≤ 8 * x ^ 3 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hnorm_L_two hx) 3).trans_eq (by ring)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_pow,
      show ‖(4 : ℂ)‖ = 4 by norm_num, Real.rpow_ofNat, pow_one, norm_mul,
      Real.norm_of_nonneg (pow_nonneg hx0.le 3), Real.norm_eq_abs]
    calc 4 * ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ 3 *
            ‖Complex.polylog 1 (complexReciprocalPath x)‖
        ≤ 4 * (8 * x ^ 3) * (|Real.log x| + (Real.log 2 + Real.pi)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow3 (by norm_num)) hpl1
            (norm_nonneg _) (by positivity)
      _ = 32 * (x ^ 3 * |Real.log x|) + 32 * (Real.log 2 + Real.pi) * x ^ 3 := by ring
  have hzeta_term : ∀ (C : ℝ) (j m : ℕ), 1 ≤ j → 2 ≤ m →
      Tendsto (fun x : ℝ ↦ (C : ℂ) * Complex.I * (Complex.log (1 + Complex.I * (x : ℂ))) ^ j *
        Complex.polylog (m : ℂ) (complexReciprocalPath x)) (𝓝[>] 0) (𝓝 0) := by
    intro C j m hj hm
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ |C| * (riemannZeta (m : ℂ)).re *
          ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ j) (𝓝[>] 0) (𝓝 0) := by
      simpa only [norm_zero, zero_pow (by omega : j ≠ 0), mul_zero] using
        ((hL_lim.norm.pow j).const_mul (|C| * (riemannZeta (m : ℂ)).re))
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ ?_) hlim
    have hb := norm_polylog_nat_le_zeta hm (norm_complexReciprocalPath_lt_one hx).le
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, norm_pow]
    calc |C| * ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ j *
            ‖Complex.polylog (m : ℂ) (complexReciprocalPath x)‖
        ≤ |C| * ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ j * (riemannZeta (m : ℂ)).re :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = |C| * (riemannZeta (m : ℂ)).re * ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ j := by ring
  have h4 : Tendsto (fun x : ℝ ↦ 24 * Complex.I * Complex.polylog 4 (complexReciprocalPath x))
      (𝓝[>] 0) (𝓝 (24 * Complex.I * riemannZeta 4)) := by
    have hs_real := Harmonic.hasSum_one_div_nat_add_one_pow (n := 4) (by norm_num)
    have htsum_zeta :
        (∑' n : ℕ, (1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (4 : ℂ))) = riemannZeta 4 := by
      have hc : HasSum (fun n : ℕ ↦ (1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (4 : ℂ)))
          (((riemannZeta 4).re : ℝ) : ℂ) := by
        refine (Complex.hasSum_ofReal.mpr hs_real).congr_fun fun n ↦ ?_
        rw [show (n + 1 : ℂ) ^ (4 : ℂ) = (n + 1 : ℂ) ^ (4 : ℕ) by norm_cast, one_pow]
        push_cast; ring
      rw [hc.tsum_eq, Harmonic.riemannZeta_four_re, riemannZeta_four]; push_cast; ring
    have hpl4 : Tendsto (fun x : ℝ ↦ Complex.polylog 4 (complexReciprocalPath x))
        (𝓝[>] 0) (𝓝 (riemannZeta 4)) := by
      rw [← htsum_zeta]; simp_rw [Complex.polylog_def]
      refine tendsto_tsum_of_dominated_convergence hs_real.summable
        (fun n ↦ (hw_lim.pow (n + 1)).div_const _) ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) n
      rw [norm_div, norm_pow, show (n + 1 : ℂ) ^ (4 : ℂ) = (n + 1 : ℂ) ^ (4 : ℕ) by norm_cast,
        norm_pow, show ‖(n + 1 : ℂ)‖ = ((n + 1 : ℕ) : ℝ) by exact_mod_cast Complex.norm_natCast _]
      push_cast
      exact div_le_div_of_nonneg_right
        (pow_le_one₀ (norm_nonneg _) (norm_complexReciprocalPath_lt_one hx).le) (by positivity)
    exact hpl4.const_mul (24 * Complex.I)
  rw [show (-24 * Complex.I * riemannZeta 4) =
      0 - 0 - 0 - 0 - (24 * Complex.I * riemannZeta 4) by ring]
  have hcomb := (((h0.sub h1).sub (hzeta_term 12 2 2 (by omega) (by omega))).sub
    (hzeta_term 24 1 3 (by omega) (by omega))).sub h4
  refine hcomb.congr fun _ ↦ ?_
  dsimp [complexLogFourthAntideriv]; simp only [pow_one]

private lemma tendsto_complexLogFourthAntideriv_atTop :
    Tendsto complexLogFourthAntideriv atTop (𝓝 0) := by
  have hnorm_L_rpow : ∀ {x : ℝ}, 2 ≤ x →
      ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ≤ 20 * x ^ (1 / 8 : ℝ) := fun {x} hx ↦ by
    have hx1 : 1 ≤ x := by linarith
    have hrpow1 : (1 : ℝ) ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hpi_le : Real.arctan x ≤ 4 * x ^ (1 / 8 : ℝ) := by
      linarith [Real.pi_le_four, Real.arctan_lt_pi_div_two x]
    exact (norm_complex_log_one_add_I_mul_le (by linarith)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (log_one_add_sq_le_rpow_eighth hx1) (by norm_num))
        hpi_le).trans_eq (by ring))
  have hL_pow_le : ∀ (j : ℕ) {x : ℝ}, j ≤ 4 → 2 ≤ x →
      ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ j ≤ (20 : ℝ) ^ j * x ^ (1 / 2 : ℝ) := by
    intro j x hj hx
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by positivity
    have hj4 : (j : ℝ) ≤ 4 := by exact_mod_cast hj
    calc ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ j
        ≤ (20 * x ^ (1 / 8 : ℝ)) ^ j := pow_le_pow_left₀ (norm_nonneg _) (hnorm_L_rpow hx) j
      _ = (20 : ℝ) ^ j * x ^ ((j : ℝ) / 8) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le]; congr 2; ring
      _ ≤ (20 : ℝ) ^ j * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
            (by positivity)
  have hw_le_half : ∀ {x : ℝ}, 2 ≤ x →
      ‖complexReciprocalPath x‖ ≤ 1 / 2 ∧ ‖complexReciprocalPath x‖ ≤ x⁻¹ := fun {x} hx ↦ by
    have hx0 : 0 < x := by positivity
    rw [norm_complexReciprocalPath_eq]
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsxx : x ≤ Real.sqrt (1 + x ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hx0.le]
      exact Real.sqrt_le_sqrt (by linarith)
    exact ⟨one_div_le_one_div_of_le (by norm_num) (hs4 ▸ Real.sqrt_le_sqrt (by nlinarith)),
      (one_div x) ▸ one_div_le_one_div_of_le hx0 hsxx⟩
  have hterm_zero : ∀ (C : ℝ) (j m : ℕ), j ≤ 3 → 1 ≤ m →
      Tendsto (fun x : ℝ ↦ (C : ℂ) * Complex.I * (Complex.log (1 + Complex.I * (x : ℂ))) ^ j *
        Complex.polylog (m : ℂ) (complexReciprocalPath x)) atTop (𝓝 0) := by
    intro C j m hj hm
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ (2 * |C| * (20 : ℝ) ^ j) * x ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 * |C| * (20 : ℝ) ^ j)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [Ici_mem_atTop (2 : ℝ)] with x (hx : 2 ≤ x)
    have hx0 : 0 < x := by positivity
    obtain ⟨hw_half, hw_inv⟩ := hw_le_half hx
    have hpl := (norm_polylog_pos_nat_le_two_mul_norm hm hw_half).trans
      (mul_le_mul_of_nonneg_left hw_inv (by norm_num))
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, norm_pow]
    have hmul := mul_le_mul_of_nonneg_left (hL_pow_le j (by omega) hx) (abs_nonneg C)
    have hrpow : x ^ (1 / 2 : ℝ) * x⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]; norm_num
    calc |C| * ‖Complex.log (1 + Complex.I * (x : ℂ))‖ ^ j *
            ‖Complex.polylog (m : ℂ) (complexReciprocalPath x)‖
        ≤ |C| * ((20 : ℝ) ^ j * x ^ (1 / 2 : ℝ)) * (2 * x⁻¹) :=
          mul_le_mul hmul hpl (norm_nonneg _) (by positivity)
      _ = (2 * |C| * (20 : ℝ) ^ j) * (x ^ (1 / 2 : ℝ) * x⁻¹) := by ring
      _ = (2 * |C| * (20 : ℝ) ^ j) * x ^ (-(1 / 2 : ℝ)) := by rw [hrpow]
  have h0 : Tendsto
      (fun x : ℝ ↦ -(Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (x : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ (20 : ℝ) ^ 4 * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul ((20 : ℝ) ^ 4)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [Ici_mem_atTop (2 : ℝ)] with x (hx : 2 ≤ x)
    have hx0 : 0 < x := by positivity
    rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact mul_rpow_neg_one hx0 (hL_pow_le 4 le_rfl hx)
  have h1 := hterm_zero 4 3 1 (by omega) le_rfl
  have h2 := hterm_zero 12 2 2 (by omega) (by omega)
  have h3 := hterm_zero 24 1 3 (by omega) (by omega)
  have h4 := hterm_zero 24 0 4 (by omega) (by omega)
  rw [show (0 : ℂ) = 0 - 0 - 0 - 0 - 0 by ring]
  have hcomb := (((h0.sub h1).sub h2).sub h3).sub h4
  refine hcomb.congr fun x ↦ ?_
  dsimp [complexLogFourthAntideriv]; push_cast; simp only [pow_one, pow_zero, mul_one]

/-- Exact complex evaluation
$\int_0^\infty \frac{\ln^4(1 + ix)}{x^2}\,dx = i\,24\zeta(4)$. -/
theorem integral_complex_log_one_add_I_mul_pow_four_div_sq :
    ∫ x in Set.Ioi (0 : ℝ), (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (x : ℂ) ^ 2 =
      Complex.I * (24 * riemannZeta 4) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT
    tendsto_complexLogFourthAntideriv_nhdsGT_zero
    (fun _ hx ↦ hasDerivAt_complexLogFourthAntideriv hx)
    integrableOn_complex_log_one_add_I_mul_pow_four_div_sq
    tendsto_complexLogFourthAntideriv_atTop]
  ring

/-- Vanishing of the real part
$\Re\left\{\int_0^\infty \frac{\ln^4(1 + ix)}{x^2}\,dx\right\} = 0$. -/
theorem eq_2_7 :
    (∫ x in Set.Ioi (0 : ℝ), (Complex.log (1 + Complex.I * (x : ℂ))) ^ 4 / (x : ℂ) ^ 2).re =
      0 := by
  rw [integral_complex_log_one_add_I_mul_pow_four_div_sq, riemannZeta_four,
    show (24 * ((Real.pi : ℂ) ^ 4 / 90)) = ((24 * (Real.pi ^ 4 / 90) : ℝ) : ℂ) by push_cast; ring,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### Closed-Form Evaluations of the Cotangent-Cosecant Logarithmic Integrals -/

/-- Closed-form evaluation
$\int_0^{\pi/2} x^2 \csc^2(x)\ln^2(\cos x)\,dx =
  \frac{\pi}{8}\zeta(3) + \frac{\pi^3}{6}\ln(2) + \frac{\pi}{3}\ln^3(2)$. -/
theorem lemma6_i :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 2 * (Real.sin x)⁻¹ ^ 2 * (Real.log (Real.cos x)) ^ 2 =
      Real.pi / 8 * (riemannZeta 3).re + Real.pi ^ 3 / 6 * Real.log 2 +
        Real.pi / 3 * (Real.log 2) ^ 3 := by
  rw [eq_2_4, eq_2_5, eq_2_6, eq_2_7]; ring

/-- Interval integrability of $x \cot(x)\ln^2(\cos x)$ on $[0, \pi / 2]$. -/
theorem intervalIntegrable_lemma6_ii :
    IntervalIntegrable (fun x : ℝ ↦ x * Real.cot x * (Real.log (Real.cos x)) ^ 2)
      MeasureTheory.volume (0 : ℝ) (Real.pi / 2) := by
  have h4 := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
    intervalIntegrable_lemma4_iv
  have hcot_meas : Measurable Real.cot := by rw [funext Real.cot_eq_cos_div_sin]; fun_prop
  have hm : Measurable (fun x : ℝ ↦ x * Real.cot x * (Real.log (Real.cos x)) ^ 2) :=
    (measurable_id.mul hcot_meas).mul ((Real.measurable_log.comp Real.measurable_cos).pow_const 2)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
  refine (h4.norm.const_mul (Real.pi / 2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [show x * Real.cot x * (Real.log (Real.cos x)) ^ 2 =
      x * (Real.cot x * (Real.log (Real.cos x)) ^ 2) by ring,
    norm_mul, Real.norm_of_nonneg hx.1.le]
  exact mul_le_mul_of_nonneg_right hx.2.le (norm_nonneg _)

/-- Closed-form evaluation
$\int_0^{\pi/2} x \cot(x)\ln^2(\cos x)\,dx =
  -\frac{3\pi}{16}\zeta(3) + \frac{\pi^3}{24}\ln(2) + \frac{\pi}{6}\ln^3(2)$. -/
theorem lemma6_ii :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x * Real.cot x * (Real.log (Real.cos x)) ^ 2 =
      -3 * Real.pi / 16 * (riemannZeta 3).re + Real.pi ^ 3 / 24 * Real.log 2 +
        Real.pi / 6 * (Real.log 2) ^ 3 := by
  let K : ℝ → ℝ := fun x ↦ 1 / 2 * x ^ 2 * Real.cot x * (Real.log (Real.cos x)) ^ 2
  let K' : ℝ → ℝ := fun x ↦
    x * Real.cot x * (Real.log (Real.cos x)) ^ 2 -
      1 / 2 * (x ^ 2 * (Real.sin x)⁻¹ ^ 2 * (Real.log (Real.cos x)) ^ 2) -
      x ^ 2 * Real.log (Real.cos x)
  have hd : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt K (K' x) x := fun x hx ↦ by
    have hs : Real.sin x ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])).ne'
    have hc : Real.cos x ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩).ne'
    have hd_half_sq : HasDerivAt (fun t : ℝ ↦ 1 / 2 * t ^ 2) x x :=
      ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by push_cast; ring)
    have hd_cot : HasDerivAt Real.cot (-((Real.sin x)⁻¹ ^ 2)) x := by
      have hq : HasDerivAt (fun t : ℝ ↦ Real.cos t / Real.sin t) (-((Real.sin x)⁻¹ ^ 2)) x :=
        ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs).congr_deriv
          (by rw [inv_pow]; field_simp [hs]; linarith [Real.sin_sq_add_cos_sq x])
      exact hq.congr_of_eventuallyEq (Eventually.of_forall Real.cot_eq_cos_div_sin)
    have hd_log_sq : HasDerivAt (fun t : ℝ ↦ (Real.log (Real.cos t)) ^ 2)
        (-2 * Real.sin x / Real.cos x * Real.log (Real.cos x)) x :=
      (((Real.hasDerivAt_cos x).log hc).pow 2).congr_deriv (by push_cast; field_simp [hc])
    exact ((hd_half_sq.mul hd_cot).mul hd_log_sq).congr_deriv
      (by dsimp [K']; rw [Real.cot_eq_cos_div_sin]; field_simp [hs, hc]; ring)
  have ha : Tendsto K (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ Real.pi / 4 * (x * |Real.cos x| * (Real.log (Real.cos x)) ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt
          (fun x : ℝ ↦ Real.pi / 4 * (x * |Real.cos x| * (Real.log (Real.cos x)) ^ 2)) 0 :=
        continuousAt_const.mul ((continuousAt_id.mul Real.continuous_cos.continuousAt.abs).mul
          (((Real.continuousAt_log (by rw [Real.cos_zero]; exact one_ne_zero)).comp
            Real.continuous_cos.continuousAt).pow 2))
      simpa only [zero_mul, Real.cos_zero, Real.log_one, zero_pow (by omega : 2 ≠ 0), mul_zero]
        using hc.continuousWithinAt.tendsto
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
      (eventually_of_mem (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)) fun x hx ↦ ?_)
      hlim
    have hs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hs_lower : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx.1.le hx.2.le
    have hquot : x / Real.sin x ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hs]
      have hmul : Real.pi / 2 * (2 / Real.pi * x) = x := by field_simp [Real.pi_ne_zero]
      nlinarith [Real.pi_pos]
    rw [Real.norm_eq_abs]; dsimp [K]
    rw [Real.cot_eq_cos_div_sin, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (sq_pos_of_pos hx.1),
      abs_div, abs_of_pos hs, abs_of_nonneg (sq_nonneg (Real.log (Real.cos x)))]
    calc 1 / 2 * x ^ 2 * (|Real.cos x| / Real.sin x) * (Real.log (Real.cos x)) ^ 2
        = 1 / 2 * (x / Real.sin x) * (x * |Real.cos x| * (Real.log (Real.cos x)) ^ 2) := by ring
      _ ≤ 1 / 2 * (Real.pi / 2) * (x * |Real.cos x| * (Real.log (Real.cos x)) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquot (by norm_num))
            (mul_nonneg (mul_nonneg hx.1.le (abs_nonneg _)) (sq_nonneg _))
      _ = Real.pi / 4 * (x * |Real.cos x| * (Real.log (Real.cos x)) ^ 2) := by ring
  have hb : Tendsto K (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have hcos_gt : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.cos ?_ ?_
      · simpa only [Real.cos_pi_div_two] using
          (Real.continuous_cos.continuousAt (x := Real.pi / 2)).continuousWithinAt.tendsto
      · filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with x hx
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hfactor1 : Tendsto (fun x : ℝ ↦ 1 / 2 * x ^ 2 / Real.sin x)
        (𝓝[<] (Real.pi / 2)) (𝓝 (1 / 2 * (Real.pi / 2) ^ 2 / 1)) := by
      have hc : ContinuousAt (fun x : ℝ ↦ 1 / 2 * x ^ 2 / Real.sin x) (Real.pi / 2) :=
        (continuousAt_const.mul (continuousAt_id.pow 2)).div
          Real.continuous_sin.continuousAt (by rw [Real.sin_pi_div_two]; exact one_ne_zero)
      simpa only [Real.sin_pi_div_two] using hc.continuousWithinAt.tendsto
    have hfactor2 : Tendsto (fun x : ℝ ↦ Real.cos x * (Real.log (Real.cos x)) ^ 2)
        (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
      refine ((tendsto_rpow_mul_log_pow_nhdsGT_zero (a := 1) zero_lt_one
        (k := 2) (by norm_num)).comp hcos_gt).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with x _
      simp only [Function.comp_apply, Real.rpow_one]
    have hprod := hfactor1.mul hfactor2
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with x _
    dsimp [K]; rw [Real.cot_eq_cos_div_sin]; ring
  have hint_a := intervalIntegrable_lemma6_ii
  have hint_b := intervalIntegrable_lemma6_i.const_mul (1 / 2)
  have hint_c := intervalIntegrable_pow_mul_log_cos 2
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by positivity : (0 : ℝ) < Real.pi / 2) hd ((hint_a.sub hint_b).sub hint_c) ha hb
  dsimp [K'] at hibp
  rw [intervalIntegral.integral_sub (hint_a.sub hint_b) hint_c,
    intervalIntegral.integral_sub hint_a hint_b, intervalIntegral.integral_const_mul,
    sub_zero] at hibp
  have hrel : ∫ x in (0 : ℝ)..(Real.pi / 2), x * Real.cot x * (Real.log (Real.cos x)) ^ 2 =
      1 / 2 * (∫ x in (0 : ℝ)..(Real.pi / 2),
          x ^ 2 * (Real.sin x)⁻¹ ^ 2 * (Real.log (Real.cos x)) ^ 2) +
        ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 2 * Real.log (Real.cos x) := by linarith
  rw [hrel, lemma6_i, lemma3_vi]; ring

end Papers.arxiv_2510_15008
