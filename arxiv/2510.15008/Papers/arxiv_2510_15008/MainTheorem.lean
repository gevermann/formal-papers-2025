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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2510_15008.CubicLogTrigIntegrals
import Papers.arxiv_2510_15008.FourierLogTrig
import Papers.arxiv_2510_15008.GeneratingAndLogMoments
import Papers.arxiv_2510_15008.LowerWeightAndCotangent
import Papers.arxiv_2510_15008.PolylogLogTrigIntegrals
import Papers.arxiv_2510_15008.RealLogTrigReductions
import Papers.arxiv_2510_15008.WeightFiveLogTrigIntegrals

/-!
# Main Theorem: Six Weight-$5$ Apéry-like Series Evaluations

This module formalizes Section 3 (*The Main Series and their Proofs*) of Jorge Antonio González
Layja, *Evaluating Six Apéry-like Series of Weight $5$*, `arXiv:2510.15008v1`, under standard Lean
axioms on canonical shared carriers (`harmonic`, `Harmonic.genHarmonic`, `Nat.centralBinom`,
`riemannZeta`, `MultipleZeta.polylog`, `Real.arcsin`, `Real.sin`, `Real.cos`, `Real.tan`,
`Real.cot`, and `Real.log`).

## Main declarations

- `Papers.arxiv_2510_15008.summable_main_theorem_i`,
  `Papers.arxiv_2510_15008.summable_main_theorem_ii`,
  `Papers.arxiv_2510_15008.summable_main_theorem_iii`,
  `Papers.arxiv_2510_15008.summable_main_theorem_iv`,
  `Papers.arxiv_2510_15008.summable_main_theorem_v`,
  `Papers.arxiv_2510_15008.summable_main_theorem_vi`,
  `Papers.arxiv_2510_15008.summable_four_pow_div_pow_five_centralBinom`: unconditional
  summability of the six weight-$5$ Apéry-like series and the auxiliary series
  $\sum_{k=1}^\infty \frac{4^k}{k^5 \binom{2k}{k}}$.
- `Papers.arxiv_2510_15008.eq_3_1`, `Papers.arxiv_2510_15008.eq_3_2`,
  `Papers.arxiv_2510_15008.eq_3_3`: Equations `(3.1)`–`(3.3)` reducing the second main
  series via $\int_0^1 \frac{\arcsin^4(x)}{x}\,dx$ and $\sum_{k=1}^\infty \frac{4^k}{k^5
  \binom{2k}{k}}$.
- `Papers.arxiv_2510_15008.main_theorem_i`, `Papers.arxiv_2510_15008.main_theorem_ii`,
  `Papers.arxiv_2510_15008.main_theorem_iii`, `Papers.arxiv_2510_15008.main_theorem_iv`,
  `Papers.arxiv_2510_15008.main_theorem_v`, `Papers.arxiv_2510_15008.main_theorem_vi`,
  `Papers.arxiv_2510_15008.main_theorem`: closed-form evaluations `(i)`–`(vi)` of the six
  weight-$5$ Apéry-like harmonic series.
- `Papers.arxiv_2510_15008.aperyHarmonicSeries_main_i`,
  `Papers.arxiv_2510_15008.aperyHarmonicSeries_main_ii`,
  `Papers.arxiv_2510_15008.aperyHarmonicSeries_main_iii`,
  `Papers.arxiv_2510_15008.aperyHarmonicSeries_main_iv`,
  `Papers.arxiv_2510_15008.aperyHarmonicSeries_main_v`,
  `Papers.arxiv_2510_15008.aperyHarmonicSeries_main_vi`,
  `Papers.arxiv_2510_15008.aperyWeight_main_series`: specializations of `aperyHarmonicSeries`
  and verification that each has `aperyWeight ms n = 5`.

## Source correspondence

- `main.tex` (`arXiv:2510.15008v1`), Section 3:
  - Main Theorem `(i)` (`main.tex:393-394,409-420`): `summable_main_theorem_i`,
    `main_theorem_i`, `aperyHarmonicSeries_main_i`
  - Equation `(3.1)` (`\label{3.1}`, `main.tex:422-426`): `eq_3_1`
  - Equation `(3.2)` (`\label{3.2}`, `main.tex:427-431`): `eq_3_2`
  - Equation `(3.3)` (`\label{3.3}`, `main.tex:432-438`):
    `summable_four_pow_div_pow_five_centralBinom`, `eq_3_3`
  - Main Theorem `(ii)` (`main.tex:395-396,439-441`): `summable_main_theorem_ii`,
    `main_theorem_ii`, `aperyHarmonicSeries_main_ii`
  - Main Theorem `(iii)` (`main.tex:397-398,443-447`): `summable_main_theorem_iii`,
    `main_theorem_iii`, `aperyHarmonicSeries_main_iii`
  - Main Theorem `(iv)` (`main.tex:399-400,449-455`): `summable_main_theorem_iv`,
    `main_theorem_iv`, `aperyHarmonicSeries_main_iv`
  - Main Theorem `(v)` (`main.tex:401-402,457-463`): `summable_main_theorem_v`,
    `main_theorem_v`, `aperyHarmonicSeries_main_v`
  - Main Theorem `(vi)` (`main.tex:403-404,465-471`): `summable_main_theorem_vi`,
    `main_theorem_vi`, `aperyHarmonicSeries_main_vi`
  - Bundled Main Theorem (`main.tex:391-406`): `main_theorem`, `aperyWeight_main_series`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15008

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Unconditional Summability of the Weight-$5$ Series -/

/-- Unconditional summability of $\sum_{k=1}^\infty \frac{4^k H_k^{(3)}}{k^2 \binom{2k}{k}}$. -/
theorem summable_main_theorem_i :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) :=
  (summable_aperyHarmonicTerm [3] (fun m hm ↦ by
    simp only [List.mem_singleton] at hm; omega) (by norm_num : 2 ≤ 2)).congr fun k ↦ by
      simp only [aperyHarmonicTerm_apply, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]

/-- Unconditional summability of $\sum_{k=1}^\infty \frac{4^k H_k^{(2)}}{k^3 \binom{2k}{k}}$. -/
theorem summable_main_theorem_ii :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) :=
  (summable_aperyHarmonicTerm [2] (fun m hm ↦ by
    simp only [List.mem_singleton] at hm; omega) (by norm_num : 2 ≤ 3)).congr fun k ↦ by
      simp only [aperyHarmonicTerm_apply, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]

/-- Unconditional summability of $\sum_{k=1}^\infty \frac{4^k H_k^2}{k^3 \binom{2k}{k}}$. -/
theorem summable_main_theorem_iii :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 2 /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) :=
  (summable_aperyHarmonicTerm [1, 1] (fun m hm ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega)
    (by norm_num : 2 ≤ 3)).congr fun k ↦ by
      simp only [aperyHarmonicTerm_apply, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Nat.cast_one, Harmonic.genHarmonic_one, Nat.cast_add]
      ring

/-- Unconditional summability of $\sum_{k=1}^\infty \frac{4^k H_k}{k^4 \binom{2k}{k}}$. -/
theorem summable_main_theorem_iv :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
        (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ))) :=
  (summable_aperyHarmonicTerm [1] (fun m hm ↦ by
    simp only [List.mem_singleton] at hm; omega) (by norm_num : 2 ≤ 4)).congr fun k ↦ by
      simp only [aperyHarmonicTerm_apply, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Nat.cast_one, Harmonic.genHarmonic_one, Nat.cast_add]

/-- Unconditional summability of
$\sum_{k=1}^\infty \frac{4^k H_k H_k^{(2)}}{k^2 \binom{2k}{k}}$. -/
theorem summable_main_theorem_v :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) * Harmonic.genHarmonic (k + 1) 2 /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) :=
  (summable_aperyHarmonicTerm [1, 2] (fun m hm ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega)
    (by norm_num : 2 ≤ 2)).congr fun k ↦ by
      simp only [aperyHarmonicTerm_apply, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Nat.cast_one, Nat.cast_ofNat, Harmonic.genHarmonic_one,
        Nat.cast_add]
      ring

/-- Unconditional summability of $\sum_{k=1}^\infty \frac{4^k H_k^3}{k^2 \binom{2k}{k}}$. -/
theorem summable_main_theorem_vi :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 3 /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) :=
  (summable_aperyHarmonicTerm [1, 1, 1] (fun m hm ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega)
    (by norm_num : 2 ≤ 2)).congr fun k ↦ by
      simp only [aperyHarmonicTerm_apply, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Nat.cast_one, Harmonic.genHarmonic_one, Nat.cast_add]
      ring

/-- Unconditional summability of $\sum_{k=1}^\infty \frac{4^k}{k^5 \binom{2k}{k}}$. -/
theorem summable_four_pow_div_pow_five_centralBinom :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 5 * (Nat.centralBinom (k + 1) : ℝ))) :=
  (summable_aperyHarmonicTerm [] (fun _ hm ↦ False.elim (List.not_mem_nil hm))
    (by norm_num : 2 ≤ 5)).congr fun k ↦ by
      simp only [aperyHarmonicTerm_apply, List.map_nil, List.prod_nil, mul_one, Nat.cast_add,
        Nat.cast_one]

/-! ### Series-Integral Exchange and Change-of-Variables Helpers -/

private lemma integral_Ioo_tsum_of_nonneg (F : ℕ → ℝ → ℝ)
    (hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo (0 : ℝ) 1))
    (hF_nn : ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ F k x)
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

private lemma integral_Ioo_tsum_of_nonpos (F : ℕ → ℝ → ℝ)
    (hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo (0 : ℝ) 1))
    (hF_np : ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, F k x ≤ 0)
    (hsum : Summable (fun k : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1, F k x)) :
    ∫ x in Ioo (0 : ℝ) 1, ∑' k : ℕ, F k x = ∑' k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x := by
  have hswap := integral_Ioo_tsum_of_nonneg (fun k x ↦ -F k x)
    (fun k ↦ (hF_int k).neg) (fun k x hx ↦ neg_nonneg.mpr (hF_np k x hx))
    (by simp_rw [integral_neg]; exact hsum.neg)
  have hfun : (fun x : ℝ ↦ ∑' k : ℕ, -F k x) = fun x : ℝ ↦ -(∑' k : ℕ, F k x) := by
    ext x; exact tsum_neg
  rw [hfun, integral_neg] at hswap
  simp_rw [integral_neg, tsum_neg] at hswap
  linarith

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

private lemma image_sin_sq_Ioo :
    (fun t : ℝ ↦ (Real.sin t) ^ 2) '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
  ext x; simp only [mem_image, mem_Ioo]
  refine ⟨?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hs0 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
    have hs1 : Real.sin t < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], ht1.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ ht1
    exact ⟨sq_pos_of_pos hs0, by nlinarith⟩
  · have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hs1 : Real.sqrt x < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hx0.le hx1
    exact ⟨Real.arcsin (Real.sqrt x),
      ⟨Real.arcsin_pos.mpr hs0, Real.arcsin_lt_pi_div_two.mpr hs1⟩,
      by rw [Real.sin_arcsin (by linarith) hs1.le, Real.sq_sqrt hx0.le]⟩

private lemma injOn_sin_sq_Ioo :
    InjOn (fun t : ℝ ↦ (Real.sin t) ^ 2) (Ioo (0 : ℝ) (Real.pi / 2)) := by
  intro t₁ ht₁ t₂ ht₂ hsq
  have hs₁ : 0 < Real.sin t₁ :=
    Real.sin_pos_of_pos_of_lt_pi ht₁.1 (by linarith [ht₁.2, Real.pi_pos])
  have hs₂ : 0 < Real.sin t₂ :=
    Real.sin_pos_of_pos_of_lt_pi ht₂.1 (by linarith [ht₂.2, Real.pi_pos])
  exact injOn_sin_Ioo ht₁ ht₂ (by nlinarith [show (Real.sin t₁) ^ 2 = (Real.sin t₂) ^ 2 from hsq])

private lemma hasDerivWithinAt_sin_sq_Ioo :
    ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt (fun u : ℝ ↦ (Real.sin u) ^ 2) (2 * Real.sin t * Real.cos t)
        (Ioo (0 : ℝ) (Real.pi / 2)) t :=
  fun t _ ↦ (((Real.hasDerivAt_sin t).pow 2).congr_deriv (by ring)).hasDerivWithinAt

private lemma integral_Ioo_sin_sq_subst (f g : ℝ → ℝ) (c : ℝ)
    (hfg : ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2),
      0 < Real.sin t → 0 < Real.cos t → 1 - (Real.sin t) ^ 2 = (Real.cos t) ^ 2 →
      Real.sqrt ((Real.sin t) ^ 2) = Real.sin t →
      Real.sqrt (1 - (Real.sin t) ^ 2) = Real.cos t →
      Real.arcsin (Real.sin t) = t →
      (2 * Real.sin t * Real.cos t) * f ((Real.sin t) ^ 2) = c * g t) :
    ∫ x in Ioo (0 : ℝ) 1, f x = c * ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
  rw [← image_sin_sq_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hasDerivWithinAt_sin_sq_Ioo injOn_sin_sq_Ioo,
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have h1 : 1 - (Real.sin t) ^ 2 = (Real.cos t) ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
  rw [abs_of_pos (by positivity), smul_eq_mul]
  exact hfg t ht hs hc h1 (Real.sqrt_sq hs.le) (by rw [h1, Real.sqrt_sq hc.le])
    (Real.arcsin_sin (by linarith [ht.1, Real.pi_pos]) ht.2.le)

private lemma tsum_lemma1_i_mul {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (g : ℝ) :
    (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) * (x ^ k * g)) =
      2 * Real.arcsin (Real.sqrt x) / (Real.sqrt x * Real.sqrt (1 - x)) * g := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hs_lt : |Real.sqrt x| < 1 := by
    rw [abs_of_pos hs_pos, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hx.1.le hx.2
  have hhs := (hasSum_lemma1_i hs_lt).mul_left (g / Real.sqrt x)
  have hcongr : (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) * (x ^ k * g)) =
      ∑' k : ℕ, (g / Real.sqrt x) *
        ((4 : ℝ) ^ (k + 1) * (Real.sqrt x) ^ (2 * (k + 1) - 1) /
          (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ))) := by
    refine tsum_congr fun k ↦ ?_
    have hpow : x ^ k = (Real.sqrt x) ^ (2 * k) := by rw [pow_mul, Real.sq_sqrt hx.1.le]
    rw [hpow, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ]
    field_simp [hs_pos.ne']; ring
  rw [hcongr, hhs.tsum_eq, Real.sq_sqrt hx.1.le]; ring

private lemma tsum_lemma1_ii_mul {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (g : ℝ) :
    (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) * (x ^ k * g)) =
      2 * (Real.arcsin (Real.sqrt x)) ^ 2 / x * g := by
  have hs_abs : |Real.sqrt x| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg x), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx.2.le
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hhs := (hasSum_lemma1_ii hs_abs).mul_left (g / x)
  have hcongr : (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) * (x ^ k * g)) =
      ∑' k : ℕ, (g / x) *
        ((4 : ℝ) ^ (k + 1) * (Real.sqrt x) ^ (2 * (k + 1)) /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) := by
    refine tsum_congr fun k ↦ ?_
    rw [pow_mul, Real.sq_sqrt hx.1.le, pow_succ]
    field_simp [hx_ne]; ring
  rw [hcongr, hhs.tsum_eq]; ring

private lemma integral_arcsin_sqrt_mul_log_pow (p q : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1,
        2 * Real.arcsin (Real.sqrt x) / (Real.sqrt x * Real.sqrt (1 - x)) *
          ((Real.log x) ^ p * (Real.log (1 - x)) ^ q) =
      2 ^ (p + q + 2) * ∫ t in (0 : ℝ)..(Real.pi / 2),
        t * (Real.log (Real.sin t)) ^ p * (Real.log (Real.cos t)) ^ q := by
  refine integral_Ioo_sin_sq_subst _ _ (2 ^ (p + q + 2)) fun t _ hs hc h1 hsq_s hsq_c harc ↦ ?_
  rw [hsq_s, harc, hsq_c, Real.log_pow, h1, Real.log_pow, mul_pow, mul_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ (p + q + 2) = 4 * (2 : ℝ) ^ p * (2 : ℝ) ^ q := by
    rw [pow_add, pow_add]; norm_num; ring
  rw [hpow]; field_simp [hs.ne', hc.ne']; ring

private lemma intervalIntegrable_arcsin_pow_four_div :
    IntervalIntegrable (fun x : ℝ ↦ (Real.arcsin x) ^ 4 / x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine (integrableOn_const (C := (Real.pi / 2) ^ 4) (hs := measure_Ioo_lt_top.ne)).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have ha0 : 0 ≤ Real.arcsin x := (Real.arcsin_pos.mpr hx.1).le
  have ha_le : Real.arcsin x ≤ Real.pi / 2 := (Real.arcsin_lt_pi_div_two.mpr hx.2).le
  have hmul_sin := Real.mul_le_sin ha0 ha_le
  rw [Real.sin_arcsin (by linarith [hx.1]) hx.2.le] at hmul_sin
  have ha_lin : Real.arcsin x ≤ Real.pi / 2 * x := by
    have : Real.pi / 2 * (2 / Real.pi * Real.arcsin x) = Real.arcsin x := by
      field_simp [Real.pi_ne_zero]
    nlinarith [Real.pi_pos]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg ha0 4) hx.1.le)]
  calc (Real.arcsin x) ^ 4 / x
      = (Real.arcsin x / x) * (Real.arcsin x) ^ 3 := by ring
    _ ≤ (Real.pi / 2) * (Real.pi / 2) ^ 3 :=
        mul_le_mul ((div_le_iff₀ hx.1).mpr ha_lin)
          (pow_le_pow_left₀ ha0 ha_le 3) (pow_nonneg ha0 3) (by positivity)
    _ = (Real.pi / 2) ^ 4 := by ring

private lemma tendsto_pow_mul_log_sin_pow_nhdsGT_zero {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    Tendsto (fun u : ℝ ↦ u ^ m * (Real.log (Real.sin u)) ^ p) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let a : ℝ := (m : ℝ) / (p : ℝ)
  have ha : 0 < a := by positivity
  have hlim1 : Tendsto (fun u : ℝ ↦ |Real.log (2 / Real.pi)| * u ^ a) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((continuousAt_id (x := (0 : ℝ))).rpow_const
      (Or.inr ha.le)).const_mul |Real.log (2 / Real.pi)|
    simpa [Real.zero_rpow ha.ne'] using h0.continuousWithinAt (s := Ioi 0).tendsto
  have hlim2 : Tendsto (fun u : ℝ ↦ u ^ a * Real.log u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero ha
  have hpow : Tendsto
      (fun u : ℝ ↦ (|Real.log (2 / Real.pi)| * u ^ a + ‖u ^ a * Real.log u‖) ^ p)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : p ≠ 0)] using (hlim1.add hlim2.norm).pow p
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (0 : ℝ) 1 ∧ u ≤ Real.pi / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity : (0 : ℝ) < Real.pi / 2))]
      with u hu
    exact ⟨⟨hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩, (hu.2.trans_le (min_le_right _ _)).le⟩
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
    (hev.mono fun u ⟨hu_Ioo, hu_pi⟩ ↦ ?_) hpow
  have hs_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu_Ioo.1 (by linarith [Real.pi_pos])
  have hlog_ge : Real.log (2 / Real.pi * u) ≤ Real.log (Real.sin u) :=
    Real.log_le_log (mul_pos (div_pos two_pos Real.pi_pos) hu_Ioo.1)
      (Real.mul_le_sin hu_Ioo.1.le hu_pi)
  have habs_log : |Real.log (Real.sin u)| ≤ |Real.log (2 / Real.pi)| + |Real.log u| := by
    rw [abs_of_nonpos (Real.log_nonpos hs_pos.le (Real.sin_le_one u)),
      Real.log_mul (div_pos two_pos Real.pi_pos).ne' hu_Ioo.1.ne'] at *
    linarith [neg_le_abs (Real.log (2 / Real.pi)), neg_le_abs (Real.log u)]
  have huap : (u ^ a) ^ p = u ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_Ioo.1.le, div_mul_cancel₀ _ (by positivity),
      Real.rpow_natCast]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hu_Ioo.1 m), abs_pow, Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_Ioo.1 a)]
  calc u ^ m * |Real.log (Real.sin u)| ^ p
      ≤ (u ^ a) ^ p * (|Real.log (2 / Real.pi)| + |Real.log u|) ^ p := by
        rw [huap]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs_log p)
          (pow_nonneg hu_Ioo.1.le m)
    _ = (|Real.log (2 / Real.pi)| * u ^ a + u ^ a * |Real.log u|) ^ p := by
        rw [← mul_pow]; congr 1; ring

/-! ### Section 3 Equations `(3.1)`--`(3.3)` -/

/-- Equation `(3.1)`:
$$\frac{3}{4}\sum_{k=1}^{\infty}\frac{4^k H_k^{(2)}}{k^3 \binom{2k}{k}}
  - \frac{3}{4}\sum_{k=1}^{\infty}\frac{4^k}{k^5 \binom{2k}{k}}
  = \int_0^1 \frac{\arcsin^4(x)}{x}\,dx.$$ -/
theorem eq_3_1 :
    3 / 4 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) -
      3 / 4 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 5 * (Nat.centralBinom (k + 1) : ℝ))) =
      ∫ x in (0 : ℝ)..1, (Real.arcsin x) ^ 4 / x := by
  let F : ℕ → ℝ → ℝ := fun k x ↦
    3 / 2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic k 2 /
      (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * k + 1))
  have hF_split : ∀ k : ℕ, ∀ x : ℝ,
      F k x =
        3 / 2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
            (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * k + 1)) -
          3 / 2 * ((4 : ℝ) ^ (k + 1) /
            (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * k + 1)) := by
    intro k x
    rw [Harmonic.genHarmonic_succ k 2]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Real.rpow_neg hk1.le, ← one_div]; norm_cast
    rw [hrpow]
    have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
    dsimp [F]; field_simp [hk1.ne', hcb]; ring
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo (0 : ℝ) 1) := fun k ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) 0 1)
  have hF_nn : ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ F k x := fun k x hx ↦ by
    dsimp [F]
    have hcb : (0 : ℝ) < (Nat.centralBinom (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.centralBinom_pos (k + 1))
    have hgh := Harmonic.genHarmonic_nonneg k 2
    have hx0 : 0 < x := hx.1
    positivity
  have hF_eval : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x =
      3 / 4 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
          (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) -
        3 / 4 * ((4 : ℝ) ^ (k + 1) /
          (((k + 1 : ℕ) : ℝ) ^ 5 * (Nat.centralBinom (k + 1) : ℝ))) := fun k ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have heq : (∫ x in (0 : ℝ)..1, F k x) =
        (3 / 2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic k 2 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)))) *
            ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [F]; ring
    rw [heq, integral_pow, one_pow, zero_pow (by omega), sub_zero,
      show ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Harmonic.genHarmonic_succ k 2]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Real.rpow_neg hk1.le, ← one_div]; norm_cast
    rw [hrpow]
    have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
    field_simp [hk1.ne', hcb]; ring
  have hs1 := summable_main_theorem_ii.mul_left (3 / 4)
  have hs2 := summable_four_pow_div_pow_five_centralBinom.mul_left (3 / 4)
  have hswap := integral_Ioo_tsum_of_nonneg F hF_int hF_nn (by simp_rw [hF_eval]; exact hs1.sub hs2)
  have htsum_pt : ∀ x ∈ Ioo (0 : ℝ) 1, (∑' k : ℕ, F k x) = (Real.arcsin x) ^ 4 / x := by
    intro x hx
    have hx_abs : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
    have hhs := (hasSum_lemma1_iii hx_abs).mul_left x⁻¹
    have hcongr : (∑' k : ℕ, F k x) = ∑' k : ℕ,
        x⁻¹ * (3 / 2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
            (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * (k + 1))) -
          3 / 2 * ((4 : ℝ) ^ (k + 1) /
            (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * (k + 1)))) := by
      refine tsum_congr fun k ↦ ?_
      rw [hF_split k x, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      field_simp [hx.1.ne']; ring
    rw [hcongr, hhs.tsum_eq, div_eq_inv_mul]
  have hlhs : 3 / 4 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) -
      3 / 4 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 5 * (Nat.centralBinom (k + 1) : ℝ))) =
      ∑' k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x := by
    simp_rw [hF_eval]; rw [hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left]
  rw [hlhs, ← hswap, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo htsum_pt

/-- Equation `(3.2)`:
$$\int_0^1 \frac{\arcsin^4(x)}{x}\,dx = -4\int_0^{\pi/2} x^3 \ln(\sin x)\,dx.$$ -/
theorem eq_3_2 :
    ∫ x in (0 : ℝ)..1, (Real.arcsin x) ^ 4 / x =
      -4 * ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 3 * Real.log (Real.sin x) := by
  have hsub : ∫ x in (0 : ℝ)..1, (Real.arcsin x) ^ 4 / x =
      ∫ u in (0 : ℝ)..(Real.pi / 2), u ^ 4 * Real.cos u / Real.sin u := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← image_sin_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) injOn_sin_Ioo,
      intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    rw [abs_of_pos hc, smul_eq_mul, Real.arcsin_sin (by linarith [hu.1, Real.pi_pos]) hu.2.le]
    ring
  have hint_cot : IntervalIntegrable (fun u : ℝ ↦ u ^ 4 * Real.cos u / Real.sin u)
      volume 0 (Real.pi / 2) := by
    have hpull := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      intervalIntegrable_arcsin_pow_four_div
    rw [← image_sin_Ioo, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) injOn_sin_Ioo] at hpull
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
    refine IntegrableOn.congr_fun hpull (fun u hu ↦ ?_) measurableSet_Ioo
    have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    rw [abs_of_pos hc, smul_eq_mul, Real.arcsin_sin (by linarith [hu.1, Real.pi_pos]) hu.2.le]
    ring
  let f : ℝ → ℝ := fun u ↦ u ^ 4 * Real.log (Real.sin u)
  let f' : ℝ → ℝ := fun u ↦
    4 * (u ^ 3 * Real.log (Real.sin u)) + u ^ 4 * Real.cos u / Real.sin u
  have hd : ∀ u ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt f (f' u) u := fun u hu ↦ by
    have hs : Real.sin u ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])).ne'
    exact ((hasDerivAt_pow 4 u).mul
      (((Real.hasDerivAt_sin u).log hs).congr_deriv rfl)).congr_deriv (by dsimp [f']; ring)
  have hint1 := (intervalIntegrable_pow_mul_log_sin 3).const_mul (4 : ℝ)
  have hb : Tendsto f (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have hc : ContinuousAt f (Real.pi / 2) := (continuousAt_id.pow 4).mul
      ((Real.continuousAt_log (by rw [Real.sin_pi_div_two]; exact one_ne_zero)).comp
        Real.continuous_sin.continuousAt)
    exact (show f (Real.pi / 2) = 0 by simp [f]) ▸ hc.continuousWithinAt.tendsto
  have ha : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [f, pow_one] using
      tendsto_pow_mul_log_sin_pow_nhdsGT_zero (m := 4) (p := 1) (by omega) le_rfl
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by positivity : (0 : ℝ) < Real.pi / 2) hd (hint1.add hint_cot) ha hb
  dsimp [f'] at hibp
  rw [intervalIntegral.integral_add hint1 hint_cot, intervalIntegral.integral_const_mul,
    sub_zero] at hibp
  linarith

/-- Equation `(3.3)`:
$$\sum_{k=1}^{\infty}\frac{4^k}{k^5 \binom{2k}{k}}
  = -\frac{16}{3}\int_0^{\pi/2} x\ln^3(\sin x)\,dx.$$ -/
theorem eq_3_3 :
    (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 5 * (Nat.centralBinom (k + 1) : ℝ))) =
      -16 / 3 * ∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 3 := by
  let G : ℕ → ℝ → ℝ := fun k x ↦
    (4 * ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)))) *
      (x ^ (2 * k + 1) * (Real.log x) ^ 2)
  have hG_int : ∀ k : ℕ, IntegrableOn (G k) (Ioo (0 : ℝ) 1) := fun k ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((intervalIntegrable_pow_mul_log_pow (2 * k + 1) 2).const_mul _)
  have hG_nn : ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ G k x := fun k x hx ↦ by
    dsimp [G]
    have hcb : (0 : ℝ) < (Nat.centralBinom (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.centralBinom_pos (k + 1))
    have hx0 : 0 < x := hx.1
    positivity
  have hG_eval : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, G k x =
      (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 5 * (Nat.centralBinom (k + 1) : ℝ)) := fun k ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [G]; rw [intervalIntegral.integral_const_mul, integral_pow_mul_log_pow (2 * k + 1) 2]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
    have hpow : (((2 * k + 1 : ℕ) : ℝ) + 1) ^ (2 + 1) = 8 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
      push_cast; ring
    rw [hpow]; norm_num [Nat.factorial]; field_simp [hk1, hcb]; ring
  have hswap := integral_Ioo_tsum_of_nonneg G hG_int hG_nn
    (by simp_rw [hG_eval]; exact summable_four_pow_div_pow_five_centralBinom)
  have htsum_pt : ∀ x ∈ Ioo (0 : ℝ) 1,
      (∑' k : ℕ, G k x) = 8 * (Real.arcsin x) ^ 2 * (Real.log x) ^ 2 / x := fun x hx ↦ by
    have hx_abs : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
    have hhs := (hasSum_lemma1_ii hx_abs).mul_left (4 * (Real.log x) ^ 2 / x)
    have hcongr : (∑' k : ℕ, G k x) = ∑' k : ℕ,
        (4 * (Real.log x) ^ 2 / x) *
          ((4 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1)) /
            (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) := by
      refine tsum_congr fun k ↦ ?_
      dsimp [G]; rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      field_simp [hx.1.ne']; ring
    rw [hcongr, hhs.tsum_eq]; ring
  have hint_x : IntegrableOn
      (fun x : ℝ ↦ 8 * (Real.arcsin x) ^ 2 * (Real.log x) ^ 2 / x) (Ioo (0 : ℝ) 1) := by
    have h12 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_pow_mul_log_pow 1 2)
    refine (h12.norm.const_mul (2 * Real.pi ^ 2)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have ha0 : 0 ≤ Real.arcsin x := (Real.arcsin_pos.mpr hx.1).le
    have ha_le : Real.arcsin x ≤ Real.pi / 2 := (Real.arcsin_lt_pi_div_two.mpr hx.2).le
    have hmul_sin := Real.mul_le_sin ha0 ha_le
    rw [Real.sin_arcsin (by linarith [hx.1]) hx.2.le] at hmul_sin
    have ha_lin : Real.arcsin x ≤ Real.pi / 2 * x := by
      have : Real.pi / 2 * (2 / Real.pi * Real.arcsin x) = Real.arcsin x := by
        field_simp [Real.pi_ne_zero]
      nlinarith [Real.pi_pos]
    have hquot : (Real.arcsin x) ^ 2 / x ≤ (Real.pi / 2) ^ 2 * x := by
      rw [div_le_iff₀ hx.1]; nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      hx.1.le), Real.norm_eq_abs, pow_one, abs_of_nonneg (mul_nonneg hx.1.le (sq_nonneg _))]
    calc 8 * (Real.arcsin x) ^ 2 * (Real.log x) ^ 2 / x
        = 8 * ((Real.arcsin x) ^ 2 / x) * (Real.log x) ^ 2 := by ring
      _ ≤ 8 * ((Real.pi / 2) ^ 2 * x) * (Real.log x) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquot (by norm_num)) (sq_nonneg _)
      _ = 2 * Real.pi ^ 2 * (x * (Real.log x) ^ 2) := by ring
  have hsub : ∫ x in Ioo (0 : ℝ) 1, 8 * (Real.arcsin x) ^ 2 * (Real.log x) ^ 2 / x =
      8 * ∫ u in (0 : ℝ)..(Real.pi / 2),
        u ^ 2 * (Real.log (Real.sin u)) ^ 2 * Real.cos u / Real.sin u := by
    rw [← image_sin_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) injOn_sin_Ioo,
      intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    rw [abs_of_pos hc, smul_eq_mul, Real.arcsin_sin (by linarith [hu.1, Real.pi_pos]) hu.2.le]
    ring
  have hint_u : IntervalIntegrable
      (fun u : ℝ ↦ 8 * (u ^ 2 * (Real.log (Real.sin u)) ^ 2 * Real.cos u / Real.sin u))
      volume 0 (Real.pi / 2) := by
    rw [← image_sin_Ioo, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) injOn_sin_Ioo] at hint_x
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
    refine IntegrableOn.congr_fun hint_x (fun u hu ↦ ?_) measurableSet_Ioo
    have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    rw [abs_of_pos hc, smul_eq_mul, Real.arcsin_sin (by linarith [hu.1, Real.pi_pos]) hu.2.le]
    ring
  let H : ℝ → ℝ := fun u ↦ 8 / 3 * u ^ 2 * (Real.log (Real.sin u)) ^ 3
  let H' : ℝ → ℝ := fun u ↦
    16 / 3 * (u * (Real.log (Real.sin u)) ^ 3) +
      8 * (u ^ 2 * (Real.log (Real.sin u)) ^ 2 * Real.cos u / Real.sin u)
  have hd : ∀ u ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt H (H' u) u := fun u hu ↦ by
    have hs : Real.sin u ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])).ne'
    have hd1 : HasDerivAt (fun t : ℝ ↦ 8 / 3 * t ^ 2) (16 / 3 * u) u :=
      ((hasDerivAt_pow 2 u).const_mul (8 / 3 : ℝ)).congr_deriv (by push_cast; ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (Real.log (Real.sin t)) ^ 3)
        (3 * (Real.log (Real.sin u)) ^ 2 * (Real.cos u / Real.sin u)) u :=
      (((Real.hasDerivAt_sin u).log hs).pow 3).congr_deriv (by push_cast; ring)
    exact (hd1.mul hd2).congr_deriv (by dsimp [H']; ring)
  have ha : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_pow_mul_log_sin_pow_nhdsGT_zero (m := 2) (p := 3)
      (by omega) (by omega)).const_mul (8 / 3 : ℝ)
    simpa only [H, mul_zero, mul_assoc] using h0
  have hb : Tendsto H (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have hc : ContinuousAt H (Real.pi / 2) :=
      (continuousAt_const.mul (continuousAt_id.pow 2)).mul
        (((Real.continuousAt_log (by rw [Real.sin_pi_div_two]; exact one_ne_zero)).comp
          Real.continuous_sin.continuousAt).pow 3)
    exact (show H (Real.pi / 2) = 0 by simp [H]) ▸ hc.continuousWithinAt.tendsto
  have hint1 := intervalIntegrable_lemma7_ii.const_mul (16 / 3 : ℝ)
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by positivity : (0 : ℝ) < Real.pi / 2) hd (hint1.add hint_u) ha hb
  dsimp [H'] at hibp
  rw [intervalIntegral.integral_add hint1 hint_u, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, sub_zero] at hibp
  have hlhs : (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 5 * (Nat.centralBinom (k + 1) : ℝ))) =
      ∫ x in Ioo (0 : ℝ) 1, 8 * (Real.arcsin x) ^ 2 * (Real.log x) ^ 2 / x := by
    rw [← tsum_congr hG_eval, ← hswap]
    exact setIntegral_congr_fun measurableSet_Ioo htsum_pt
  linarith

/-! ### Main Theorem `(i)`--`(vi)` -/

/-- Closed-form evaluation `(i)` of the Main Theorem:
$$\sum_{k=1}^\infty \frac{4^k H_k^{(3)}}{k^2 \binom{2k}{k}}
  = \frac{217}{8}\zeta(5) - \frac{9}{2}\zeta(2)\zeta(3) - 16\mathrm{Li}_5\!\left(\frac{1}{2}\right)
  - \frac{19}{2}\ln(2)\zeta(4) + \frac{8}{3}\ln^3(2)\zeta(2) + \frac{2}{15}\ln^5(2).$$ -/
theorem main_theorem_i :
    (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      217 / 8 * (riemannZeta 5).re - 9 / 2 * (riemannZeta 2).re * (riemannZeta 3).re -
        16 * MultipleZeta.polylog 5 (1 / 2) - 19 / 2 * Real.log 2 * (riemannZeta 4).re +
        8 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re + 2 / 15 * (Real.log 2) ^ 5 := by
  let F : ℕ → ℝ → ℝ := fun k x ↦
    (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) *
      (x ^ (k + 1) * (Real.log x) ^ 2 / (1 - x))
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo (0 : ℝ) 1) := fun k ↦ by
    have hpg := (integrableOn_real_polygamma_unitInterval (m := 2) (by norm_num)
      (z := ((k + 1 : ℕ) : ℝ) + 1) (by positivity)).const_mul
      ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)))
    exact IntegrableOn.congr_fun hpg
      (fun x hx ↦ by dsimp [F]; rw [add_sub_cancel_right, Real.rpow_natCast]) measurableSet_Ioo
  have hF_nn : ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ F k x := fun k x hx ↦ by
    dsimp [F]
    have hcb : (0 : ℝ) < (Nat.centralBinom (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.centralBinom_pos (k + 1))
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    positivity
  have hF_eval : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x =
      2 * (riemannZeta 3).re *
          ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) -
        2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) := fun k ↦ by
    have hpg1 := real_polygamma_eq_neg_integral_unitInterval (m := 2) (by norm_num)
      (z := ((k + 1 : ℕ) : ℝ) + 1) (by positivity)
    have hpg2 := real_polygamma_nat_add_one (m := 2) (by norm_num) (k + 1)
    norm_num [Nat.factorial] at hpg2; push_cast at hpg1 hpg2
    have hcongr : ∫ x in (0 : ℝ)..1, x ^ (k + 1) * (Real.log x) ^ 2 / (1 - x) =
        ∫ x in (0 : ℝ)..1, x ^ (((k : ℝ) + 1 + 1) - 1) * (Real.log x) ^ 2 / (1 - x) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [add_sub_cancel_right, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hint_eq : ∫ x in Ioo (0 : ℝ) 1, x ^ (k + 1) * (Real.log x) ^ 2 / (1 - x) =
        2 * (riemannZeta 3).re - 2 * Harmonic.genHarmonic (k + 1) 3 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hcongr]
      linarith
    dsimp [F]; rw [integral_const_mul, hint_eq]; ring
  have hs1 := summable_lemma4_i.mul_left (2 * (riemannZeta 3).re)
  have hs2 := summable_main_theorem_i.mul_left 2
  have hswap := integral_Ioo_tsum_of_nonneg F hF_int hF_nn (by simp_rw [hF_eval]; exact hs1.sub hs2)
  have htsum_pt : ∀ x ∈ Ioo (0 : ℝ) 1,
      (∑' k : ℕ, F k x) =
        2 * (Real.arcsin (Real.sqrt x)) ^ 2 * (Real.log x) ^ 2 / (1 - x) := fun x hx ↦ by
    have h := tsum_lemma1_ii_mul hx (x * (Real.log x) ^ 2 / (1 - x))
    have hcongr : (∑' k : ℕ, F k x) = ∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) *
          (x ^ k * (x * (Real.log x) ^ 2 / (1 - x))) :=
      tsum_congr fun k ↦ by dsimp [F]; rw [pow_succ x k]; ring
    rw [hcongr, h]; field_simp [hx.1.ne']
  have hsub : ∫ x in Ioo (0 : ℝ) 1,
        2 * (Real.arcsin (Real.sqrt x)) ^ 2 * (Real.log x) ^ 2 / (1 - x) =
      16 * ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ 2 * Real.tan t * (Real.log (Real.sin t)) ^ 2 := by
    refine integral_Ioo_sin_sq_subst _ _ 16 fun t _ _ hc h1 hsq_s _ harc ↦ ?_
    rw [hsq_s, harc, Real.log_pow, h1, Real.tan_eq_sin_div_cos]
    push_cast; field_simp [hc.ne']; ring
  have htan : ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ 2 * Real.tan t * (Real.log (Real.sin t)) ^ 2 =
      (Real.pi / 2) ^ 2 *
          (∫ t in (0 : ℝ)..(Real.pi / 2), Real.cot t * (Real.log (Real.cos t)) ^ 2) -
        Real.pi * (∫ t in (0 : ℝ)..(Real.pi / 2), t * Real.cot t * (Real.log (Real.cos t)) ^ 2) +
        ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ 2 * Real.cot t * (Real.log (Real.cos t)) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ 2 * Real.tan t * (Real.log (Real.sin t)) ^ 2)
      (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    rw [sub_self, sub_zero] at hcomp
    have h1 := intervalIntegrable_lemma4_iv.const_mul ((Real.pi / 2) ^ 2)
    have h2 := intervalIntegrable_lemma6_ii.const_mul Real.pi
    have h3 := intervalIntegrable_lemma7_i
    rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_add (h1.sub h2) h3]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Real.tan_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cot_eq_cos_div_sin,
      Real.tan_eq_sin_div_cos, inv_div]
    ring
  have hsum_tsum : (∑' k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x) =
      2 * (riemannZeta 3).re * (∑' k : ℕ,
          (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) -
        2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) := by
    simp_rw [hF_eval]; rw [hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left]
  have hrel : ∫ x in Ioo (0 : ℝ) 1, ∑' k : ℕ, F k x =
      16 * ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ 2 * Real.tan t * (Real.log (Real.sin t)) ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioo htsum_pt, hsub]
  have hpi2 : Real.pi ^ 2 = 6 * (riemannZeta 2).re := by linarith [Harmonic.riemannZeta_two_re]
  have hpi4 : Real.pi ^ 4 = 90 * (riemannZeta 4).re := by linarith [Harmonic.riemannZeta_four_re]
  have hcomb :
      2 * (riemannZeta 3).re * (3 * (riemannZeta 2).re) -
        2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      16 * ((Real.pi / 2) ^ 2 * (1 / 4 * (riemannZeta 3).re) -
        Real.pi * (-3 * Real.pi / 16 * (riemannZeta 3).re + Real.pi ^ 3 / 24 * Real.log 2 +
          Real.pi / 6 * (Real.log 2) ^ 3) +
        (-217 / 64 * (riemannZeta 5).re - 9 / 16 * (riemannZeta 2).re * (riemannZeta 3).re +
          2 * MultipleZeta.polylog 5 (1 / 2) + 79 / 16 * Real.log 2 * (riemannZeta 4).re +
          2 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 1 / 60 * (Real.log 2) ^ 5)) := by
    rw [← lemma4_i, ← hsum_tsum, ← hswap, hrel, htan, lemma4_iv, lemma6_ii, lemma7_i]
  have hred : 16 * ((Real.pi / 2) ^ 2 * (1 / 4 * (riemannZeta 3).re) -
        Real.pi * (-3 * Real.pi / 16 * (riemannZeta 3).re + Real.pi ^ 3 / 24 * Real.log 2 +
          Real.pi / 6 * (Real.log 2) ^ 3)) =
      24 * (riemannZeta 2).re * (riemannZeta 3).re -
        60 * Real.log 2 * (riemannZeta 4).re -
        16 * (Real.log 2) ^ 3 * (riemannZeta 2).re := by
    calc 16 * ((Real.pi / 2) ^ 2 * (1 / 4 * (riemannZeta 3).re) -
            Real.pi * (-3 * Real.pi / 16 * (riemannZeta 3).re + Real.pi ^ 3 / 24 * Real.log 2 +
              Real.pi / 6 * (Real.log 2) ^ 3))
        = 4 * Real.pi ^ 2 * (riemannZeta 3).re - 2 / 3 * Real.pi ^ 4 * Real.log 2 -
            8 / 3 * Real.pi ^ 2 * (Real.log 2) ^ 3 := by ring
      _ = _ := by rw [hpi2, hpi4]; ring
  linarith [hcomb, hred]

/-- Closed-form evaluation `(ii)` of the Main Theorem:
$$\sum_{k=1}^\infty \frac{4^k H_k^{(2)}}{k^3 \binom{2k}{k}}
  = \frac{31}{4}\zeta(5) + \frac{3}{2}\zeta(2)\zeta(3) - 16\mathrm{Li}_5\!\left(\frac{1}{2}\right)
  - 2\ln(2)\zeta(4) + \frac{8}{3}\ln^3(2)\zeta(2) + \frac{2}{15}\ln^5(2).$$ -/
theorem main_theorem_ii :
    (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) =
      31 / 4 * (riemannZeta 5).re + 3 / 2 * (riemannZeta 2).re * (riemannZeta 3).re -
        16 * MultipleZeta.polylog 5 (1 / 2) - 2 * Real.log 2 * (riemannZeta 4).re +
        8 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re + 2 / 15 * (Real.log 2) ^ 5 := by
  have h1 := eq_3_1
  rw [eq_3_2, eq_3_3] at h1
  have h2 : (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) =
      -16 / 3 * (∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 3 * Real.log (Real.sin x)) -
        16 / 3 * (∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.log (Real.sin x)) ^ 3) := by
    linarith
  rw [h2, lemma3_vii, lemma7_ii]
  ring

/-- Closed-form evaluation `(iii)` of the Main Theorem:
$$\sum_{k=1}^\infty \frac{4^k H_k^2}{k^3 \binom{2k}{k}}
  = -62\zeta(5) - \frac{21}{2}\zeta(2)\zeta(3) + 48\mathrm{Li}_5\!\left(\frac{1}{2}\right)
  + 81\ln(2)\zeta(4) + 8\ln^3(2)\zeta(2) - \frac{2}{5}\ln^5(2).$$ -/
theorem main_theorem_iii :
    (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 2 /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) =
      -62 * (riemannZeta 5).re - 21 / 2 * (riemannZeta 2).re * (riemannZeta 3).re +
        48 * MultipleZeta.polylog 5 (1 / 2) + 81 * Real.log 2 * (riemannZeta 4).re +
        8 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 2 / 5 * (Real.log 2) ^ 5 := by
  let F : ℕ → ℝ → ℝ := fun k x ↦
    (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) *
      (x ^ k * (Real.log (1 - x)) ^ 2)
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo (0 : ℝ) 1) := fun k ↦ by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hbase := (intervalIntegrable_lemma2_iii (Nat.succ_pos k)).const_mul
      ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)))
    simpa only [Nat.succ_sub_one] using hbase
  have hF_nn : ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ F k x := fun k x hx ↦ by
    dsimp [F]
    have hcb : (0 : ℝ) < (Nat.centralBinom (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.centralBinom_pos (k + 1))
    have hx0 : 0 < x := hx.1
    positivity
  have hF_eval : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x =
      (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 2 /
          (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ)) +
        (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
          (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ)) := fun k ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [F]; rw [intervalIntegral.integral_const_mul]
    have hl2 := lemma2_iii (k := k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hl2
    rw [hl2]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
    field_simp [hk1, hcb]
  have hswap := integral_Ioo_tsum_of_nonneg F hF_int hF_nn
    (by simp_rw [hF_eval]; exact summable_main_theorem_iii.add summable_main_theorem_ii)
  have hsub : ∫ x in Ioo (0 : ℝ) 1,
        2 * (Real.arcsin (Real.sqrt x)) ^ 2 / x * (Real.log (1 - x)) ^ 2 =
      16 * ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ 2 * Real.cot t * (Real.log (Real.cos t)) ^ 2 := by
    refine integral_Ioo_sin_sq_subst _ _ 16 fun t _ hs _ h1 hsq_s _ harc ↦ ?_
    rw [hsq_s, harc, h1, Real.log_pow, Real.cot_eq_cos_div_sin]
    push_cast; field_simp [hs.ne']; ring
  have hsum_tsum : (∑' k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x) =
      (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 2 /
          (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) +
        (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
          (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) := by
    simp_rw [hF_eval]
    exact summable_main_theorem_iii.tsum_add summable_main_theorem_ii
  have hrel :
      (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 2 /
          (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) +
        (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
          (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) =
      16 * ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ 2 * Real.cot t * (Real.log (Real.cos t)) ^ 2 := by
    rw [← hsum_tsum, ← hswap,
      setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ tsum_lemma1_ii_mul hx _), hsub]
  rw [lemma7_i, main_theorem_ii] at hrel
  linarith

/-- Closed-form evaluation `(iv)` of the Main Theorem:
$$\sum_{k=1}^\infty \frac{4^k H_k}{k^4 \binom{2k}{k}}
  = -\frac{31}{2}\zeta(5) + 3\zeta(2)\zeta(3) + 16\mathrm{Li}_5\!\left(\frac{1}{2}\right)
  + 2\ln(2)\zeta(4) + \frac{16}{3}\ln^3(2)\zeta(2) - \frac{2}{15}\ln^5(2).$$ -/
theorem main_theorem_iv :
    (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
        (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ))) =
      -31 / 2 * (riemannZeta 5).re + 3 * (riemannZeta 2).re * (riemannZeta 3).re +
        16 * MultipleZeta.polylog 5 (1 / 2) + 2 * Real.log 2 * (riemannZeta 4).re +
        16 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 2 / 15 * (Real.log 2) ^ 5 := by
  let F : ℕ → ℝ → ℝ := fun k x ↦
    (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) *
      (x ^ k * ((Real.log x) ^ 2 * Real.log (1 - x)))
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo (0 : ℝ) 1) := fun k ↦ by
    have hbase := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((intervalIntegrable_lemma2_ii (Nat.succ_pos k)).const_mul
        ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ))))
    exact IntegrableOn.congr_fun hbase
      (fun _ _ ↦ by dsimp [F]; ring) measurableSet_Ioo
  have hF_np : ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, F k x ≤ 0 := fun k x hx ↦ by
    dsimp [F]
    have hcb : (0 : ℝ) < (Nat.centralBinom (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.centralBinom_pos (k + 1))
    have hlog_neg : Real.log (1 - x) ≤ 0 :=
      (Real.log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])).le
    have hc_nn : 0 ≤ (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hc_nn (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg hx.1.le k) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlog_neg))
  let t1 : ℕ → ℝ := fun k ↦
    2 * ((4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
      (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ)))
  let t2 : ℕ → ℝ := fun k ↦
    2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
      (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ)))
  let t3 : ℕ → ℝ := fun k ↦
    2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
      (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)))
  let t4 : ℕ → ℝ := fun k ↦
    2 * (riemannZeta 2).re *
      ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ)))
  let t5 : ℕ → ℝ := fun k ↦
    2 * (riemannZeta 3).re *
      ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)))
  have hF_eval : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x = -t1 k - t2 k - t3 k + t4 k + t5 k :=
    fun k ↦ by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hcongr : ∫ x in (0 : ℝ)..1, F k x =
          ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ))) *
            ∫ x in (0 : ℝ)..1, x ^ k * (Real.log x) ^ 2 * Real.log (1 - x) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [F]; ring
      have hl2 := lemma2_ii (k := k + 1) (Nat.succ_pos k)
      simp only [Nat.add_sub_cancel] at hl2
      rw [hcongr, hl2]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
      dsimp [t1, t2, t3, t4, t5]; field_simp [hk1, hcb]
  have hs1 := summable_main_theorem_iv.mul_left 2
  have hs2 := summable_main_theorem_ii.mul_left 2
  have hs3 := summable_main_theorem_i.mul_left 2
  have hs4 := summable_lemma4_ii.mul_left (2 * (riemannZeta 2).re)
  have hs5 := summable_lemma4_i.mul_left (2 * (riemannZeta 3).re)
  have hswap := integral_Ioo_tsum_of_nonpos F hF_int hF_np
    (by simp_rw [hF_eval]; exact (((hs1.neg.sub hs2).sub hs3).add hs4).add hs5)
  have hsum_tsum : (∑' k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x) =
      -(∑' k : ℕ, t1 k) - (∑' k : ℕ, t2 k) - (∑' k : ℕ, t3 k) +
        (∑' k : ℕ, t4 k) + (∑' k : ℕ, t5 k) := by
    simp_rw [hF_eval]
    rw [(((hs1.neg.sub hs2).sub hs3).add hs4).tsum_add hs5,
      ((hs1.neg.sub hs2).sub hs3).tsum_add hs4,
      (hs1.neg.sub hs2).tsum_sub hs3, hs1.neg.tsum_sub hs2, tsum_neg]
  have hsub := integral_arcsin_sqrt_mul_log_pow 2 1
  norm_num [pow_one] at hsub
  have hrel :
      -2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
          (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ))) -
        2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
          (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) -
        2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) +
        2 * (riemannZeta 2).re * (∑' k : ℕ,
          (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) +
        2 * (riemannZeta 3).re * (∑' k : ℕ,
          (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      32 * ∫ t in (0 : ℝ)..(Real.pi / 2),
        t * (Real.log (Real.sin t)) ^ 2 * Real.log (Real.cos t) := by
    have hts : -(∑' k : ℕ, t1 k) - (∑' k : ℕ, t2 k) - (∑' k : ℕ, t3 k) +
          (∑' k : ℕ, t4 k) + (∑' k : ℕ, t5 k) =
        -2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
            (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ))) -
          2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
            (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) -
          2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
            (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) +
          2 * (riemannZeta 2).re * (∑' k : ℕ,
            (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) +
          2 * (riemannZeta 3).re * (∑' k : ℕ,
            (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) := by
      dsimp [t1, t2, t3, t4, t5]
      rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]; ring
    rw [← hts, ← hsum_tsum, ← hswap,
      setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ tsum_lemma1_i_mul hx _), hsub]
  rw [lemma8_ii, main_theorem_ii, main_theorem_i, lemma4_ii, lemma4_i] at hrel
  have hz2sq : (riemannZeta 2).re ^ 2 = 5 / 2 * (riemannZeta 4).re := by
    rw [Harmonic.riemannZeta_two_re, Harmonic.riemannZeta_four_re]; ring
  linear_combination -1 / 2 * hrel + 6 * Real.log 2 * hz2sq

/-- Closed-form evaluation `(v)` of the Main Theorem:
$$\sum_{k=1}^\infty \frac{4^k H_k H_k^{(2)}}{k^2 \binom{2k}{k}}
  = -\frac{155}{8}\zeta(5) + 9\zeta(2)\zeta(3) + 16\mathrm{Li}_5\!\left(\frac{1}{2}\right)
  + \frac{19}{2}\ln(2)\zeta(4) + \frac{16}{3}\ln^3(2)\zeta(2) - \frac{2}{15}\ln^5(2).$$ -/
theorem main_theorem_v :
    (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) * Harmonic.genHarmonic (k + 1) 2 /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      -155 / 8 * (riemannZeta 5).re + 9 * (riemannZeta 2).re * (riemannZeta 3).re +
        16 * MultipleZeta.polylog 5 (1 / 2) + 19 / 2 * Real.log 2 * (riemannZeta 4).re +
        16 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 2 / 15 * (Real.log 2) ^ 5 := by
  let F : ℕ → ℝ → ℝ := fun k x ↦
    (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) *
      (x ^ k * (Real.log x * (Real.log (1 - x)) ^ 2))
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo (0 : ℝ) 1) := fun k ↦ by
    have hbase := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((intervalIntegrable_lemma2_iv (Nat.succ_pos k)).const_mul
        ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ))))
    exact IntegrableOn.congr_fun hbase
      (fun _ _ ↦ by dsimp [F]; ring) measurableSet_Ioo
  have hF_np : ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, F k x ≤ 0 := fun k x hx ↦ by
    dsimp [F]
    have hcb : (0 : ℝ) < (Nat.centralBinom (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.centralBinom_pos (k + 1))
    have hlog_neg : Real.log x ≤ 0 := (Real.log_neg hx.1 hx.2).le
    have hc_nn : 0 ≤ (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hc_nn (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg hx.1.le k) (mul_nonpos_of_nonpos_of_nonneg hlog_neg (sq_nonneg _)))
  let t1 : ℕ → ℝ := fun k ↦
    (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 2 /
      (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))
  let t2 : ℕ → ℝ := fun k ↦
    (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
      (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))
  let t3 : ℕ → ℝ := fun k ↦
    2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
      (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)))
  let t4 : ℕ → ℝ := fun k ↦
    2 * ((4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) * Harmonic.genHarmonic (k + 1) 2 /
      (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)))
  let t5 : ℕ → ℝ := fun k ↦
    2 * (riemannZeta 2).re * ((4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
      (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)))
  let t6 : ℕ → ℝ := fun k ↦
    2 * (riemannZeta 3).re *
      ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)))
  have hF_eval : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x =
      -t1 k - t2 k - t3 k - t4 k + t5 k + t6 k := fun k ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ x in (0 : ℝ)..1, F k x =
        ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ))) *
          ∫ x in (0 : ℝ)..1, x ^ k * Real.log x * (Real.log (1 - x)) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [F]; ring
    have hl2 := lemma2_iv (k := k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hl2
    rw [hcongr, hl2]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
    dsimp [t1, t2, t3, t4, t5, t6]; field_simp [hk1, hcb]
  have hs1 := summable_main_theorem_iii
  have hs2 := summable_main_theorem_ii
  have hs3 := summable_main_theorem_i.mul_left 2
  have hs4 := summable_main_theorem_v.mul_left 2
  have hs5 := summable_lemma4_iii.mul_left (2 * (riemannZeta 2).re)
  have hs6 := summable_lemma4_i.mul_left (2 * (riemannZeta 3).re)
  have hswap := integral_Ioo_tsum_of_nonpos F hF_int hF_np
    (by simp_rw [hF_eval]; exact ((((hs1.neg.sub hs2).sub hs3).sub hs4).add hs5).add hs6)
  have hsum_tsum : (∑' k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x) =
      -(∑' k : ℕ, t1 k) - (∑' k : ℕ, t2 k) - (∑' k : ℕ, t3 k) -
        (∑' k : ℕ, t4 k) + (∑' k : ℕ, t5 k) + (∑' k : ℕ, t6 k) := by
    simp_rw [hF_eval]
    rw [((((hs1.neg.sub hs2).sub hs3).sub hs4).add hs5).tsum_add hs6,
      (((hs1.neg.sub hs2).sub hs3).sub hs4).tsum_add hs5,
      ((hs1.neg.sub hs2).sub hs3).tsum_sub hs4,
      (hs1.neg.sub hs2).tsum_sub hs3, hs1.neg.tsum_sub hs2, tsum_neg]
  have hsub := integral_arcsin_sqrt_mul_log_pow 1 2
  norm_num [pow_one] at hsub
  have hrel :
      -(∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 2 /
          (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) -
        (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
          (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) -
        2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) -
        2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) * Harmonic.genHarmonic (k + 1) 2 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) +
        2 * (riemannZeta 2).re * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) +
        2 * (riemannZeta 3).re * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      32 * ∫ t in (0 : ℝ)..(Real.pi / 2),
        t * Real.log (Real.sin t) * (Real.log (Real.cos t)) ^ 2 := by
    have hts : -(∑' k : ℕ, t1 k) - (∑' k : ℕ, t2 k) - (∑' k : ℕ, t3 k) -
          (∑' k : ℕ, t4 k) + (∑' k : ℕ, t5 k) + (∑' k : ℕ, t6 k) =
        -(∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 2 /
            (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) -
          (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
            (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) -
          2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
            (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) -
          2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) *
              Harmonic.genHarmonic (k + 1) 2 /
            (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) +
          2 * (riemannZeta 2).re * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
            (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) +
          2 * (riemannZeta 3).re * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
            (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) := by
      dsimp [t1, t2, t3, t4, t5, t6]
      rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    rw [← hts, ← hsum_tsum, ← hswap,
      setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ tsum_lemma1_i_mul hx _), hsub]
  rw [lemma8_i, main_theorem_iii, main_theorem_ii, main_theorem_i, lemma4_iii, lemma4_i] at hrel
  have hz2sq : (riemannZeta 2).re ^ 2 = 5 / 2 * (riemannZeta 4).re := by
    rw [Harmonic.riemannZeta_two_re, Harmonic.riemannZeta_four_re]; ring
  linear_combination -1 / 2 * hrel + 6 * Real.log 2 * hz2sq

/-- Closed-form evaluation `(vi)` of the Main Theorem:
$$\sum_{k=1}^\infty \frac{4^k H_k^3}{k^2 \binom{2k}{k}}
  = -\frac{155}{8}\zeta(5) + 18\zeta(2)\zeta(3) + 80\mathrm{Li}_5\!\left(\frac{1}{2}\right)
  + \frac{455}{2}\ln(2)\zeta(4) + \frac{32}{3}\ln^3(2)\zeta(2) - \frac{2}{3}\ln^5(2).$$ -/
theorem main_theorem_vi :
    (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 3 /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      -155 / 8 * (riemannZeta 5).re + 18 * (riemannZeta 2).re * (riemannZeta 3).re +
        80 * MultipleZeta.polylog 5 (1 / 2) + 455 / 2 * Real.log 2 * (riemannZeta 4).re +
        32 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 2 / 3 * (Real.log 2) ^ 5 := by
  let F : ℕ → ℝ → ℝ := fun k x ↦
    (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) *
      (x ^ k * (Real.log (1 - x)) ^ 3)
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo (0 : ℝ) 1) := fun k ↦ by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hbase := (intervalIntegrable_lemma2_v (Nat.succ_pos k)).const_mul
      ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)))
    simpa only [Nat.succ_sub_one] using hbase
  have hF_np : ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, F k x ≤ 0 := fun k x hx ↦ by
    dsimp [F]
    have hcb : (0 : ℝ) < (Nat.centralBinom (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.centralBinom_pos (k + 1))
    have hlog_neg : Real.log (1 - x) ≤ 0 :=
      (Real.log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])).le
    have hcube : (Real.log (1 - x)) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hlog_neg
    have hc_nn : 0 ≤ (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hc_nn (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg hx.1.le k) hcube)
  have hF_eval : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x =
      -((4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 3 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) -
        3 * ((4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) * Harmonic.genHarmonic (k + 1) 2 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) -
        2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) := fun k ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [F]; rw [intervalIntegral.integral_const_mul]
    have hl2 := lemma2_v (k := k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hl2
    rw [hl2]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (k + 1)).ne'
    field_simp [hk1, hcb]; ring
  have hs_a := summable_main_theorem_vi
  have hs_b := summable_main_theorem_v.mul_left 3
  have hs_c := summable_main_theorem_i.mul_left 2
  have hswap := integral_Ioo_tsum_of_nonpos F hF_int hF_np
    (by simp_rw [hF_eval]; exact (hs_a.neg.sub hs_b).sub hs_c)
  have hcos_sub : ∫ t in (0 : ℝ)..(Real.pi / 2), t * (Real.log (Real.cos t)) ^ 3 =
      Real.pi / 2 * (∫ t in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin t)) ^ 3) -
        ∫ t in (0 : ℝ)..(Real.pi / 2), t * (Real.log (Real.sin t)) ^ 3 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t * (Real.log (Real.cos t)) ^ 3) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    rw [sub_self, sub_zero] at hcomp
    have h1 := intervalIntegrable_log_sin_cube.const_mul (Real.pi / 2)
    have h2 := intervalIntegrable_lemma7_ii
    rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [Real.cos_pi_div_two_sub]; ring
  have hsum_tsum : (∑' k : ℕ, ∫ x in Ioo (0 : ℝ) 1, F k x) =
      -(∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 3 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) -
        3 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) * Harmonic.genHarmonic (k + 1) 2 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) -
        2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) := by
    simp_rw [hF_eval]
    rw [(hs_a.neg.sub hs_b).tsum_sub hs_c, hs_a.neg.tsum_sub hs_b, tsum_neg,
      tsum_mul_left, tsum_mul_left]
  have hrel :
      -(∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 3 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) -
        3 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) * Harmonic.genHarmonic (k + 1) 2 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) -
        2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      32 * (Real.pi / 2 * (∫ t in (0 : ℝ)..(Real.pi / 2), (Real.log (Real.sin t)) ^ 3) -
        ∫ t in (0 : ℝ)..(Real.pi / 2), t * (Real.log (Real.sin t)) ^ 3) := by
    have hsub := integral_arcsin_sqrt_mul_log_pow 0 3
    simp only [pow_zero, one_mul, mul_one, zero_add] at hsub
    norm_num at hsub
    rw [← hsum_tsum, ← hswap,
      setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ tsum_lemma1_i_mul hx _),
      hsub, hcos_sub]
  rw [lemma5_i, lemma7_ii, main_theorem_v, main_theorem_i] at hrel
  have hpi2 : Real.pi ^ 2 = 6 * (riemannZeta 2).re := by linarith [Harmonic.riemannZeta_two_re]
  have hpi4 : Real.pi ^ 4 = 90 * (riemannZeta 4).re := by linarith [Harmonic.riemannZeta_four_re]
  have hpi_term :
      32 * (Real.pi / 2 * (-3 * Real.pi / 4 * (riemannZeta 3).re - Real.pi ^ 3 / 8 * Real.log 2 -
        Real.pi / 2 * (Real.log 2) ^ 3)) =
      -72 * (riemannZeta 2).re * (riemannZeta 3).re -
        180 * Real.log 2 * (riemannZeta 4).re -
        48 * (Real.log 2) ^ 3 * (riemannZeta 2).re := by
    calc 32 * (Real.pi / 2 * (-3 * Real.pi / 4 * (riemannZeta 3).re -
            Real.pi ^ 3 / 8 * Real.log 2 - Real.pi / 2 * (Real.log 2) ^ 3))
        = -12 * Real.pi ^ 2 * (riemannZeta 3).re - 2 * Real.pi ^ 4 * Real.log 2 -
            8 * Real.pi ^ 2 * (Real.log 2) ^ 3 := by ring
      _ = _ := by rw [hpi2, hpi4]; ring
  linarith [hrel, hpi_term]

/-! ### Bundled Main Theorem and `aperyHarmonicSeries` Specializations -/

/-- **Main Theorem** (`\label{thm:main}`, parts `(i)`--`(vi)`): closed-form evaluations of all
six weight-$5$ Apéry-like harmonic series. -/
theorem main_theorem :
    ((∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 3 /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      217 / 8 * (riemannZeta 5).re - 9 / 2 * (riemannZeta 2).re * (riemannZeta 3).re -
        16 * MultipleZeta.polylog 5 (1 / 2) - 19 / 2 * Real.log 2 * (riemannZeta 4).re +
        8 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re + 2 / 15 * (Real.log 2) ^ 5) ∧
    ((∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) =
      31 / 4 * (riemannZeta 5).re + 3 / 2 * (riemannZeta 2).re * (riemannZeta 3).re -
        16 * MultipleZeta.polylog 5 (1 / 2) - 2 * Real.log 2 * (riemannZeta 4).re +
        8 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re + 2 / 15 * (Real.log 2) ^ 5) ∧
    ((∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 2 /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.centralBinom (k + 1) : ℝ))) =
      -62 * (riemannZeta 5).re - 21 / 2 * (riemannZeta 2).re * (riemannZeta 3).re +
        48 * MultipleZeta.polylog 5 (1 / 2) + 81 * Real.log 2 * (riemannZeta 4).re +
        8 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 2 / 5 * (Real.log 2) ^ 5) ∧
    ((∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) /
        (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ))) =
      -31 / 2 * (riemannZeta 5).re + 3 * (riemannZeta 2).re * (riemannZeta 3).re +
        16 * MultipleZeta.polylog 5 (1 / 2) + 2 * Real.log 2 * (riemannZeta 4).re +
        16 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 2 / 15 * (Real.log 2) ^ 5) ∧
    ((∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) * Harmonic.genHarmonic (k + 1) 2 /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      -155 / 8 * (riemannZeta 5).re + 9 * (riemannZeta 2).re * (riemannZeta 3).re +
        16 * MultipleZeta.polylog 5 (1 / 2) + 19 / 2 * Real.log 2 * (riemannZeta 4).re +
        16 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 2 / 15 * (Real.log 2) ^ 5) ∧
    ((∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (harmonic (k + 1) : ℝ) ^ 3 /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      -155 / 8 * (riemannZeta 5).re + 18 * (riemannZeta 2).re * (riemannZeta 3).re +
        80 * MultipleZeta.polylog 5 (1 / 2) + 455 / 2 * Real.log 2 * (riemannZeta 4).re +
        32 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 2 / 3 * (Real.log 2) ^ 5) :=
  ⟨main_theorem_i, main_theorem_ii, main_theorem_iii, main_theorem_iv, main_theorem_v,
    main_theorem_vi⟩

/-- Specialization of `aperyHarmonicSeries` (`aperyWeight [3] 2 = 5`) for Main Theorem `(i)`. -/
theorem aperyHarmonicSeries_main_i :
    aperyHarmonicSeries [3] 2 =
      217 / 8 * (riemannZeta 5).re - 9 / 2 * (riemannZeta 2).re * (riemannZeta 3).re -
        16 * MultipleZeta.polylog 5 (1 / 2) - 19 / 2 * Real.log 2 * (riemannZeta 4).re +
        8 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re + 2 / 15 * (Real.log 2) ^ 5 := by
  simpa only [aperyHarmonicSeries_apply, aperyHarmonicTerm_apply, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
    main_theorem_i

/-- Specialization of `aperyHarmonicSeries` (`aperyWeight [2] 3 = 5`) for Main Theorem `(ii)`. -/
theorem aperyHarmonicSeries_main_ii :
    aperyHarmonicSeries [2] 3 =
      31 / 4 * (riemannZeta 5).re + 3 / 2 * (riemannZeta 2).re * (riemannZeta 3).re -
        16 * MultipleZeta.polylog 5 (1 / 2) - 2 * Real.log 2 * (riemannZeta 4).re +
        8 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re + 2 / 15 * (Real.log 2) ^ 5 := by
  simpa only [aperyHarmonicSeries_apply, aperyHarmonicTerm_apply, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
    main_theorem_ii

/-- Specialization of `aperyHarmonicSeries` (`aperyWeight [1, 1] 3 = 5`) for Main Theorem
`(iii)`. -/
theorem aperyHarmonicSeries_main_iii :
    aperyHarmonicSeries [1, 1] 3 =
      -62 * (riemannZeta 5).re - 21 / 2 * (riemannZeta 2).re * (riemannZeta 3).re +
        48 * MultipleZeta.polylog 5 (1 / 2) + 81 * Real.log 2 * (riemannZeta 4).re +
        8 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 2 / 5 * (Real.log 2) ^ 5 := by
  rw [aperyHarmonicSeries_apply]
  refine (tsum_congr fun k ↦ ?_).trans main_theorem_iii
  simp only [aperyHarmonicTerm_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Nat.cast_one, Harmonic.genHarmonic_one, ← sq]

/-- Specialization of `aperyHarmonicSeries` (`aperyWeight [1] 4 = 5`) for Main Theorem `(iv)`. -/
theorem aperyHarmonicSeries_main_iv :
    aperyHarmonicSeries [1] 4 =
      -31 / 2 * (riemannZeta 5).re + 3 * (riemannZeta 2).re * (riemannZeta 3).re +
        16 * MultipleZeta.polylog 5 (1 / 2) + 2 * Real.log 2 * (riemannZeta 4).re +
        16 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 2 / 15 * (Real.log 2) ^ 5 := by
  simpa only [aperyHarmonicSeries_apply, aperyHarmonicTerm_apply, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Nat.cast_one, Harmonic.genHarmonic_one, Nat.cast_add]
    using main_theorem_iv

/-- Specialization of `aperyHarmonicSeries` (`aperyWeight [1, 2] 2 = 5`) for Main Theorem `(v)`. -/
theorem aperyHarmonicSeries_main_v :
    aperyHarmonicSeries [1, 2] 2 =
      -155 / 8 * (riemannZeta 5).re + 9 * (riemannZeta 2).re * (riemannZeta 3).re +
        16 * MultipleZeta.polylog 5 (1 / 2) + 19 / 2 * Real.log 2 * (riemannZeta 4).re +
        16 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 2 / 15 * (Real.log 2) ^ 5 := by
  rw [aperyHarmonicSeries_apply]
  refine (tsum_congr fun k ↦ ?_).trans main_theorem_v
  simp only [aperyHarmonicTerm_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Nat.cast_one, Nat.cast_ofNat, Harmonic.genHarmonic_one, ← mul_assoc]

/-- Specialization of `aperyHarmonicSeries` (`aperyWeight [1, 1, 1] 2 = 5`) for Main Theorem
`(vi)`. -/
theorem aperyHarmonicSeries_main_vi :
    aperyHarmonicSeries [1, 1, 1] 2 =
      -155 / 8 * (riemannZeta 5).re + 18 * (riemannZeta 2).re * (riemannZeta 3).re +
        80 * MultipleZeta.polylog 5 (1 / 2) + 455 / 2 * Real.log 2 * (riemannZeta 4).re +
        32 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re - 2 / 3 * (Real.log 2) ^ 5 := by
  rw [aperyHarmonicSeries_apply]
  refine (tsum_congr fun k ↦ ?_).trans main_theorem_vi
  simp only [aperyHarmonicTerm_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Nat.cast_one, Harmonic.genHarmonic_one]
  ring

/-- Every series in the Main Theorem has `aperyWeight ms n = 5`. -/
theorem aperyWeight_main_series :
    aperyWeight [3] 2 = 5 ∧ aperyWeight [2] 3 = 5 ∧ aperyWeight [1, 1] 3 = 5 ∧
      aperyWeight [1] 4 = 5 ∧ aperyWeight [1, 2] 2 = 5 ∧ aperyWeight [1, 1, 1] 2 = 5 := by
  simp [aperyWeight_apply]

end Papers.arxiv_2510_15008
