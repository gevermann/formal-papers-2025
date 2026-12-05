module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, "Extension of a complete
   monotonicity theorem with applications", arXiv:2507.10954, https://arxiv.org/abs/2507.10954v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.LSeries.LerchZeta
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2507_10954.ExtensionTheorem
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Extended Polygamma and Hurwitz Zeta Applications

This module formalizes the first part of Section 4.1 (lines 591–781) of Zhen-Hang Yang,
*Extension of a complete monotonicity theorem with applications* (`arXiv:2507.10954v1`):

1. **Extended polygamma and Hurwitz zeta functions**: `extendedPolygamma` and `hurwitzZeta`,
bridges to
   `Real.polygamma` (`extendedPolygamma_natCast_eq`), Mathlib's `HurwitzZeta.hurwitzZeta`
   (`hurwitzZeta_eq_mathlib_re`, `hurwitzZeta_mathlib_im`, `hurwitzZeta_one_eq_riemannZeta`), and
   PaperLib's `lerchZeta` (`hurwitzZeta_eq_lerchZeta_zero_re`), shift identity
   (`hurwitzZeta_eq_add_one`), and the Gamma-Hurwitz factorizations
   `extendedPolygamma_eq_gamma_mul_hurwitzZeta` and
   `extendedPolygamma_sub_one_eq_gamma_mul_hurwitzZeta`.
2. **Boundary and infinity asymptotics**:
   `tendsto_rpow_mul_hurwitzZeta_nhdsGT_zero` (`x ^ p * ζ(p, x) → 1` as `x → 0⁺`) and
   `tendsto_rpow_sub_one_mul_hurwitzZeta_atTop` (`x ^ (p - 1) * ζ(p, x) → 1 / (p - 1)` as
   `x → ∞`).
3. **Kernel second derivative, log-concavity, and log-convexity**:
   `deriv2_log_rpow_add_one_div_one_sub_exp`,
   `deriv2_log_rpow_add_one_div_one_sub_exp_nonpos_iff`,
   `deriv2_log_rpow_add_one_div_one_sub_exp_nonneg_iff`,
   `logConcaveOnIoi_rpow_add_one_div_one_sub_exp_iff`,
   `strictLogConcaveOnIoi_rpow_add_one_div_one_sub_exp_iff`,
   `logConvexOnIoi_rpow_add_one_div_one_sub_exp_iff`, and
   `strictLogConvexOnIoi_rpow_add_one_div_one_sub_exp_iff`.
4. **Complete monotonicity and sharp ratio bounds for extended polygamma**:
`prop_extendedPolygamma_cm_lower`, `prop_extendedPolygamma_cm_upper`, and
   `prop_extendedPolygamma_ratio_bounds`, proved directly from `theorem1_strictLogConcave_pos` and
   `theorem1_strictLogConvex_neg`.
5. **Complete monotonicity and sharp ratio bounds for Hurwitz zeta**:
`prop_hurwitzZeta_cm_lower`, `prop_hurwitzZeta_cm_upper`, and
   `prop_hurwitzZeta_ratio_bounds`.
6. **Turán-type inequalities and parameter log-convexity/concavity**:
`hurwitzZeta_turan_bounds`, `strictLogConvexOnSet_hurwitzZeta`,
   `strictLogConcaveOnSet_sub_one_mul_hurwitzZeta`, `strictLogConvexOnSet_rpow_mul_hurwitzZeta`,
   and `strictLogConcaveOnSet_sub_one_mul_rpow_mul_hurwitzZeta`.

## Main declarations

* `Papers.arxiv_2507_10954.extendedPolygamma`,
  `Papers.arxiv_2507_10954.extendedPolygamma_eq_integral`,
  `Papers.arxiv_2507_10954.hurwitzZeta`,
  `Papers.arxiv_2507_10954.hurwitzZeta_eq_tsum_one_div`,
  `Papers.arxiv_2507_10954.extendedPolygamma_eq_gamma_mul_hurwitzZeta`,
  `Papers.arxiv_2507_10954.extendedPolygamma_sub_one_eq_gamma_mul_hurwitzZeta`,
  `Papers.arxiv_2507_10954.extendedPolygamma_natCast_eq`,
  `Papers.arxiv_2507_10954.hurwitzZeta_eq_mathlib_re`,
  `Papers.arxiv_2507_10954.hurwitzZeta_eq_lerchZeta_zero_re`,
  `Papers.arxiv_2507_10954.hurwitzZeta_one_eq_riemannZeta`
* `Papers.arxiv_2507_10954.tendsto_rpow_mul_hurwitzZeta_nhdsGT_zero`,
  `Papers.arxiv_2507_10954.tendsto_rpow_sub_one_mul_hurwitzZeta_atTop`
* `Papers.arxiv_2507_10954.deriv2_log_rpow_add_one_div_one_sub_exp`,
  `Papers.arxiv_2507_10954.deriv2_log_rpow_add_one_div_one_sub_exp_nonpos_iff`,
  `Papers.arxiv_2507_10954.deriv2_log_rpow_add_one_div_one_sub_exp_nonneg_iff`,
  `Papers.arxiv_2507_10954.logConcaveOnIoi_rpow_add_one_div_one_sub_exp_iff`,
  `Papers.arxiv_2507_10954.strictLogConcaveOnIoi_rpow_add_one_div_one_sub_exp_iff`,
  `Papers.arxiv_2507_10954.logConvexOnIoi_rpow_add_one_div_one_sub_exp_iff`,
  `Papers.arxiv_2507_10954.strictLogConvexOnIoi_rpow_add_one_div_one_sub_exp_iff`
* `Papers.arxiv_2507_10954.prop_extendedPolygamma_cm_lower`,
  `Papers.arxiv_2507_10954.prop_extendedPolygamma_cm_upper`,
  `Papers.arxiv_2507_10954.prop_extendedPolygamma_ratio_bounds`
* `Papers.arxiv_2507_10954.prop_hurwitzZeta_cm_lower`,
  `Papers.arxiv_2507_10954.prop_hurwitzZeta_cm_upper`,
  `Papers.arxiv_2507_10954.prop_hurwitzZeta_ratio_bounds`
* `Papers.arxiv_2507_10954.hurwitzZeta_turan_bounds`,
  `Papers.arxiv_2507_10954.strictLogConvexOnSet_hurwitzZeta`,
  `Papers.arxiv_2507_10954.strictLogConcaveOnSet_sub_one_mul_hurwitzZeta`,
  `Papers.arxiv_2507_10954.strictLogConvexOnSet_rpow_mul_hurwitzZeta`,
  `Papers.arxiv_2507_10954.strictLogConcaveOnSet_sub_one_mul_rpow_mul_hurwitzZeta`

## Source correspondence

Read against `An_extension_of_the_complete_monotonicity_theorem.tex`
(`arXiv:2507.10954v1`), Section 4.1 (lines 591–781):

* `\label{Psip1}`, `\label{psip-1-Hz}`: `extendedPolygamma`,
  `extendedPolygamma_eq_integral`, `hurwitzZeta`, `hurwitzZeta_eq_tsum_one_div`,
  `extendedPolygamma_natCast_eq`, `hurwitzZeta_eq_mathlib_re`, `hurwitzZeta_eq_lerchZeta_zero_re`,
  `extendedPolygamma_eq_gamma_mul_hurwitzZeta`,
  `extendedPolygamma_sub_one_eq_gamma_mul_hurwitzZeta`.
* `\label{zp-af}`: `tendsto_rpow_mul_hurwitzZeta_nhdsGT_zero`,
  `tendsto_rpow_sub_one_mul_hurwitzZeta_atTop`.
* Kernel second derivative and `θ ≥ 0` / `θ ≤ -1` characterization (lines 647–655):
  `deriv2_log_rpow_add_one_div_one_sub_exp`,
  `deriv2_log_rpow_add_one_div_one_sub_exp_nonpos_iff`,
  `deriv2_log_rpow_add_one_div_one_sub_exp_nonneg_iff`,
  `logConcaveOnIoi_rpow_add_one_div_one_sub_exp_iff`,
  `strictLogConcaveOnIoi_rpow_add_one_div_one_sub_exp_iff`,
  `logConvexOnIoi_rpow_add_one_div_one_sub_exp_iff`,
  `strictLogConvexOnIoi_rpow_add_one_div_one_sub_exp_iff`.
* `\label{P-gTd-cm-ep}`, `\label{Ppi/qi<>}`: `prop_extendedPolygamma_cm_lower`,
  `prop_extendedPolygamma_cm_upper`, `prop_extendedPolygamma_ratio_bounds`.
* `\label{P-gTd-cm-Hz}`, `\label{Pzpj/zqj<>}`: `prop_hurwitzZeta_cm_lower`,
  `prop_hurwitzZeta_cm_upper`, `prop_hurwitzZeta_ratio_bounds`.
* `\label{Pzpj/zqj<>s}`, `\label{R-CP1}`: `hurwitzZeta_turan_bounds`,
  `strictLogConvexOnSet_hurwitzZeta`, `strictLogConcaveOnSet_sub_one_mul_hurwitzZeta`,
  `strictLogConvexOnSet_rpow_mul_hurwitzZeta`,
  `strictLogConcaveOnSet_sub_one_mul_rpow_mul_hurwitzZeta`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10954

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Nat

/-! ### 1. Extended Polygamma and Hurwitz Zeta Functions -/

section ExtendedPolygammaAndHurwitzZeta

/-- The extended polygamma function `ψ_p(x) = ∫₀^∞ (t^p / (1 - e^{-t})) e^{-xt} dt`. -/
noncomputable def extendedPolygamma (p x : ℝ) : ℝ :=
  laplaceMoment (fun t ↦ 1 / (1 - Real.exp (-t))) p x

/-- Unfolding lemma for `extendedPolygamma`. -/
theorem extendedPolygamma_def (p x : ℝ) :
    extendedPolygamma p x = laplaceMoment (fun t ↦ 1 / (1 - Real.exp (-t))) p x := rfl

/-- Integral representation `ψ_p(x) = ∫₀^∞ (t ^ p / (1 - e^{-t})) * e^{-xt} dt`. -/
theorem extendedPolygamma_eq_integral (p x : ℝ) :
    extendedPolygamma p x =
      ∫ t in Set.Ioi 0, (t ^ p / (1 - Real.exp (-t))) * Real.exp (-(x * t)) := by
  rw [extendedPolygamma_def, laplaceMoment_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- For integer orders `m ≥ 1` and `x > 0`, `extendedPolygamma m x = (-1)^(m - 1) * ψ^(m)(x)`. -/
theorem extendedPolygamma_natCast_eq (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    extendedPolygamma m x = (-1 : ℝ) ^ (m - 1) * Real.polygamma m x := by
  have hsign : (-1 : ℝ) ^ (m - 1) = (-1 : ℝ) ^ (m + 1) := by
    rw [show m + 1 = (m - 1) + 2 by omega, pow_add]
    norm_num
  rw [hsign, extendedPolygamma_def, laplaceMoment_def,
    Real.neg_one_pow_mul_polygamma_eq_integral hm hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Real.rpow_natCast, show -(x * t) = -x * t by ring]
  ring

/-- The Hurwitz zeta function `ζ(p, x) = ∑_{k=0}^∞ (k + x)^(-p)`. -/
noncomputable def hurwitzZeta (p x : ℝ) : ℝ :=
  ∑' k : ℕ, (k + x) ^ (-p)

/-- Unfolding lemma for `hurwitzZeta`. -/
theorem hurwitzZeta_def (p x : ℝ) :
    hurwitzZeta p x = ∑' k : ℕ, (k + x) ^ (-p) := rfl

/-- Reciprocal-power series form `ζ(p, x) = ∑_{k=0}^∞ 1 / (k + x) ^ p` for `x ≥ 0`. -/
theorem hurwitzZeta_eq_tsum_one_div (p : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    hurwitzZeta p x = ∑' k : ℕ, 1 / (k + x) ^ p := by
  rw [hurwitzZeta_def]
  exact tsum_congr fun k ↦ by rw [one_div, Real.rpow_neg (by positivity)]

/-- Summability of the Hurwitz zeta series `∑' k : ℕ, (k + x) ^ (-p)` for `p > 1` and `x > 0`. -/
theorem summable_hurwitzZeta {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    Summable (fun k : ℕ ↦ (k + x) ^ (-p)) := by
  rw [← summable_nat_add_iff 1]
  have hk_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-p)) :=
    (Real.summable_one_div_nat_rpow.mpr hp).congr fun k ↦ by
      rw [one_div, Real.rpow_neg (Nat.cast_nonneg k)]
  have hbase : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-p)) :=
    (summable_nat_add_iff 1).mpr hk_sum
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hbase
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : ((k + 1 : ℕ) : ℝ) ≤ _ + x)
    (by linarith)

/-- Positivity of `hurwitzZeta p x` for `p > 1` and `x > 0`. -/
theorem hurwitzZeta_pos {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    0 < hurwitzZeta p x := by
  rw [hurwitzZeta_def]
  exact (summable_hurwitzZeta hp hx).tsum_pos (fun k ↦ by positivity) 0 (by positivity)

private lemma hurwitzZeta_mathlib_eq_ofReal {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZeta (x : UnitAddCircle) p = (hurwitzZeta p x : ℂ) := by
  have hs : HasSum (fun k : ℕ ↦ (k + x) ^ (-p)) (hurwitzZeta p x) :=
    (summable_hurwitzZeta hp hx.1).hasSum
  have hfun : (fun k : ℕ ↦ (((k + x) ^ (-p) : ℝ) : ℂ)) =
      fun k : ℕ ↦ 1 / ((k : ℂ) + x) ^ (p : ℂ) := funext fun k ↦ by
    have hkx : 0 < (k : ℝ) + x := by linarith [Nat.cast_nonneg (α := ℝ) k, hx.1]
    rw [Complex.ofReal_cpow hkx.le (-p), Complex.ofReal_neg, Complex.cpow_neg,
      Complex.ofReal_add, Complex.ofReal_natCast, one_div]
  have hsc : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + x) ^ (p : ℂ)) (hurwitzZeta p x : ℂ) :=
    hfun ▸ Complex.hasSum_ofReal.mpr hs
  exact (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (Ioc_subset_Icc_self hx)
    (by simpa using hp)).unique hsc

/-- Bridge to Mathlib's `HurwitzZeta.hurwitzZeta`: for `p > 1` and `x ∈ (0, 1]`,
`hurwitzZeta p x` equals `(HurwitzZeta.hurwitzZeta (x : UnitAddCircle) p).re`. -/
theorem hurwitzZeta_eq_mathlib_re {p x : ℝ} (hp : 1 < p) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    hurwitzZeta p x = (HurwitzZeta.hurwitzZeta (x : UnitAddCircle) p).re := by
  rw [hurwitzZeta_mathlib_eq_ofReal hp hx, Complex.ofReal_re]

/-- Imaginary part of Mathlib's `HurwitzZeta.hurwitzZeta` at real `p > 1` and `x ∈ (0, 1]`. -/
theorem hurwitzZeta_mathlib_im {p x : ℝ} (hp : 1 < p) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (HurwitzZeta.hurwitzZeta (x : UnitAddCircle) p).im = 0 := by
  rw [hurwitzZeta_mathlib_eq_ofReal hp hx, Complex.ofReal_im]

/-- Global bridge for all `x > 0` to PaperLib's `lerchZeta`: for `p > 1` and `x > 0`,
`hurwitzZeta p x` equals `(lerchZeta 0 x (p : ℂ)).re`. -/
theorem hurwitzZeta_eq_lerchZeta_zero_re {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    hurwitzZeta p x = (lerchZeta 0 x (p : ℂ)).re := by
  have hs : HasSum (fun k : ℕ ↦ (k + x) ^ (-p)) (hurwitzZeta p x) :=
    (summable_hurwitzZeta hp hx).hasSum
  have hfun : (fun k : ℕ ↦ (((k + x) ^ (-p) : ℝ) : ℂ)) =
      fun k : ℕ ↦ 1 / ((k + x : ℝ) : ℂ) ^ (p : ℂ) := funext fun k ↦ by
    have hkx : 0 < (k : ℝ) + x := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Complex.ofReal_cpow hkx.le (-p), Complex.ofReal_neg, Complex.cpow_neg, one_div]
  have hsc : HasSum (fun k : ℕ ↦ 1 / ((k + x : ℝ) : ℂ) ^ (p : ℂ)) (hurwitzZeta p x : ℂ) :=
    hfun ▸ Complex.hasSum_ofReal.mpr hs
  rw [lerchZeta_eq_tsum_of_one_lt_re 0 hx (by simpa using hp)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [hsc.tsum_eq, Complex.ofReal_re]

/-- Shift identity for `hurwitzZeta`: `ζ(p, x) = ζ(p, x + 1) + x^(-p)` for `p > 1` and `x > 0`. -/
theorem hurwitzZeta_eq_add_one {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    hurwitzZeta p x = hurwitzZeta p (x + 1) + x ^ (-p) := by
  rw [hurwitzZeta_def, (summable_hurwitzZeta hp hx).tsum_eq_zero_add, Nat.cast_zero, zero_add,
    add_comm (x ^ (-p)), hurwitzZeta_def]
  congr 1
  exact tsum_congr fun k ↦ by push_cast; ring_nf

private lemma riemannZeta_ofReal_eq {p : ℝ} (hp : 1 < p) :
    riemannZeta p = (hurwitzZeta p 1 : ℂ) := by
  have hs : HasSum (fun k : ℕ ↦ (k + 1 : ℝ) ^ (-p)) (hurwitzZeta p 1) :=
    (summable_hurwitzZeta hp zero_lt_one).hasSum
  have hfun : (fun k : ℕ ↦ (((k + 1 : ℝ) ^ (-p) : ℝ) : ℂ)) =
      fun k : ℕ ↦ 1 / ((k : ℂ) + 1) ^ (p : ℂ) := funext fun k ↦ by
    rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ k + 1) (-p), Complex.ofReal_neg,
      Complex.cpow_neg, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, one_div]
  have hsc : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) ^ (p : ℂ)) (hurwitzZeta p 1 : ℂ) :=
    hfun ▸ Complex.hasSum_ofReal.mpr hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hp), hsc.tsum_eq]

/-- Value at `x = 1`: `hurwitzZeta p 1 = (riemannZeta p).re` for `p > 1`. -/
theorem hurwitzZeta_one_eq_riemannZeta {p : ℝ} (hp : 1 < p) :
    hurwitzZeta p 1 = (riemannZeta p).re := by
  rw [riemannZeta_ofReal_eq hp, Complex.ofReal_re]

private lemma one_div_one_sub_exp_neg_le {t : ℝ} (ht : 0 < t) :
    1 / (1 - Real.exp (-t)) ≤ 3 * t⁻¹ + 2 := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have hexp_t : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    have hlow : t / 3 < 1 - Real.exp (-t) := by
      have h1 : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (neg_le_neg ht1)
      have h2 : (1 / 3 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
        exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : 1 - Real.exp (-t) = Real.exp (-t) * (Real.exp t - 1) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [h3]
      nlinarith
    have hdiv : 1 / (1 - Real.exp (-t)) < 3 * t⁻¹ := by
      rw [one_div, show 3 * t⁻¹ = (t / 3)⁻¹ by ring]
      exact inv_strictAnti₀ (by positivity) hlow
    linarith
  · have hlow : (1 / 2 : ℝ) < 1 - Real.exp (-t) := by
      have h1 : Real.exp (-t) < Real.exp (-1) := Real.exp_lt_exp.mpr (neg_lt_neg ht1)
      have h2 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.add_one_lt_exp one_ne_zero]
      linarith
    have hdiv : 1 / (1 - Real.exp (-t)) < 2 := by
      rw [one_div, show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by positivity) hlow
    have h3t : 0 ≤ 3 * t⁻¹ := by positivity
    linarith

/-- Half-line integrability of `t ^ p * (1 / (1 - exp (-t))) * exp (-(x * t))` for `p > 0`
and `x > 0`. -/
theorem integrableOn_rpow_div_one_sub_exp_mul_exp {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * (1 / (1 - Real.exp (-t))) * Real.exp (-(x * t)))
      (Set.Ioi 0) := by
  have hdom : IntegrableOn
      (fun t : ℝ ↦ 3 * (t ^ (p - 1) * Real.exp (-(x * t))) +
        2 * (t ^ ((p + 1) - 1) * Real.exp (-(x * t)))) (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hp hx).const_mul 3 |>.add
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < p + 1) hx).const_mul 2)
  refine Integrable.mono' hdom (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have h1m : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  rw [Real.norm_of_nonneg (by positivity)]
  rw [show t ^ (p - 1) = t ^ p * t⁻¹ by rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one],
    add_sub_cancel_right]
  have hmul : t ^ p * (1 / (1 - Real.exp (-t))) * Real.exp (-(x * t)) ≤
      t ^ p * (3 * t⁻¹ + 2) * Real.exp (-(x * t)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_div_one_sub_exp_neg_le ht) (Real.rpow_nonneg ht.le p))
      (Real.exp_pos _).le
  linarith

/-- Gamma-Hurwitz factorization of `extendedPolygamma`: for `p > 0` and `x > 0`,
`ψ_p(x) = Γ(p + 1) * ζ(p + 1, x)`. -/
theorem extendedPolygamma_eq_gamma_mul_hurwitzZeta {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    extendedPolygamma p x = Real.Gamma (p + 1) * hurwitzZeta (p + 1) x := by
  rw [extendedPolygamma_def, laplaceMoment_def]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ t ^ p * (1 / (1 - Real.exp (-t))) * Real.exp (-(x * t)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
      have : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
      positivity
  rw [integral_eq_lintegral_of_nonneg_ae hnn (Measurable.aestronglyMeasurable (by fun_prop))]
  let g : ℕ → ℝ → ℝ := fun k t ↦ t ^ p * Real.exp (-((x + k) * t))
  have hg_nn (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ g k t := by dsimp [g]; positivity
  have hpoint (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
      ENNReal.ofReal (t ^ p * (1 / (1 - Real.exp (-t))) * Real.exp (-(x * t))) =
        ∑' k : ℕ, ENNReal.ofReal (g k t) := by
    have hfun_geo : (fun k : ℕ ↦ Real.exp (-t) ^ k) = fun k : ℕ ↦ Real.exp (-(k : ℝ) * t) :=
      funext fun k ↦ by rw [← Real.exp_nat_mul]; ring_nf
    have hgeo : HasSum (fun k : ℕ ↦ Real.exp (-(k : ℝ) * t)) ((1 - Real.exp (-t))⁻¹) :=
      hfun_geo ▸ hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    have hfun_g : (fun k : ℕ ↦ (t ^ p * Real.exp (-(x * t))) * Real.exp (-(k : ℝ) * t)) =
        fun k : ℕ ↦ g k t := funext fun k ↦ by
      dsimp only [g]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hval_g : (t ^ p * Real.exp (-(x * t))) * (1 - Real.exp (-t))⁻¹ =
        t ^ p * (1 / (1 - Real.exp (-t))) * Real.exp (-(x * t)) := by
      rw [one_div]; ring
    have hsum : HasSum (fun k : ℕ ↦ g k t)
        (t ^ p * (1 / (1 - Real.exp (-t))) * Real.exp (-(x * t))) :=
      hfun_g ▸ hval_g ▸ hgeo.mul_left (t ^ p * Real.exp (-(x * t)))
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nn k ht) hsum.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpoint,
    lintegral_tsum fun k ↦ (by fun_prop : Measurable fun t ↦ ENNReal.ofReal (g k t)).aemeasurable]
  have hterm (k : ℕ) : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g k t) =
      ENNReal.ofReal (Real.Gamma (p + 1) * (k + x) ^ (-(p + 1))) := by
    have hxk : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hint : IntegrableOn (g k) (Set.Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (by linarith) hxk).congr_fun
        (fun t _ ↦ by dsimp [g]; rw [add_sub_cancel_right]) measurableSet_Ioi
    have hval : ∫ t in Set.Ioi (0 : ℝ), g k t = Real.Gamma (p + 1) * (k + x) ^ (-(p + 1)) := by
      have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (by linarith) hxk
      rw [add_sub_cancel_right, one_div, Real.inv_rpow hxk.le, ← Real.rpow_neg hxk.le] at he
      change ∫ t in Set.Ioi (0 : ℝ), t ^ p * Real.exp (-((x + k) * t)) = _
      rw [he, mul_comm, add_comm x (k : ℝ)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ hg_nn k ht), hval]
  simp_rw [hterm]
  have hsum_hz := (summable_hurwitzZeta (by linarith : 1 < p + 1) hx).mul_left (Real.Gamma (p + 1))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
    (by positivity)) hsum_hz, tsum_mul_left, ← hurwitzZeta_def,
    ENNReal.toReal_ofReal (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (hurwitzZeta_pos (by linarith : 1 < p + 1) hx).le)]

/-- Shifted Gamma-Hurwitz factorization: for `p > 1` and `x > 0`,
`ψ_{p - 1}(x) = Γ(p) * ζ(p, x)`. -/
theorem extendedPolygamma_sub_one_eq_gamma_mul_hurwitzZeta {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    extendedPolygamma (p - 1) x = Real.Gamma p * hurwitzZeta p x := by
  have h := extendedPolygamma_eq_gamma_mul_hurwitzZeta (sub_pos.mpr hp) hx
  rwa [sub_add_cancel] at h

end ExtendedPolygammaAndHurwitzZeta

/-! ### 2. Asymptotic Formulas at `0⁺` and `∞` -/

section Asymptotics

/-- Boundary asymptotic at `0⁺`: for `p > 1`, `x ^ p * ζ(p, x) → 1` as `x → 0⁺`. -/
theorem tendsto_rpow_mul_hurwitzZeta_nhdsGT_zero {p : ℝ} (hp : 1 < p) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ p * hurwitzZeta p x) (𝓝[>] 0) (nhds 1) := by
  have heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      x ^ p * hurwitzZeta p x = x ^ p * hurwitzZeta p (x + 1) + 1 := fun x hx ↦ by
    rw [hurwitzZeta_eq_add_one hp hx.1, mul_add, ← Real.rpow_add hx.1, add_neg_cancel,
      Real.rpow_zero]
  have hrpow : Filter.Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (nhds 0) := by
    have hcont := (Real.continuousAt_rpow_const 0 p (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hmid : Filter.Tendsto (fun x : ℝ ↦ x ^ p * hurwitzZeta p (x + 1)) (𝓝[>] 0) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hrpow.mul_const (hurwitzZeta p 1)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      exact mul_nonneg (Real.rpow_nonneg hx.1.le p) (hurwitzZeta_pos hp (by linarith [hx.1])).le
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.1.le p)
      rw [hurwitzZeta_def, hurwitzZeta_def]
      exact (summable_hurwitzZeta hp (by linarith [hx.1])).tsum_le_tsum
        (fun k ↦ Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < k + 1)
          (by linarith [hx.1]) (by linarith)) (summable_hurwitzZeta hp zero_lt_one)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ x ^ p * hurwitzZeta p (x + 1) + 1) (𝓝[>] 0)
      (nhds 1) := by
    simpa using hmid.add tendsto_const_nhds
  exact hlim.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ (heq x hx).symm)

private lemma hurwitzZeta_integral_bounds {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    x ^ (-(p - 1)) / (p - 1) ≤ hurwitzZeta p x ∧
      hurwitzZeta p x ≤ x ^ (-p) + x ^ (-(p - 1)) / (p - 1) := by
  have hint_step : ∀ k : ℕ,
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-p)) volume (x + k) (x + (k + 1 : ℕ)) := fun k ↦
    intervalIntegral.intervalIntegrable_rpow (Or.inr fun hmem ↦ by
      rw [Set.uIcc_of_le (by push_cast; linarith)] at hmem
      linarith [hmem.1, Nat.cast_nonneg (α := ℝ) k])
  have hint_eval (N : ℕ) :
      (∫ t in x..(x + N), t ^ (-p)) = (x ^ (-(p - 1)) - (x + N) ^ (-(p - 1))) / (p - 1) := by
    rw [integral_rpow (Or.inr ⟨by linarith, fun hmem ↦ by
      rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])] at hmem
      linarith [hmem.1]⟩), show -p + 1 = -(p - 1) by ring, div_neg, ← neg_div, neg_sub]
  have hsum_int (N : ℕ) :
      (∑ k ∈ Finset.range N, ∫ t in (x + k)..(x + (k + 1 : ℕ)), t ^ (-p)) =
        (x ^ (-(p - 1)) - (x + N) ^ (-(p - 1))) / (p - 1) := by
    have hs := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ x + k) (n := N) (fun k _ ↦ hint_step k)
    rw [Nat.cast_zero, add_zero, hint_eval N] at hs
    exact hs
  have hlow_N (N : ℕ) :
      (x ^ (-(p - 1)) - (x + N) ^ (-(p - 1))) / (p - 1) ≤
        ∑ k ∈ Finset.range N, (k + x) ^ (-p) := by
    rw [← hsum_int N]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc (∫ t in (x + k)..(x + (k + 1 : ℕ)), t ^ (-p))
        ≤ ∫ _ in (x + k)..(x + (k + 1 : ℕ)), (k + x) ^ (-p) := by
          refine intervalIntegral.integral_mono_on (by push_cast; linarith) (hint_step k)
            intervalIntegrable_const fun t ht ↦ ?_
          rw [add_comm (k : ℝ) x]
          exact Real.rpow_le_rpow_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k]) ht.1
            (by linarith)
      _ = (k + x) ^ (-p) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  have hup_N (N : ℕ) :
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) + x) ^ (-p) ≤
        (x ^ (-(p - 1)) - (x + N) ^ (-(p - 1))) / (p - 1) := by
    rw [← hsum_int N]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc ((k + 1 : ℕ) + x) ^ (-p)
        = ∫ _ in (x + k)..(x + (k + 1 : ℕ)), ((k + 1 : ℕ) + x) ^ (-p) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      _ ≤ ∫ t in (x + k)..(x + (k + 1 : ℕ)), t ^ (-p) := by
          refine intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const
            (hint_step k) fun t ht ↦ ?_
          rw [add_comm ((k + 1 : ℕ) : ℝ) x]
          exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k])
            ht.2 (by linarith)
  have hlow_lim : Filter.Tendsto
      (fun N : ℕ ↦ (x ^ (-(p - 1)) - (x + N) ^ (-(p - 1))) / (p - 1))
      Filter.atTop (nhds (x ^ (-(p - 1)) / (p - 1))) := by
    simpa using (tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop))).div_const (p - 1)
  have hsum1 := (summable_hurwitzZeta hp hx).hasSum.tendsto_sum_nat
  have hsum2 := ((summable_nat_add_iff 1).mpr (summable_hurwitzZeta hp hx)).hasSum.tendsto_sum_nat
  refine ⟨le_of_tendsto_of_tendsto hlow_lim hsum1 (Eventually.of_forall hlow_N), ?_⟩
  have hup_lim : (∑' k : ℕ, ((k + 1 : ℕ) + x) ^ (-p)) ≤ x ^ (-(p - 1)) / (p - 1) :=
    le_of_tendsto_of_tendsto hsum2 hlow_lim
      (Eventually.of_forall fun N ↦ by simpa [Nat.cast_add, Nat.cast_one] using hup_N N)
  rw [hurwitzZeta_def, (summable_hurwitzZeta hp hx).tsum_eq_zero_add, Nat.cast_zero, zero_add]
  linarith

/-- Infinity asymptotic: for `p > 1`, `x ^ (p - 1) * ζ(p, x) → 1 / (p - 1)` as `x → ∞`. -/
theorem tendsto_rpow_sub_one_mul_hurwitzZeta_atTop {p : ℝ} (hp : 1 < p) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ (p - 1) * hurwitzZeta p x) Filter.atTop
      (nhds (1 / (p - 1))) := by
  have hup_lim : Filter.Tendsto (fun x : ℝ ↦ x⁻¹ + 1 / (p - 1)) Filter.atTop
      (nhds (1 / (p - 1))) := by
    simpa using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := 1 / (p - 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hmul := mul_le_mul_of_nonneg_left (hurwitzZeta_integral_bounds hp hx).1
      (Real.rpow_nonneg hx.le (p - 1))
    have hid : x ^ (p - 1) * (x ^ (-(p - 1)) / (p - 1)) = 1 / (p - 1) := by
      rw [mul_div_assoc', ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hmul := mul_le_mul_of_nonneg_left (hurwitzZeta_integral_bounds hp hx).2
      (Real.rpow_nonneg hx.le (p - 1))
    have hid : x ^ (p - 1) * (x ^ (-p) + x ^ (-(p - 1)) / (p - 1)) = x⁻¹ + 1 / (p - 1) := by
      rw [mul_add, ← Real.rpow_add hx, show (p - 1) + (-p) = (-1 : ℝ) by ring,
        Real.rpow_neg_one, mul_div_assoc', ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    linarith

end Asymptotics

/-! ### 3. Kernel Log-Concavity and Log-Convexity -/

section KernelLogConcavityConvexity

private lemma sinh_gt_self_of_pos {t : ℝ} (ht : 0 < t) : t < Real.sinh t := by
  let g : ℝ → ℝ := fun u ↦ Real.sinh u - u
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      ((Real.continuous_sinh.sub continuous_id).continuousOn) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hd : HasDerivAt g (Real.cosh u - 1) u := (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
    rw [hd.deriv]
    have hmul : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hid : Real.cosh u - 1 = (Real.exp u - 1) ^ 2 / (2 * Real.exp u) := by
      rw [Real.cosh_eq]
      field_simp [(Real.exp_pos u).ne']
      calc Real.exp u * (Real.exp u + Real.exp (-u) - 2)
          = Real.exp u ^ 2 - 2 * Real.exp u + Real.exp u * Real.exp (-u) := by ring
        _ = (Real.exp u - 1) ^ 2 := by rw [hmul]; ring
    rw [hid]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))) (by positivity)
  have h0 : g 0 < g t := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht
  simp only [g, Real.sinh_zero, sub_zero] at h0
  linarith

private lemma cosh_gt_one_add_sq_div_two_of_pos {t : ℝ} (ht : 0 < t) :
    1 + t ^ 2 / 2 < Real.cosh t := by
  let g : ℝ → ℝ := fun u ↦ Real.cosh u - 1 - u ^ 2 / 2
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hd : HasDerivAt g (Real.sinh u - u) u :=
      (((Real.hasDerivAt_cosh u).sub (hasDerivAt_const u 1)).sub
        ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by ring)
    rw [hd.deriv, sub_pos]
    exact sinh_gt_self_of_pos hu
  have h0 : g 0 < g t := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht
  simp only [g, Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at h0
  linarith

private lemma exp_sub_one_sq_gt_sq_mul_exp {t : ℝ} (ht : 0 < t) :
    t ^ 2 * Real.exp t < (Real.exp t - 1) ^ 2 := by
  have hcosh := cosh_gt_one_add_sq_div_two_of_pos ht
  have hid : (Real.exp t - 1) ^ 2 - t ^ 2 * Real.exp t =
      2 * Real.exp t * (Real.cosh t - 1 - t ^ 2 / 2) := by
    rw [Real.cosh_eq]
    have hmul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (Real.exp t - 1) ^ 2 - t ^ 2 * Real.exp t
        = Real.exp t ^ 2 - 2 * Real.exp t + Real.exp t * Real.exp (-t) - t ^ 2 * Real.exp t := by
          rw [hmul]; ring
      _ = 2 * Real.exp t * ((Real.exp t + Real.exp (-t)) / 2 - 1 - t ^ 2 / 2) := by ring
  have hpos : 0 < 2 * Real.exp t * (Real.cosh t - 1 - t ^ 2 / 2) :=
    mul_pos (mul_pos zero_lt_two (Real.exp_pos t)) (by linarith)
  linarith

private lemma hasDerivAt_log_rpow_mul_one_div_one_sub_exp {theta u : ℝ} (hu : 0 < u) :
    HasDerivAt (Real.log ∘ fun v ↦ v ^ theta * (1 / (1 - Real.exp (-v))))
      (theta * u⁻¹ - Real.exp (-u) / (1 - Real.exp (-u))) u := by
  let L : ℝ → ℝ := fun v ↦ theta * Real.log v - Real.log (1 - Real.exp (-v))
  have h1m : 1 - Real.exp (-u) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))).ne'
  have hd_exp : HasDerivAt (fun v ↦ 1 - Real.exp (-v)) (Real.exp (-u)) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg)).congr_deriv (by ring)
  have hd_log_comp : HasDerivAt (Real.log ∘ fun v ↦ 1 - Real.exp (-v))
      (Real.exp (-u) / (1 - Real.exp (-u))) u :=
    ((Real.hasDerivAt_log h1m).comp u hd_exp).congr_deriv (by ring)
  have hd_log : HasDerivAt (fun v ↦ Real.log (1 - Real.exp (-v)))
      (Real.exp (-u) / (1 - Real.exp (-u))) u := hd_log_comp
  have hdL : HasDerivAt L (theta * u⁻¹ - Real.exp (-u) / (1 - Real.exp (-u))) u :=
    ((Real.hasDerivAt_log hu.ne').const_mul theta).sub hd_log
  refine hdL.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hu] with v (hv : 0 < v)
  have h1mv : 0 < 1 - Real.exp (-v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv))
  simp only [Function.comp_apply, L, one_div]
  rw [Real.log_mul (Real.rpow_pos_of_pos hv theta).ne' (inv_pos.mpr h1mv).ne',
    Real.log_rpow hv, Real.log_inv]
  ring

private lemma hasDerivAt_deriv_log_rpow_mul_one_div_one_sub_exp {theta t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (Real.log ∘ fun u ↦ u ^ theta * (1 / (1 - Real.exp (-u)))))
      (-theta / t ^ 2 + Real.exp t / (Real.exp t - 1) ^ 2) t := by
  let L₁ : ℝ → ℝ := fun u ↦ theta * u⁻¹ - Real.exp (-u) / (1 - Real.exp (-u))
  have hL₁_eq : deriv (Real.log ∘ fun u ↦ u ^ theta * (1 / (1 - Real.exp (-u)))) =ᶠ[𝓝 t] L₁ := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
    exact (hasDerivAt_log_rpow_mul_one_div_one_sub_exp hu).deriv
  have h1m : 1 - Real.exp (-t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  have hd_inv : HasDerivAt (fun u ↦ theta * u⁻¹) (-theta / t ^ 2) t :=
    ((hasDerivAt_inv ht.ne').const_mul theta).congr_deriv (by ring)
  have hd_num : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-t)) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
  have hd_den : HasDerivAt (fun u ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub hd_num).congr_deriv (by ring)
  have hd_quot : HasDerivAt (fun u ↦ Real.exp (-u) / (1 - Real.exp (-u)))
      (-Real.exp (-t) / (1 - Real.exp (-t)) ^ 2) t :=
    (hd_num.div hd_den h1m).congr_deriv (by ring)
  have hmul : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden_eq : (Real.exp t - 1) ^ 2 = Real.exp t ^ 2 * (1 - Real.exp (-t)) ^ 2 := by
    calc (Real.exp t - 1) ^ 2 = (Real.exp t * (1 - Real.exp (-t))) ^ 2 := by
          rw [mul_sub, mul_one, hmul]
      _ = Real.exp t ^ 2 * (1 - Real.exp (-t)) ^ 2 := mul_pow _ _ 2
  have hterm_eq : Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 =
      Real.exp t / (Real.exp t - 1) ^ 2 := by
    rw [hden_eq]
    calc Real.exp (-t) / (1 - Real.exp (-t)) ^ 2
        = (Real.exp t ^ 2 * Real.exp (-t)) / (Real.exp t ^ 2 * (1 - Real.exp (-t)) ^ 2) := by
          rw [mul_div_mul_left _ _ (sq_pos_of_pos (Real.exp_pos t)).ne']
      _ = Real.exp t / (Real.exp t ^ 2 * (1 - Real.exp (-t)) ^ 2) := by
          congr 1; rw [sq, mul_assoc, hmul, mul_one]
  have hd_L₁ : HasDerivAt L₁ (-theta / t ^ 2 + Real.exp t / (Real.exp t - 1) ^ 2) t :=
    (hd_inv.sub hd_quot).congr_deriv (by rw [← hterm_eq]; ring)
  exact hd_L₁.congr_of_eventuallyEq hL₁_eq

private lemma deriv2_log_rpow_mul_one_div_one_sub_exp {theta t : ℝ} (ht : 0 < t) :
    deriv^[2] (Real.log ∘ fun u ↦ u ^ theta * (1 / (1 - Real.exp (-u)))) t =
      -theta / t ^ 2 + Real.exp t / (Real.exp t - 1) ^ 2 := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_log_rpow_mul_one_div_one_sub_exp ht).deriv

/-- Second-derivative formula for `t ↦ log (t ^ (theta + 1) / (1 - exp (-t)))` on `(0, ∞)`. -/
theorem deriv2_log_rpow_add_one_div_one_sub_exp {theta t : ℝ} (ht : 0 < t) :
    deriv^[2] (Real.log ∘ fun u ↦ u ^ (theta + 1) / (1 - Real.exp (-u))) t =
      -(1 / t ^ 2) * (theta + 1 - t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2) := by
  have heq : (fun u : ℝ ↦ u ^ (theta + 1) / (1 - Real.exp (-u))) =
      fun u ↦ u ^ (theta + 1) * (1 / (1 - Real.exp (-u))) := by ext u; ring
  rw [heq, deriv2_log_rpow_mul_one_div_one_sub_exp ht]
  field_simp [ht.ne', (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))).ne']
  ring

private lemma continuousOn_log_rpow_mul_one_div_one_sub_exp (theta : ℝ) :
    ContinuousOn (Real.log ∘ fun t : ℝ ↦ t ^ theta * (1 / (1 - Real.exp (-t)))) (Set.Ioi 0) := by
  refine ContinuousOn.log ?_ fun t (ht : 0 < t) ↦ ?_
  · refine (ContinuousOn.rpow_const continuousOn_id fun t (ht : 0 < t) ↦ Or.inl ht.ne').mul
      (continuousOn_const.div (continuousOn_const.sub (Real.continuous_exp.comp
        continuous_neg).continuousOn) fun t (ht : 0 < t) ↦
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne')
  · have h1m : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    positivity

private lemma tendsto_sq_mul_exp_div_exp_sub_one_sq_nhdsGT_zero :
    Filter.Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2) (𝓝[>] 0) (nhds 1) := by
  have hsl : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp t - 1)) (𝓝[>] 0) (nhds 1) := by
    simpa [smul_eq_mul] using (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  have hexp0 : Filter.Tendsto Real.exp (𝓝[>] 0) (nhds 1) := by
    simpa using (Real.continuous_exp.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Filter.Tendsto (fun t : ℝ ↦ ((t⁻¹ * (Real.exp t - 1))⁻¹) ^ 2 * Real.exp t)
      (𝓝[>] 0) (nhds 1) := by
    simpa using ((hsl.inv₀ one_ne_zero).pow 2).mul hexp0
  refine hprod.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
  dsimp only
  have h1m : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
  rw [mul_inv, inv_inv]
  field_simp [ht.ne', h1m]

private lemma tendsto_sq_mul_exp_div_exp_sub_one_sq_atTop :
    Filter.Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2) Filter.atTop
      (nhds 0) := by
  have htop : Filter.Tendsto (fun t : ℝ ↦ 108 * t⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (108 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have h1m : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht0)
    positivity
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have hexp_cube : t ^ 3 / 27 ≤ Real.exp t := by
      have h1 : t / 3 ≤ 1 + t / 3 := by linarith
      have h2 : 1 + t / 3 ≤ Real.exp (t / 3) := by linarith [Real.add_one_le_exp (t / 3)]
      calc t ^ 3 / 27 = (t / 3) ^ 3 := by ring
        _ ≤ (1 + t / 3) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ ≤ (Real.exp (t / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
        _ = Real.exp t := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hexp_half : Real.exp t / 2 ≤ Real.exp t - 1 := by
      linarith [Real.add_one_le_exp t]
    have hsq : (Real.exp t / 2) ^ 2 ≤ (Real.exp t - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hexp_half 2
    calc t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2
        ≤ t ^ 2 * Real.exp t / (Real.exp t / 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = 4 * t ^ 2 / Real.exp t := by field_simp [(Real.exp_pos t).ne']; ring
      _ ≤ 4 * t ^ 2 / (t ^ 3 / 27) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_cube
      _ = 108 * t⁻¹ := by field_simp [ht0.ne']; ring

/-- Strict log-concavity on `(0, ∞)` of `t ↦ t ^ theta * (1 / (1 - exp (-t)))` for `theta ≥ 1`. -/
theorem strictLogConcaveOnIoi_one_div_one_sub_exp_mul_rpow {theta : ℝ} (htheta : 1 ≤ theta) :
    StrictLogConcaveOnIoi (fun t ↦ t ^ theta * (1 / (1 - Real.exp (-t)))) := by
  refine strictLogConcaveOnIoi_of_deriv2_neg (fun t ht ↦ ?_)
    (continuousOn_log_rpow_mul_one_div_one_sub_exp theta) fun t ht ↦ ?_
  · have h1m : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    positivity
  · rw [deriv2_log_rpow_mul_one_div_one_sub_exp ht]
    have hexp := exp_sub_one_sq_gt_sq_mul_exp ht
    have hden : 0 < (Real.exp t - 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))
    have hlt1 : Real.exp t / (Real.exp t - 1) ^ 2 < 1 / t ^ 2 := by
      rw [div_lt_div_iff₀ hden (sq_pos_of_pos ht)]
      linarith
    have hle2 : 1 / t ^ 2 ≤ theta / t ^ 2 := div_le_div_of_nonneg_right htheta (sq_nonneg t)
    have hneg_div : -theta / t ^ 2 = -(theta / t ^ 2) := by ring
    linarith

/-- Strict log-convexity on `(0, ∞)` of `t ↦ t ^ theta * (1 / (1 - exp (-t)))` for `theta ≤ 0`. -/
theorem strictLogConvexOnIoi_one_div_one_sub_exp_mul_rpow {theta : ℝ} (htheta : theta ≤ 0) :
    StrictLogConvexOnIoi (fun t ↦ t ^ theta * (1 / (1 - Real.exp (-t)))) := by
  refine strictLogConvexOnIoi_of_deriv2_pos (fun t ht ↦ ?_)
    (continuousOn_log_rpow_mul_one_div_one_sub_exp theta) fun t ht ↦ ?_
  · have h1m : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    positivity
  · rw [deriv2_log_rpow_mul_one_div_one_sub_exp ht]
    have h1 : 0 ≤ -theta / t ^ 2 := div_nonneg (neg_nonneg.mpr htheta) (sq_nonneg t)
    have h2 : 0 < Real.exp t / (Real.exp t - 1) ^ 2 :=
      div_pos (Real.exp_pos t) (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)))
    linarith

/-- Strict log-concavity on `(0, ∞)` of `t ↦ t ^ (theta + 1) / (1 - exp (-t))` for `theta ≥ 0`. -/
theorem strictLogConcaveOnIoi_rpow_add_one_div_one_sub_exp {theta : ℝ} (htheta : 0 ≤ theta) :
    StrictLogConcaveOnIoi (fun t ↦ t ^ (theta + 1) / (1 - Real.exp (-t))) := by
  have heq : (fun t : ℝ ↦ t ^ (theta + 1) / (1 - Real.exp (-t))) =
      fun t ↦ t ^ (theta + 1) * (1 / (1 - Real.exp (-t))) := by ext t; ring
  rw [heq]
  exact strictLogConcaveOnIoi_one_div_one_sub_exp_mul_rpow (by linarith)

/-- Strict log-convexity on `(0, ∞)` of `t ↦ t ^ (theta + 1) / (1 - exp (-t))` for `theta ≤ -1`. -/
theorem strictLogConvexOnIoi_rpow_add_one_div_one_sub_exp {theta : ℝ} (htheta : theta ≤ -1) :
    StrictLogConvexOnIoi (fun t ↦ t ^ (theta + 1) / (1 - Real.exp (-t))) := by
  have heq : (fun t : ℝ ↦ t ^ (theta + 1) / (1 - Real.exp (-t))) =
      fun t ↦ t ^ (theta + 1) * (1 / (1 - Real.exp (-t))) := by ext t; ring
  rw [heq]
  exact strictLogConvexOnIoi_one_div_one_sub_exp_mul_rpow (by linarith)

/-- Necessary and sufficient condition for `[log (t ^ (theta + 1) / (1 - exp (-t)))]'' ≤ 0` on
`(0, ∞)`. -/
theorem deriv2_log_rpow_add_one_div_one_sub_exp_nonpos_iff {theta : ℝ} :
    (∀ t > 0, deriv^[2] (Real.log ∘ fun u ↦ u ^ (theta + 1) / (1 - Real.exp (-u))) t ≤ 0) ↔
      0 ≤ theta := by
  constructor
  · intro h
    have hle : ∀ t > 0, t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2 ≤ theta + 1 := fun t ht ↦ by
      have ht2 := h t ht
      rw [deriv2_log_rpow_add_one_div_one_sub_exp ht] at ht2
      have hmul := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) ht2
      have hsimp : t ^ 2 * (-(1 / t ^ 2) * (theta + 1 -
          t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2)) =
          -(theta + 1 - t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2) := by
        field_simp [ht.ne']
      linarith
    have h1 : (1 : ℝ) ≤ theta + 1 := le_of_tendsto
      tendsto_sq_mul_exp_div_exp_sub_one_sq_nhdsGT_zero
      (eventually_mem_nhdsWithin.mono fun t ht ↦ hle t ht)
    linarith
  · intro htheta t ht
    rw [deriv2_log_rpow_add_one_div_one_sub_exp ht]
    have hexp := exp_sub_one_sq_gt_sq_mul_exp ht
    have hden : 0 < (Real.exp t - 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))
    have hlt1 : t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2 < 1 := (div_lt_one hden).mpr hexp
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by linarith)

/-- Necessary and sufficient condition for `0 ≤ [log (t ^ (theta + 1) / (1 - exp (-t)))]''` on
`(0, ∞)`. -/
theorem deriv2_log_rpow_add_one_div_one_sub_exp_nonneg_iff {theta : ℝ} :
    (∀ t > 0, 0 ≤ deriv^[2] (Real.log ∘ fun u ↦ u ^ (theta + 1) / (1 - Real.exp (-u))) t) ↔
      theta ≤ -1 := by
  constructor
  · intro h
    have hle : ∀ t > 0, theta + 1 ≤ t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2 := fun t ht ↦ by
      have ht2 := h t ht
      rw [deriv2_log_rpow_add_one_div_one_sub_exp ht] at ht2
      have hmul := mul_nonneg (sq_nonneg t) ht2
      have hsimp : t ^ 2 * (-(1 / t ^ 2) * (theta + 1 -
          t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2)) =
          -(theta + 1 - t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2) := by
        field_simp [ht.ne']
      linarith
    have h0 : theta + 1 ≤ 0 := ge_of_tendsto tendsto_sq_mul_exp_div_exp_sub_one_sq_atTop
      (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ hle t ht)
    linarith
  · intro htheta t ht
    rw [deriv2_log_rpow_add_one_div_one_sub_exp ht]
    have h1m : 0 < (Real.exp t - 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))
    have hpos : 0 < t ^ 2 * Real.exp t / (Real.exp t - 1) ^ 2 := by positivity
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (by linarith)

/-- Necessary and sufficient condition for log-concavity of `t ↦ t ^ (theta + 1) / (1 - exp (-t))`
on `(0, ∞)`. -/
theorem logConcaveOnIoi_rpow_add_one_div_one_sub_exp_iff {theta : ℝ} :
    Convex.LogConcaveOn (Set.Ioi 0) (fun t ↦ t ^ (theta + 1) / (1 - Real.exp (-t))) ↔
      0 ≤ theta := by
  constructor
  · intro hh
    refine deriv2_log_rpow_add_one_div_one_sub_exp_nonpos_iff.mp fun t ht ↦ ?_
    have heq : (Real.log ∘ fun u : ℝ ↦ u ^ (theta + 1) / (1 - Real.exp (-u))) =
        Real.log ∘ fun u ↦ u ^ (theta + 1) * (1 / (1 - Real.exp (-u))) := by
      ext u; dsimp only [Function.comp_apply]; congr 1; ring
    have heq' : (fun u : ℝ ↦ Real.log (u ^ (theta + 1) / (1 - Real.exp (-u)))) =
        Real.log ∘ fun u ↦ u ^ (theta + 1) * (1 / (1 - Real.exp (-u))) := heq
    have hconc : ConcaveOn ℝ (Set.Ioi 0)
        (Real.log ∘ fun u ↦ u ^ (theta + 1) * (1 / (1 - Real.exp (-u)))) :=
      heq' ▸ hh.concaveOn_log
    have hanti := hconc.antitoneOn_deriv fun u hu ↦
      (hasDerivAt_log_rpow_mul_one_div_one_sub_exp hu).differentiableAt
    have hd2 := hasDerivAt_deriv_log_rpow_mul_one_div_one_sub_exp (theta := theta + 1) ht
    rw [heq, Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
    exact le_of_tendsto hd2.tendsto_slope_zero_right
      (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦
        smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le)
          (sub_nonpos.mpr (hanti ht (by simp only [Set.mem_Ioi]; linarith) (by linarith))))
  · exact fun htheta ↦ (strictLogConcaveOnIoi_rpow_add_one_div_one_sub_exp htheta).logConcaveOn

/-- Necessary and sufficient condition for strict log-concavity of
`t ↦ t ^ (theta + 1) / (1 - exp (-t))` on `(0, ∞)`. -/
theorem strictLogConcaveOnIoi_rpow_add_one_div_one_sub_exp_iff {theta : ℝ} :
    StrictLogConcaveOnIoi (fun t ↦ t ^ (theta + 1) / (1 - Real.exp (-t))) ↔ 0 ≤ theta :=
  ⟨fun hh ↦ logConcaveOnIoi_rpow_add_one_div_one_sub_exp_iff.mp hh.logConcaveOn,
    strictLogConcaveOnIoi_rpow_add_one_div_one_sub_exp⟩

/-- Necessary and sufficient condition for log-convexity of `t ↦ t ^ (theta + 1) / (1 - exp (-t))`
on `(0, ∞)`. -/
theorem logConvexOnIoi_rpow_add_one_div_one_sub_exp_iff {theta : ℝ} :
    Convex.LogConvexOn (Set.Ioi 0) (fun t ↦ t ^ (theta + 1) / (1 - Real.exp (-t))) ↔
      theta ≤ -1 := by
  constructor
  · intro hh
    refine deriv2_log_rpow_add_one_div_one_sub_exp_nonneg_iff.mp fun t ht ↦ ?_
    have heq : (Real.log ∘ fun u : ℝ ↦ u ^ (theta + 1) / (1 - Real.exp (-u))) =
        Real.log ∘ fun u ↦ u ^ (theta + 1) * (1 / (1 - Real.exp (-u))) := by
      ext u; dsimp only [Function.comp_apply]; congr 1; ring
    have heq' : (fun u : ℝ ↦ Real.log (u ^ (theta + 1) / (1 - Real.exp (-u)))) =
        Real.log ∘ fun u ↦ u ^ (theta + 1) * (1 / (1 - Real.exp (-u))) := heq
    have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < u ^ (theta + 1) / (1 - Real.exp (-u)) :=
      fun u (hu : 0 < u) ↦ by
        have h1m : 0 < 1 - Real.exp (-u) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
        positivity
    have hconv : ConvexOn ℝ (Set.Ioi 0)
        (Real.log ∘ fun u ↦ u ^ (theta + 1) * (1 / (1 - Real.exp (-u)))) :=
      heq' ▸ hh.convexOn_log hpos
    have hmono := hconv.monotoneOn_deriv fun u hu ↦
      (hasDerivAt_log_rpow_mul_one_div_one_sub_exp hu).differentiableAt
    have hd2 := hasDerivAt_deriv_log_rpow_mul_one_div_one_sub_exp (theta := theta + 1) ht
    rw [heq, Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
    exact ge_of_tendsto hd2.tendsto_slope_zero_right
      (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦
        smul_nonneg (inv_nonneg.mpr hs.le)
          (sub_nonneg.mpr (hmono ht (by simp only [Set.mem_Ioi]; linarith) (by linarith))))
  · exact fun htheta ↦ (strictLogConvexOnIoi_rpow_add_one_div_one_sub_exp htheta).logConvexOn

/-- Necessary and sufficient condition for strict log-convexity of
`t ↦ t ^ (theta + 1) / (1 - exp (-t))` on `(0, ∞)`. -/
theorem strictLogConvexOnIoi_rpow_add_one_div_one_sub_exp_iff {theta : ℝ} :
    StrictLogConvexOnIoi (fun t ↦ t ^ (theta + 1) / (1 - Real.exp (-t))) ↔ theta ≤ -1 :=
  ⟨fun hh ↦ logConvexOnIoi_rpow_add_one_div_one_sub_exp_iff.mp hh.logConvexOn,
    strictLogConvexOnIoi_rpow_add_one_div_one_sub_exp⟩

end KernelLogConcavityConvexity

/-! ### 4. Complete Monotonicity and Ratio Bounds for Extended Polygamma -/

section ExtendedPolygammaProp

private lemma extendedPolygamma_kernel_meas :
    AEStronglyMeasurable (fun t : ℝ ↦ 1 / (1 - Real.exp (-t))) (volume.restrict (Set.Ioi 0)) :=
  Measurable.aestronglyMeasurable (by fun_prop)

private lemma extendedPolygamma_kernel_pos :
    ∀ t > 0, (0 : ℝ) < 1 / (1 - Real.exp (-t)) := fun t ht ↦ by
  have : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  positivity

private lemma extendedPolygamma_pos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    0 < extendedPolygamma p x := by
  rw [extendedPolygamma_eq_gamma_mul_hurwitzZeta hp hx]
  exact mul_pos (Real.Gamma_pos_of_pos (by linarith)) (hurwitzZeta_pos (by linarith) hx)

private lemma extendedPolygamma_cm_Ioi {p : ℝ} (hp : 0 < p) :
    TauCeti.IsCompletelyMonotoneOnIoi (extendedPolygamma p) :=
  isCompletelyMonotoneOnIoi_laplaceMoment extendedPolygamma_kernel_meas
    (fun t ht ↦ (extendedPolygamma_kernel_pos t ht).le)
    fun _ hx ↦ integrableOn_rpow_div_one_sub_exp_mul_exp hp hx

private lemma tendsto_prod_extendedPolygamma_div_of_mul_rpow {n : ℕ} {p q : Fin n → ℝ}
    (s t gp gq : Fin n → ℝ) (hgq_pos : ∀ j, 0 < gq j)
    {L : Filter ℝ} (hL : ∀ᶠ x in L, 0 < x) (hsum : ∑ j, s j = ∑ j, t j)
    (hp_lim : ∀ j,
      Filter.Tendsto (fun x : ℝ ↦ x ^ s j * extendedPolygamma (p j) x) L (nhds (gp j)))
    (hq_lim : ∀ j,
      Filter.Tendsto (fun x : ℝ ↦ x ^ t j * extendedPolygamma (q j) x) L (nhds (gq j))) :
    Filter.Tendsto
      (fun x ↦ (∏ j, extendedPolygamma (p j) x) / (∏ j, extendedPolygamma (q j) x))
      L (nhds (∏ j, gp j / gq j)) := by
  have hnum := tendsto_finsetProd Finset.univ fun j _ ↦ hp_lim j
  have hden := tendsto_finsetProd Finset.univ fun j _ ↦ hq_lim j
  have hden_ne : (∏ j, gq j) ≠ 0 := (Finset.prod_pos fun j _ ↦ hgq_pos j).ne'
  have hdiv := hnum.div hden hden_ne
  rw [← Finset.prod_div_distrib] at hdiv
  refine hdiv.congr' (hL.mono fun x hx ↦ ?_)
  dsimp only [Pi.div_apply]
  simp only [Finset.prod_mul_distrib]
  have hpow : (∏ j, x ^ s j) = ∏ j, x ^ t j := by
    rw [← Real.rpow_sum_of_pos hx, ← Real.rpow_sum_of_pos hx, hsum]
  have hpow_pos : 0 < ∏ j, x ^ t j := Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos hx (t j)
  rw [hpow, mul_div_mul_left _ _ hpow_pos.ne']

private lemma tendsto_prod_extendedPolygamma_div_atTop_aux {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hsum : ∑ j, p j = ∑ j, q j) :
    Filter.Tendsto
      (fun x ↦ (∏ j, extendedPolygamma (p j) x) / (∏ j, extendedPolygamma (q j) x))
      Filter.atTop (nhds (∏ j, Real.Gamma (p j) / Real.Gamma (q j))) := by
  have hterm : ∀ r : ℝ, 0 < r →
      Filter.Tendsto (fun x : ℝ ↦ x ^ r * extendedPolygamma r x) Filter.atTop
        (nhds (Real.Gamma r)) := fun r hr ↦ by
    have hlim := (tendsto_rpow_sub_one_mul_hurwitzZeta_atTop (by linarith : 1 < r + 1)).const_mul
      (Real.Gamma (r + 1))
    rw [add_sub_cancel_right] at hlim
    have hval : Real.Gamma (r + 1) * (1 / r) = Real.Gamma r := by
      rw [Real.Gamma_add_one hr.ne']
      field_simp [hr.ne']
    rw [hval] at hlim
    refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ ?_)
    dsimp only
    rw [extendedPolygamma_eq_gamma_mul_hurwitzZeta hr hx]
    ring
  exact tendsto_prod_extendedPolygamma_div_of_mul_rpow p q (fun j ↦ Real.Gamma (p j))
    (fun j ↦ Real.Gamma (q j)) (fun j ↦ Real.Gamma_pos_of_pos (hq j))
    (eventually_gt_atTop 0) hsum (fun j ↦ hterm (p j) (hp j)) (fun j ↦ hterm (q j) (hq j))

private lemma tendsto_prod_extendedPolygamma_div_nhdsGT_zero_aux {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hsum : ∑ j, p j = ∑ j, q j) :
    Filter.Tendsto
      (fun x ↦ (∏ j, extendedPolygamma (p j) x) / (∏ j, extendedPolygamma (q j) x))
      (𝓝[>] 0) (nhds (∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1))) := by
  have hterm : ∀ r : ℝ, 0 < r →
      Filter.Tendsto (fun x : ℝ ↦ x ^ (r + 1) * extendedPolygamma r x) (𝓝[>] 0)
        (nhds (Real.Gamma (r + 1))) := fun r hr ↦ by
    have hlim := (tendsto_rpow_mul_hurwitzZeta_nhdsGT_zero (by linarith : 1 < r + 1)).const_mul
      (Real.Gamma (r + 1))
    rw [mul_one] at hlim
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
    dsimp only
    rw [extendedPolygamma_eq_gamma_mul_hurwitzZeta hr hx]
    ring
  exact tendsto_prod_extendedPolygamma_div_of_mul_rpow (fun j ↦ p j + 1) (fun j ↦ q j + 1)
    (fun j ↦ Real.Gamma (p j + 1)) (fun j ↦ Real.Gamma (q j + 1))
    (fun j ↦ Real.Gamma_pos_of_pos (by linarith [hq j]))
    eventually_mem_nhdsWithin (by simp only [Finset.sum_add_distrib, hsum])
    (fun j ↦ hterm (p j) (hp j)) (fun j ↦ hterm (q j) (hq j))

/-- Lower complete monotonicity characterization for extended polygamma:
`x ↦ ∏ j, ψ_{p j}(x) - lam * ∏ j, ψ_{q j}(x)` is completely monotone on `(0, ∞)` iff
`lam ≤ lambdaTheta p q 1`. -/
theorem prop_extendedPolygamma_cm_lower {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hpq : StrictAntitoneMajorized p q) (lam : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ (∏ j, extendedPolygamma (p j) x) - lam * ∏ j, extendedPolygamma (q j) x) ↔
      lam ≤ lambdaTheta p q 1 := by
  have hmin : (1 : ℝ) < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) :=
    lt_add_of_pos_right 1 (lt_min (hp _) (hq _))
  have hcm1 := (theorem1_strictLogConcave_pos extendedPolygamma_kernel_pos (convex_Ioi 0)
    (fun _ hr _ hx ↦ integrableOn_rpow_div_one_sub_exp_mul_exp hr hx)
    hn hp hq hpq hmin (strictLogConcaveOnIoi_one_div_one_sub_exp_mul_rpow le_rfl)).1
  constructor
  · intro hcm
    have hle : ∀ x > 0,
        (∏ j, extendedPolygamma (p j) x) / (∏ j, extendedPolygamma (q j) x) ≥ lam := fun x hx ↦ by
      have hn0 := hcm.nonneg hx
      rw [ge_iff_le, le_div_iff₀ (Finset.prod_pos fun j _ ↦ extendedPolygamma_pos (hq j) hx)]
      linarith
    have hlim := tendsto_prod_extendedPolygamma_div_atTop_aux hp hq hpq.1.2.2.2
    have hlam_eq : lambdaTheta p q 1 = ∏ j, Real.Gamma (p j) / Real.Gamma (q j) := by
      rw [lambdaTheta_def]
      exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
    rw [hlam_eq]
    exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun x hx ↦ hle x (by linarith)⟩)
  · intro hlam
    have hq_cm : TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ ∏ j, extendedPolygamma (q j) x) :=
      TauCeti.IsCompletelyMonotoneOnIoi.prod fun j _ ↦ extendedPolygamma_cm_Ioi (hq j)
    have heq : (fun x ↦ (∏ j, extendedPolygamma (p j) x) - lam * ∏ j, extendedPolygamma (q j) x) =
        mathcalD (fun t ↦ 1 / (1 - Real.exp (-t))) p q (lambdaTheta p q 1) +
        (lambdaTheta p q 1 - lam) • (fun x ↦ ∏ j, extendedPolygamma (q j) x) := by
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mathcalD_def, extendedPolygamma_def]
      ring
    rw [heq]
    exact hcm1.add (hq_cm.smul (sub_nonneg.mpr hlam))

/-- Upper complete monotonicity characterization for extended polygamma:
`x ↦ -(∏ j, ψ_{p j}(x) - lam * ∏ j, ψ_{q j}(x))` is completely monotone on `(0, ∞)` iff
`lam ≥ lambdaTheta p q 0`. -/
theorem prop_extendedPolygamma_cm_upper {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hpq : StrictAntitoneMajorized p q) (lam : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ -((∏ j, extendedPolygamma (p j) x) - lam * ∏ j, extendedPolygamma (q j) x)) ↔
      lam ≥ lambdaTheta p q 0 := by
  have hmin : (0 : ℝ) < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) :=
    add_pos zero_lt_one (lt_min (hp _) (hq _))
  have hcm0 := (theorem1_strictLogConvex_neg extendedPolygamma_kernel_pos (convex_Ioi 0)
    (fun _ hr _ hx ↦ integrableOn_rpow_div_one_sub_exp_mul_exp hr hx)
    hn hp hq hpq hmin (strictLogConvexOnIoi_one_div_one_sub_exp_mul_rpow le_rfl)).1
  constructor
  · intro hcm
    have hle : ∀ x > 0,
        (∏ j, extendedPolygamma (p j) x) / (∏ j, extendedPolygamma (q j) x) ≤ lam := fun x hx ↦ by
      have hn0 := hcm.nonneg hx
      rw [div_le_iff₀ (Finset.prod_pos fun j _ ↦ extendedPolygamma_pos (hq j) hx)]
      linarith
    have hlim := tendsto_prod_extendedPolygamma_div_nhdsGT_zero_aux hp hq hpq.1.2.2.2
    have hlam_eq : lambdaTheta p q 0 = ∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1) := by
      rw [lambdaTheta_def]
      exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
    rw [ge_iff_le, hlam_eq]
    exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun x hx ↦ hle x hx)
  · intro hlam
    have hq_cm : TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ ∏ j, extendedPolygamma (q j) x) :=
      TauCeti.IsCompletelyMonotoneOnIoi.prod fun j _ ↦ extendedPolygamma_cm_Ioi (hq j)
    have heq :
        (fun x ↦ -((∏ j, extendedPolygamma (p j) x) - lam * ∏ j, extendedPolygamma (q j) x)) =
        (fun x ↦ -mathcalD (fun t ↦ 1 / (1 - Real.exp (-t))) p q (lambdaTheta p q 0) x) +
        (lam - lambdaTheta p q 0) • (fun x ↦ ∏ j, extendedPolygamma (q j) x) := by
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mathcalD_def, extendedPolygamma_def]
      ring
    rw [heq]
    exact hcm0.add (hq_cm.smul (sub_nonneg.mpr hlam))

/-- Sharp double inequality and asymptotic limits for extended polygamma ratios. -/
theorem prop_extendedPolygamma_ratio_bounds {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hpq : StrictAntitoneMajorized p q) :
    (∀ x > 0,
      (∏ j, Real.Gamma (p j) / Real.Gamma (q j)) <
        (∏ j, extendedPolygamma (p j) x) / (∏ j, extendedPolygamma (q j) x) ∧
      (∏ j, extendedPolygamma (p j) x) / (∏ j, extendedPolygamma (q j) x) <
        ∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1)) ∧
    Filter.Tendsto
      (fun x ↦ (∏ j, extendedPolygamma (p j) x) / (∏ j, extendedPolygamma (q j) x))
      Filter.atTop (nhds (∏ j, Real.Gamma (p j) / Real.Gamma (q j))) ∧
    Filter.Tendsto
      (fun x ↦ (∏ j, extendedPolygamma (p j) x) / (∏ j, extendedPolygamma (q j) x))
      (𝓝[>] 0) (nhds (∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1))) := by
  have hmin1 : (1 : ℝ) < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) :=
    lt_add_of_pos_right 1 (lt_min (hp _) (hq _))
  have hmin0 : (0 : ℝ) < 1 + min (p ⟨n - 1, by omega⟩) (q ⟨n - 1, by omega⟩) :=
    add_pos zero_lt_one (lt_min (hp _) (hq _))
  have hst1 := (theorem1_strictLogConcave_pos extendedPolygamma_kernel_pos (convex_Ioi 0)
    (fun _ hr _ hx ↦ integrableOn_rpow_div_one_sub_exp_mul_exp hr hx)
    hn hp hq hpq hmin1 (strictLogConcaveOnIoi_one_div_one_sub_exp_mul_rpow le_rfl)).2
  have hst0 := (theorem1_strictLogConvex_neg extendedPolygamma_kernel_pos (convex_Ioi 0)
    (fun _ hr _ hx ↦ integrableOn_rpow_div_one_sub_exp_mul_exp hr hx)
    hn hp hq hpq hmin0 (strictLogConvexOnIoi_one_div_one_sub_exp_mul_rpow le_rfl)).2
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, tendsto_prod_extendedPolygamma_div_atTop_aux hp hq hpq.1.2.2.2,
    tendsto_prod_extendedPolygamma_div_nhdsGT_zero_aux hp hq hpq.1.2.2.2⟩
  · have hpos := hst1 x hx
    rw [mathcalD_def] at hpos
    simp only [← extendedPolygamma_def] at hpos
    have hlam_eq : lambdaTheta p q 1 = ∏ j, Real.Gamma (p j) / Real.Gamma (q j) := by
      rw [lambdaTheta_def]
      exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
    rw [← hlam_eq, lt_div_iff₀ (Finset.prod_pos fun j _ ↦ extendedPolygamma_pos (hq j) hx)]
    linarith
  · have hneg := hst0 x hx
    rw [mathcalD_def] at hneg
    simp only [← extendedPolygamma_def] at hneg
    have hlam_eq : lambdaTheta p q 0 = ∏ j, Real.Gamma (p j + 1) / Real.Gamma (q j + 1) := by
      rw [lambdaTheta_def]
      exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
    rw [← hlam_eq, div_lt_iff₀ (Finset.prod_pos fun j _ ↦ extendedPolygamma_pos (hq j) hx)]
    linarith

end ExtendedPolygammaProp

/-! ### 5. Complete Monotonicity and Ratio Bounds for Hurwitz Zeta -/

section HurwitzZetaProp

private lemma strictAntitoneMajorized_sub_one {n : ℕ} {p q : Fin n → ℝ}
    (hpq : StrictAntitoneMajorized p q) :
    StrictAntitoneMajorized (fun j ↦ p j - 1) (fun j ↦ q j - 1) := by
  refine ⟨⟨fun i j hij ↦ sub_le_sub_right (hpq.1.1 hij) 1,
    fun i j hij ↦ sub_le_sub_right (hpq.1.2.1 hij) 1, fun k ↦ ?_, ?_⟩, fun h ↦ hpq.2 ?_⟩
  · simp only [Finset.sum_sub_distrib]
    exact sub_le_sub_right (hpq.1.2.2.1 k) _
  · simp only [Finset.sum_sub_distrib, hpq.1.2.2.2]
  · ext j
    linarith [congr_fun h j]

private lemma prod_extendedPolygamma_sub_one {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 1 < p j)
    {x : ℝ} (hx : 0 < x) :
    (∏ j, extendedPolygamma (p j - 1) x) =
      (∏ j, Real.Gamma (p j)) * ∏ j, hurwitzZeta (p j) x := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ extendedPolygamma_sub_one_eq_gamma_mul_hurwitzZeta (hp j) hx

private lemma lambdaTheta_sub_one_one {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ j, 1 < p j) (hq : ∀ j, 1 < q j) :
    lambdaTheta (fun j ↦ p j - 1) (fun j ↦ q j - 1) 1 =
      ((∏ j, Real.Gamma (p j)) / (∏ j, Real.Gamma (q j))) * ∏ j, (q j - 1) / (p j - 1) := by
  rw [lambdaTheta_def, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hp1 : 0 < p j - 1 := sub_pos.mpr (hp j)
  have hq1 : 0 < q j - 1 := sub_pos.mpr (hq j)
  have hGp : Real.Gamma (p j) = (p j - 1) * Real.Gamma (p j - 1) := by
    have h := Real.Gamma_add_one hp1.ne'; rwa [sub_add_cancel] at h
  have hGq : Real.Gamma (q j) = (q j - 1) * Real.Gamma (q j - 1) := by
    have h := Real.Gamma_add_one hq1.ne'; rwa [sub_add_cancel] at h
  rw [show p j - 1 - 1 + 1 = p j - 1 by ring, show q j - 1 - 1 + 1 = q j - 1 by ring, hGp, hGq]
  have hΓp : Real.Gamma (p j - 1) ≠ 0 := (Real.Gamma_pos_of_pos hp1).ne'
  have hΓq : Real.Gamma (q j - 1) ≠ 0 := (Real.Gamma_pos_of_pos hq1).ne'
  field_simp [hp1.ne', hq1.ne', hΓp, hΓq]

private lemma lambdaTheta_sub_one_zero {n : ℕ} (p q : Fin n → ℝ) :
    lambdaTheta (fun j ↦ p j - 1) (fun j ↦ q j - 1) 0 =
      (∏ j, Real.Gamma (p j)) / (∏ j, Real.Gamma (q j)) := by
  rw [lambdaTheta_def, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by ring_nf

private lemma cm_Ioi_scale_congr (f g : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (heq : Set.EqOn f (fun x ↦ c * g x) (Set.Ioi 0)) :
    TauCeti.IsCompletelyMonotoneOnIoi g ↔ TauCeti.IsCompletelyMonotoneOnIoi f := by
  constructor
  · intro hg; exact (hg.smul hc.le).congr heq
  · intro hf
    refine (hf.smul (inv_pos.mpr hc).le).congr fun x (hx : 0 < x) ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, heq hx, inv_mul_cancel_left₀ hc.ne']

/-- Lower complete monotonicity characterization for Hurwitz zeta:
`x ↦ ∏ j, ζ(p j, x) - lam * ∏ j, ζ(q j, x)` is completely monotone on `(0, ∞)` iff
`lam ≤ ∏ j, (q j - 1) / (p j - 1)`. -/
theorem prop_hurwitzZeta_cm_lower {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, 1 < p j) (hq : ∀ j, 1 < q j) (hpq : StrictAntitoneMajorized p q) (lam : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ (∏ j, hurwitzZeta (p j) x) - lam * ∏ j, hurwitzZeta (q j) x) ↔
      lam ≤ ∏ j, (q j - 1) / (p j - 1) := by
  set Gp : ℝ := ∏ j, Real.Gamma (p j)
  set Gq : ℝ := ∏ j, Real.Gamma (q j)
  have hGp : 0 < Gp := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hp j])
  have hGq : 0 < Gq := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hq j])
  have hcm_iff := cm_Ioi_scale_congr
    (fun x ↦ (∏ j, extendedPolygamma (p j - 1) x) -
      (lam * (Gp / Gq)) * ∏ j, extendedPolygamma (q j - 1) x)
    (fun x ↦ (∏ j, hurwitzZeta (p j) x) - lam * ∏ j, hurwitzZeta (q j) x)
    hGp (fun x (hx : 0 < x) ↦ by
      dsimp only
      rw [prod_extendedPolygamma_sub_one hp hx, prod_extendedPolygamma_sub_one hq hx]
      field_simp [hGq.ne']
      ring)
  rw [hcm_iff, prop_extendedPolygamma_cm_lower hn (fun j ↦ sub_pos.mpr (hp j))
    (fun j ↦ sub_pos.mpr (hq j)) (strictAntitoneMajorized_sub_one hpq) (lam * (Gp / Gq)),
    lambdaTheta_sub_one_one hp hq]
  change lam * (Gp / Gq) ≤ (Gp / Gq) * ∏ j, (q j - 1) / (p j - 1) ↔ _
  rw [mul_comm (Gp / Gq)]
  exact mul_le_mul_iff_left₀ (div_pos hGp hGq)

/-- Upper complete monotonicity characterization for Hurwitz zeta:
`x ↦ -(∏ j, ζ(p j, x) - lam * ∏ j, ζ(q j, x))` is completely monotone on `(0, ∞)` iff
`lam ≥ 1`. -/
theorem prop_hurwitzZeta_cm_upper {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, 1 < p j) (hq : ∀ j, 1 < q j) (hpq : StrictAntitoneMajorized p q) (lam : ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi
        (fun x ↦ -((∏ j, hurwitzZeta (p j) x) - lam * ∏ j, hurwitzZeta (q j) x)) ↔
      lam ≥ 1 := by
  set Gp : ℝ := ∏ j, Real.Gamma (p j)
  set Gq : ℝ := ∏ j, Real.Gamma (q j)
  have hGp : 0 < Gp := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hp j])
  have hGq : 0 < Gq := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hq j])
  have hGq_pos : 0 < Gp / Gq := div_pos hGp hGq
  have hcm_iff := cm_Ioi_scale_congr
    (fun x ↦ -((∏ j, extendedPolygamma (p j - 1) x) -
      (lam * (Gp / Gq)) * ∏ j, extendedPolygamma (q j - 1) x))
    (fun x ↦ -((∏ j, hurwitzZeta (p j) x) - lam * ∏ j, hurwitzZeta (q j) x))
    hGp (fun x (hx : 0 < x) ↦ by
      dsimp only
      rw [prod_extendedPolygamma_sub_one hp hx, prod_extendedPolygamma_sub_one hq hx]
      field_simp [hGq.ne']
      ring)
  rw [hcm_iff, prop_extendedPolygamma_cm_upper hn (fun j ↦ sub_pos.mpr (hp j))
    (fun j ↦ sub_pos.mpr (hq j)) (strictAntitoneMajorized_sub_one hpq) (lam * (Gp / Gq)),
    lambdaTheta_sub_one_zero p q]
  simp only [ge_iff_le]
  calc Gp / Gq ≤ lam * (Gp / Gq)
      ↔ 1 * (Gp / Gq) ≤ lam * (Gp / Gq) := by rw [one_mul]
    _ ↔ 1 ≤ lam := mul_le_mul_iff_left₀ hGq_pos

/-- Sharp double inequality and asymptotic limits for Hurwitz zeta ratios. -/
theorem prop_hurwitzZeta_ratio_bounds {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hp : ∀ j, 1 < p j) (hq : ∀ j, 1 < q j) (hpq : StrictAntitoneMajorized p q) :
    (∀ x > 0,
      (∏ j, (q j - 1) / (p j - 1)) <
        (∏ j, hurwitzZeta (p j) x) / (∏ j, hurwitzZeta (q j) x) ∧
      (∏ j, hurwitzZeta (p j) x) / (∏ j, hurwitzZeta (q j) x) < 1) ∧
    Filter.Tendsto
      (fun x ↦ (∏ j, hurwitzZeta (p j) x) / (∏ j, hurwitzZeta (q j) x))
      Filter.atTop (nhds (∏ j, (q j - 1) / (p j - 1))) ∧
    Filter.Tendsto
      (fun x ↦ (∏ j, hurwitzZeta (p j) x) / (∏ j, hurwitzZeta (q j) x))
      (𝓝[>] 0) (nhds 1) := by
  let p' : Fin n → ℝ := fun j ↦ p j - 1
  let q' : Fin n → ℝ := fun j ↦ q j - 1
  obtain ⟨hbounds, htop, hzero⟩ := prop_extendedPolygamma_ratio_bounds (p := p') (q := q') hn
    (fun j ↦ sub_pos.mpr (hp j)) (fun j ↦ sub_pos.mpr (hq j))
    (strictAntitoneMajorized_sub_one hpq)
  set Gp : ℝ := ∏ j, Real.Gamma (p j)
  set Gq : ℝ := ∏ j, Real.Gamma (q j)
  have hGp : 0 < Gp := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hp j])
  have hGq : 0 < Gq := Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (by linarith [hq j])
  have hGq_pos : 0 < Gp / Gq := div_pos hGp hGq
  have hratio_eq : ∀ x > 0,
      (∏ j, extendedPolygamma (p' j) x) / (∏ j, extendedPolygamma (q' j) x) =
        (Gp / Gq) * ((∏ j, hurwitzZeta (p j) x) / (∏ j, hurwitzZeta (q j) x)) := fun x hx ↦ by
    dsimp only [p', q']
    rw [prod_extendedPolygamma_sub_one hp hx, prod_extendedPolygamma_sub_one hq hx]
    ring
  have hlow_eq : (∏ j, Real.Gamma (p' j) / Real.Gamma (q' j)) =
      (Gp / Gq) * ∏ j, (q j - 1) / (p j - 1) := by
    have h1 : (∏ j, Real.Gamma (p' j) / Real.Gamma (q' j)) = lambdaTheta p' q' 1 := by
      rw [lambdaTheta_def]
      exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
    rw [h1, lambdaTheta_sub_one_one hp hq]
  have hup_eq : (∏ j, Real.Gamma (p' j + 1) / Real.Gamma (q' j + 1)) = Gp / Gq := by
    have h1 : (∏ j, Real.Gamma (p' j + 1) / Real.Gamma (q' j + 1)) = lambdaTheta p' q' 0 := by
      rw [lambdaTheta_def]
      exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
    rw [h1, lambdaTheta_sub_one_zero p q]
  refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hbounds x hx
    rw [hratio_eq x hx, hlow_eq] at h1
    rw [hratio_eq x hx, hup_eq] at h2
    refine ⟨(mul_lt_mul_iff_right₀ hGq_pos).mp h1, ?_⟩
    calc (∏ j, hurwitzZeta (p j) x) / (∏ j, hurwitzZeta (q j) x)
        = (Gp / Gq)⁻¹ * ((Gp / Gq) * ((∏ j, hurwitzZeta (p j) x) / (∏ j, hurwitzZeta (q j) x))) :=
          (inv_mul_cancel_left₀ hGq_pos.ne' _).symm
      _ < (Gp / Gq)⁻¹ * (Gp / Gq) := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hGq_pos)
      _ = 1 := inv_mul_cancel₀ hGq_pos.ne'
  · have htop' := htop.const_mul (Gp / Gq)⁻¹
    rw [hlow_eq, inv_mul_cancel_left₀ hGq_pos.ne'] at htop'
    exact htop'.congr' (eventually_gt_atTop 0 |>.mono fun x hx ↦ by
      dsimp only
      rw [hratio_eq x hx, inv_mul_cancel_left₀ hGq_pos.ne'])
  · have hzero' := hzero.const_mul (Gp / Gq)⁻¹
    rw [hup_eq, inv_mul_cancel₀ hGq_pos.ne'] at hzero'
    exact hzero'.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ by
      dsimp only
      rw [hratio_eq x hx, inv_mul_cancel_left₀ hGq_pos.ne'])

end HurwitzZetaProp

/-! ### 6. Turán-Type Inequality and Parameter Log-Convexity/Concavity -/

section TuranAndParameterLogConvexity

private lemma hurwitzZeta_turan_bounds_of_lt {x p q : ℝ} (hx : 0 < x) (hp : 1 < p)
    (hq : 1 < q) (hqp : q < p) :
    ((p - 1) * (q - 1)) / ((p + q) / 2 - 1) ^ 2 <
      hurwitzZeta ((p + q) / 2) x ^ 2 / (hurwitzZeta p x * hurwitzZeta q x) ∧
    hurwitzZeta ((p + q) / 2) x ^ 2 / (hurwitzZeta p x * hurwitzZeta q x) < 1 := by
  let u : Fin 2 → ℝ := ![(p + q) / 2, (p + q) / 2]
  let v : Fin 2 → ℝ := ![p, q]
  have hu_gt : ∀ j : Fin 2, 1 < u j := fun j ↦ by fin_cases j <;> simp [u] <;> linarith
  have hv_gt : ∀ j : Fin 2, 1 < v j := fun j ↦ by fin_cases j <;> simp [v, hp, hq]
  have huv_maj : AntitoneMajorized u v := antitoneMajorized_fin2_iff.mpr (by
    simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, le_rfl, by linarith, by ring⟩)
  have huv_ne : u ≠ v := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [u, v, Matrix.cons_val_zero] at h0
    linarith
  obtain ⟨h1, h2⟩ := (prop_hurwitzZeta_ratio_bounds le_rfl hu_gt hv_gt ⟨huv_maj, huv_ne⟩).1 x hx
  simp only [u, v, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  have hmid_ne : (p + q) / 2 - 1 ≠ 0 := by linarith
  have hprod_eq :
      ((p - 1) / ((p + q) / 2 - 1)) * ((q - 1) / ((p + q) / 2 - 1)) =
        ((p - 1) * (q - 1)) / ((p + q) / 2 - 1) ^ 2 := by
    field_simp [hmid_ne]
  have hzeta_eq :
      (hurwitzZeta ((p + q) / 2) x * hurwitzZeta ((p + q) / 2) x) /
        (hurwitzZeta p x * hurwitzZeta q x) =
        hurwitzZeta ((p + q) / 2) x ^ 2 / (hurwitzZeta p x * hurwitzZeta q x) := by ring
  rw [hprod_eq, hzeta_eq] at h1
  rw [hzeta_eq] at h2
  exact ⟨h1, h2⟩

/-- Turán-type double inequality for `hurwitzZeta`: for `x > 0` and `p, q > 1` with `p ≠ q`,
`((p - 1) * (q - 1)) / ((p + q) / 2 - 1) ^ 2 < ζ((p + q) / 2, x) ^ 2 / (ζ(p, x) * ζ(q, x)) < 1`.
-/
theorem hurwitzZeta_turan_bounds {x p q : ℝ} (hx : 0 < x) (hp : 1 < p) (hq : 1 < q)
    (hpq : p ≠ q) :
    ((p - 1) * (q - 1)) / ((p + q) / 2 - 1) ^ 2 <
      hurwitzZeta ((p + q) / 2) x ^ 2 / (hurwitzZeta p x * hurwitzZeta q x) ∧
    hurwitzZeta ((p + q) / 2) x ^ 2 / (hurwitzZeta p x * hurwitzZeta q x) < 1 := by
  rcases lt_or_gt_of_ne hpq with hpq_lt | hqp_lt
  · obtain ⟨h1, h2⟩ := hurwitzZeta_turan_bounds_of_lt hx hq hp hpq_lt
    have heq1 : ((q - 1) * (p - 1)) / ((q + p) / 2 - 1) ^ 2 =
        ((p - 1) * (q - 1)) / ((p + q) / 2 - 1) ^ 2 := by ring
    have heq2 : hurwitzZeta ((q + p) / 2) x ^ 2 / (hurwitzZeta q x * hurwitzZeta p x) =
        hurwitzZeta ((p + q) / 2) x ^ 2 / (hurwitzZeta p x * hurwitzZeta q x) := by
      rw [add_comm q p, mul_comm (hurwitzZeta q x) (hurwitzZeta p x)]
    rw [heq1, heq2] at h1
    rw [heq2] at h2
    exact ⟨h1, h2⟩
  · exact hurwitzZeta_turan_bounds_of_lt hx hp hq hqp_lt

private lemma continuousOn_hurwitzZeta_Ioi {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun p : ℝ ↦ hurwitzZeta p x) (Set.Ioi 1) := by
  intro p₀ (hp₀ : 1 < p₀)
  let a : ℝ := (p₀ + 1) / 2
  have ha1 : 1 < a := by dsimp [a]; linarith
  have hap : a < p₀ := by dsimp [a]; linarith
  let f : ℕ → ℝ → ℝ := fun k p ↦ ((k + 1 : ℝ) + x) ^ (-p)
  have hf_cont : ∀ k : ℕ, ContinuousOn (f k) (Set.Ici a) := fun k ↦
    (Continuous.rpow continuous_const continuous_neg fun _ ↦
      Or.inl (by positivity : (0 : ℝ) < (k + 1 : ℝ) + x).ne').continuousOn
  have hk_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-a)) :=
    (Real.summable_one_div_nat_rpow.mpr ha1).congr fun k ↦ by
      rw [one_div, Real.rpow_neg (Nat.cast_nonneg k)]
  have hu_sum : Summable (fun k : ℕ ↦ (k + 1 : ℝ) ^ (-a)) :=
    ((summable_nat_add_iff 1).mpr hk_sum).congr fun k ↦ by push_cast; rfl
  have hf_bound : ∀ k : ℕ, ∀ p ∈ Set.Ici a, ‖f k p‖ ≤ (k + 1 : ℝ) ^ (-a) := fun k p hp ↦ by
    have hkx1 : (1 : ℝ) ≤ (k + 1 : ℝ) + x := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only [f]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ) + x) _)]
    calc ((k + 1 : ℝ) + x) ^ (-p)
        ≤ ((k + 1 : ℝ) + x) ^ (-a) := Real.rpow_le_rpow_of_exponent_le hkx1 (neg_le_neg hp)
      _ ≤ (k + 1 : ℝ) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hcont_Ici : ContinuousOn (fun p : ℝ ↦ hurwitzZeta p x) (Set.Ici a) :=
    ((Continuous.rpow continuous_const continuous_neg fun _ ↦ Or.inl hx.ne').continuousOn.add
      (continuousOn_tsum hf_cont hu_sum hf_bound)).congr fun p hp ↦ by
        rw [hurwitzZeta_def, (summable_hurwitzZeta (lt_of_lt_of_le ha1 hp) hx).tsum_eq_zero_add,
          Nat.cast_zero, zero_add]
        congr 1
        exact tsum_congr fun k ↦ by dsimp only [f]; push_cast; ring_nf
  exact (hcont_Ici.continuousAt (Ici_mem_nhds hap)).continuousWithinAt

/-- Strict log-convexity of `p ↦ ζ(p, x)` on `(1, ∞)` for fixed `x > 0`. -/
theorem strictLogConvexOnSet_hurwitzZeta {x : ℝ} (hx : 0 < x) :
    StrictLogConvexOnSet (Set.Ioi 1) (fun p ↦ hurwitzZeta p x) := by
  refine strictLogConvexOnSet_of_midpoint (convex_Ioi 1)
    (fun p (hp : 1 < p) ↦ hurwitzZeta_pos hp hx) (continuousOn_hurwitzZeta_Ioi hx)
    fun p hp q hq hpq ↦ ?_
  have h2 := (hurwitzZeta_turan_bounds hx hp hq hpq).2
  rwa [div_lt_one (mul_pos (hurwitzZeta_pos hp hx) (hurwitzZeta_pos hq hx))] at h2

/-- Strict log-concavity of `p ↦ (p - 1) * ζ(p, x)` on `(1, ∞)` for fixed `x > 0`. -/
theorem strictLogConcaveOnSet_sub_one_mul_hurwitzZeta {x : ℝ} (hx : 0 < x) :
    StrictLogConcaveOnSet (Set.Ioi 1) (fun p ↦ (p - 1) * hurwitzZeta p x) := by
  refine strictLogConcaveOnSet_of_midpoint (convex_Ioi 1)
    (fun p (hp : 1 < p) ↦ mul_pos (sub_pos.mpr hp) (hurwitzZeta_pos hp hx))
    ((continuousOn_id.sub continuousOn_const).mul (continuousOn_hurwitzZeta_Ioi hx))
    fun p (hp : 1 < p) q (hq : 1 < q) hpq ↦ ?_
  have h1 := (hurwitzZeta_turan_bounds hx hp hq hpq).1
  rw [div_lt_div_iff₀ (sq_pos_of_pos (by linarith : 0 < (p + q) / 2 - 1))
    (mul_pos (hurwitzZeta_pos hp hx) (hurwitzZeta_pos hq hx))] at h1
  calc ((p - 1) * hurwitzZeta p x) * ((q - 1) * hurwitzZeta q x)
      = (p - 1) * (q - 1) * (hurwitzZeta p x * hurwitzZeta q x) := by ring
    _ < hurwitzZeta ((p + q) / 2) x ^ 2 * ((p + q) / 2 - 1) ^ 2 := h1
    _ = (((p + q) / 2 - 1) * hurwitzZeta ((p + q) / 2) x) ^ 2 := by ring

/-- Strict log-convexity of `p ↦ x ^ (a * p + b) * ζ(p, x)` on `(1, ∞)` for `x > 0` and any
`a, b : ℝ`. -/
theorem strictLogConvexOnSet_rpow_mul_hurwitzZeta {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    StrictLogConvexOnSet (Set.Ioi 1) (fun p ↦ x ^ (a * p + b) * hurwitzZeta p x) :=
  (strictLogConvexOnSet_hurwitzZeta hx).rpow_mul hx a b

/-- Strict log-concavity of `p ↦ (p - 1) * x ^ (a * p + b) * ζ(p, x)` on `(1, ∞)` for `x > 0`
and any `a, b : ℝ`. -/
theorem strictLogConcaveOnSet_sub_one_mul_rpow_mul_hurwitzZeta {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    StrictLogConcaveOnSet (Set.Ioi 1) (fun p ↦ (p - 1) * x ^ (a * p + b) * hurwitzZeta p x) := by
  have h := (strictLogConcaveOnSet_sub_one_mul_hurwitzZeta hx).rpow_mul hx a b
  have heq : (fun p : ℝ ↦ x ^ (a * p + b) * ((p - 1) * hurwitzZeta p x)) =
      fun p ↦ (p - 1) * x ^ (a * p + b) * hurwitzZeta p x := by ext p; ring
  rwa [heq] at h

end TuranAndParameterLogConvexity

end Papers.arxiv_2507_10954
