module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, Anastassia
   Baxevani, Giorgio Kaniadakis, "Stochastic Processes with Modified Lognormal Distribution
   Featuring Flexible Upper Tail", arXiv:2505.14713 (v1), https://arxiv.org/abs/2505.14713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14713.MarginalFunctions
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# PDF Factorization, Boundary Limits, and Mode-Interval Localization

This module formalizes the analytical setup for Theorem 1 and
Appendix A of `arXiv:2505.14713v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. Factorization `f_X = c * f_1 * f_2`, inflection point `x_+`, derivatives of `f_1`, `f_2`,
   and `f_X` (Eqs. 61–63).
2. Monotonicity of `f_2` (`lemma:f2-kp-leq-1`, `lemma:f2-kp-gt-1`), repaired sign criteria at
   `μ_{0.5}` and `x_+` (`lemma_signs-fder`), and explicit counterexample to the literal part (ii)
   omitting `c` and swapping `f'_1` with `f'_2`.
3. Boundary limits `f_X(x) → 0` as `x → 0⁺` and `x → +∞`, continuity on `[0, ∞)`, existence of a
   global maximum, the unique `κ = 0` lognormal mode `exp(μ - σ^2)`, mode localization in
   `(0, μ_{0.5})` for `0 < κ ≤ 1`, and exclusion intervals for `κ > 1`.

## Source correspondence

* `Main_and_Supplement_IEEE_arxiv.tex` (`arXiv:2505.14713v1`):
  Theorem 1 (`\label{theorem:peaks}`, L722–745) and Appendix A (`\label{app:modes}`, Eqs. 61–64,
  `lemma:f2-kp-leq-1`, `lemma:f2-kp-gt-1`, `lemma_signs-fder`, Table 1, L1796–1908).

## Formalization Notes

* In Lemma `\label{lemma_signs-fder}` (ii) (L1837), `f'_X(x_+) = f'_2(x_+) f_1(x_+)` omits `c`
  and prints `f'_2(x_+) f_1(x_+)` instead of `f'_1(x_+) f_2(x_+)`; repaired in
  `deriv_kappaLogNormalPDFReal_inflection` and refuted in `lemma_signs_fder_part2_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2505_14713

/-! ### 1. Factorization of the PDF and Inflection Point -/

private lemma median_pos (μ κ : ℝ) : 0 < kappaLogNormalMedian μ κ := by
  rw [kappaLogNormalMedian_def]; exact Real.kappaExp_pos κ μ

private lemma mul_neg_iff_pos_l {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg ha h⟩

/-- First positive factor `f_1(x) = exp(-(kappaLog κ x - μ)^2 / (2 * σ^2))` (Eq. 61). -/
def kappaLogNormalPDF_f1 (μ σ κ x : ℝ) : ℝ :=
  Real.exp (-((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2))

/-- Definitional unfolding of `kappaLogNormalPDF_f1`. -/
theorem kappaLogNormalPDF_f1_def (μ σ κ x : ℝ) : kappaLogNormalPDF_f1 μ σ κ x =
    Real.exp (-((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)) := by rfl

/-- `kappaLogNormalPDF_f1` is strictly positive everywhere. -/
theorem kappaLogNormalPDF_f1_pos (μ σ κ x : ℝ) : 0 < kappaLogNormalPDF_f1 μ σ κ x := by
  rw [kappaLogNormalPDF_f1_def]; exact Real.exp_pos _

/-- At the median `μ_{0.5} = kappaExp κ μ`, `f_1(μ_{0.5}) = 1`. -/
@[simp] theorem kappaLogNormalPDF_f1_median (μ σ κ : ℝ) :
    kappaLogNormalPDF_f1 μ σ κ (kappaLogNormalMedian μ κ) = 1 := by
  rw [kappaLogNormalPDF_f1_def, kappaLogNormalMedian_def, Real.kappaLog_kappaExp]; simp

/-- Second factor `f_2(x) = (x ^ (κ - 1) + x ^ (-κ - 1)) / 2` (Eq. 61). -/
def kappaLogNormalPDF_f2 (κ x : ℝ) : ℝ := (x ^ (κ - 1) + x ^ (-κ - 1)) / 2

/-- Definitional unfolding of `kappaLogNormalPDF_f2`. -/
theorem kappaLogNormalPDF_f2_def (κ x : ℝ) :
    kappaLogNormalPDF_f2 κ x = (x ^ (κ - 1) + x ^ (-κ - 1)) / 2 := by rfl

/-- `kappaLogNormalPDF_f2` is strictly positive on `(0, ∞)`. -/
theorem kappaLogNormalPDF_f2_pos (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < kappaLogNormalPDF_f2 κ x := by rw [kappaLogNormalPDF_f2_def]; positivity

/-- For `x > 0`, `f_2(x)` equals `deriv (Real.kappaLog κ) x`. -/
theorem kappaLogNormalPDF_f2_eq_deriv_kappaLog (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    kappaLogNormalPDF_f2 κ x = deriv (Real.kappaLog κ) x := by
  rw [kappaLogNormalPDF_f2_def, Real.deriv_kappaLog κ hx, Real.rpow_sub hx, Real.rpow_sub hx,
    Real.rpow_one]; ring

/-- Inflection point `x_+ = ((κ + 1) / (κ - 1)) ^ (1 / (2 * κ))` for `κ > 1` (Eq. 63). -/
def kappaLogNormalInflection (κ : ℝ) : ℝ := ((κ + 1) / (κ - 1)) ^ (1 / (2 * κ))

/-- Definitional unfolding of `kappaLogNormalInflection`. -/
theorem kappaLogNormalInflection_def (κ : ℝ) :
    kappaLogNormalInflection κ = ((κ + 1) / (κ - 1)) ^ (1 / (2 * κ)) := by rfl

/-- For `κ > 1`, `1 < kappaLogNormalInflection κ`. -/
theorem one_lt_kappaLogNormalInflection {κ : ℝ} (hκ : 1 < κ) :
    1 < kappaLogNormalInflection κ := by
  rw [kappaLogNormalInflection_def]
  exact Real.one_lt_rpow (by rw [one_lt_div (sub_pos.mpr hκ)]; linarith) (by positivity)

/-- For `κ > 1`, `0 < kappaLogNormalInflection κ`. -/
theorem kappaLogNormalInflection_pos {κ : ℝ} (hκ : 1 < κ) : 0 < kappaLogNormalInflection κ :=
  zero_lt_one.trans (one_lt_kappaLogNormalInflection hκ)

/-- Power relation `x_+ ^ (2 * κ) = (κ + 1) / (κ - 1)` for `κ > 1`. -/
theorem kappaLogNormalInflection_rpow_two_mul {κ : ℝ} (hκ : 1 < κ) :
    kappaLogNormalInflection κ ^ (2 * κ) = (κ + 1) / (κ - 1) := by
  rw [kappaLogNormalInflection_def,
    ← Real.rpow_mul (div_nonneg (by linarith) (sub_pos.mpr hκ).le),
    one_div_mul_cancel (by positivity), Real.rpow_one]

/-- Factorization `f_X(x) = (1 / (√(2π) * σ)) * f_1(x) * f_2(x)` for `x > 0` (Eq. 61). -/
theorem kappaLogNormalPDFReal_eq_mul (μ σ κ : ℝ) {x : ℝ} (hx : 0 < x) :
    kappaLogNormalPDFReal μ σ κ x =
      (1 / (√(2 * Real.pi) * σ)) * kappaLogNormalPDF_f1 μ σ κ x *
        kappaLogNormalPDF_f2 κ x := by
  rw [kappaLogNormalPDFReal_of_pos μ σ κ hx, kappaLogNormalPDF_f1_def, kappaLogNormalPDF_f2_def]
  ring

/-- Derivative of `f_1` at `x > 0`. -/
theorem hasDerivAt_kappaLogNormalPDF_f1 (μ σ κ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kappaLogNormalPDF_f1 μ σ κ) (-((Real.kappaLog κ x - μ) / σ ^ 2) *
      kappaLogNormalPDF_f1 μ σ κ x * kappaLogNormalPDF_f2 κ x) x := by
  have hk : HasDerivAt (Real.kappaLog κ) (kappaLogNormalPDF_f2 κ x) x :=
    (Real.hasDerivAt_kappaLog κ hx).congr_deriv
      (by rw [← Real.deriv_kappaLog κ hx, ← kappaLogNormalPDF_f2_eq_deriv_kappaLog κ hx])
  have harg : HasDerivAt (fun t ↦ -((Real.kappaLog κ t - μ) ^ 2) / (2 * σ ^ 2))
      (-((Real.kappaLog κ x - μ) / σ ^ 2) * kappaLogNormalPDF_f2 κ x) x := by
    refine (((((hk.sub_const μ).fun_pow 2).neg).div_const (2 * σ ^ 2)).congr_deriv ?_)
    by_cases hσ : σ = 0 <;> simp [hσ]; field_simp
  refine harg.exp.congr_deriv ?_; rw [← kappaLogNormalPDF_f1_def]; ring

/-- Explicit formula for `deriv (kappaLogNormalPDF_f1 μ σ κ) x` at `x > 0`. -/
theorem deriv_kappaLogNormalPDF_f1 (μ σ κ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kappaLogNormalPDF_f1 μ σ κ) x = -((Real.kappaLog κ x - μ) / σ ^ 2) *
      kappaLogNormalPDF_f1 μ σ κ x * kappaLogNormalPDF_f2 κ x :=
  (hasDerivAt_kappaLogNormalPDF_f1 μ σ κ hx).deriv

/-- Derivative of `f_2` at `x > 0`. -/
theorem hasDerivAt_kappaLogNormalPDF_f2 (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kappaLogNormalPDF_f2 κ)
      (((κ - 1) * x ^ κ - (κ + 1) * x ^ (-κ)) / (2 * x ^ 2)) x := by
  refine (((Real.hasDerivAt_rpow_const (p := κ - 1) (Or.inl hx.ne')).fun_add
    (Real.hasDerivAt_rpow_const (p := -κ - 1) (Or.inl hx.ne'))).div_const 2).congr_deriv ?_
  rw [show x ^ (κ - 1 - 1) = x ^ κ / x ^ 2 by
      rw [show κ - 1 - 1 = κ - (2 : ℕ) by ring, Real.rpow_sub hx, Real.rpow_natCast],
    show x ^ (-κ - 1 - 1) = x ^ (-κ) / x ^ 2 by
      rw [show -κ - 1 - 1 = -κ - (2 : ℕ) by ring, Real.rpow_sub hx, Real.rpow_natCast]]; ring

/-- Explicit formula for `deriv (kappaLogNormalPDF_f2 κ) x` at `x > 0`. -/
theorem deriv_kappaLogNormalPDF_f2 (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kappaLogNormalPDF_f2 κ) x = (((κ - 1) * x ^ κ - (κ + 1) * x ^ (-κ)) / (2 * x ^ 2)) :=
  (hasDerivAt_kappaLogNormalPDF_f2 κ hx).deriv

/-- Derivative of `kappaLogNormalPDFReal` at `x > 0` via the product rule (Eq. 62). -/
theorem hasDerivAt_kappaLogNormalPDFReal (μ σ κ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kappaLogNormalPDFReal μ σ κ) ((1 / (√(2 * Real.pi) * σ)) *
      (deriv (kappaLogNormalPDF_f1 μ σ κ) x * kappaLogNormalPDF_f2 κ x +
        kappaLogNormalPDF_f1 μ σ κ x * deriv (kappaLogNormalPDF_f2 κ) x)) x := by
  have h1 := hasDerivAt_kappaLogNormalPDF_f1 μ σ κ hx
  have h2 := hasDerivAt_kappaLogNormalPDF_f2 κ hx
  have hev : kappaLogNormalPDFReal μ σ κ =ᶠ[𝓝 x] fun t ↦ (1 / (√(2 * Real.pi) * σ)) *
      (kappaLogNormalPDF_f1 μ σ κ t * kappaLogNormalPDF_f2 κ t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [kappaLogNormalPDFReal_eq_mul μ σ κ ht, mul_assoc]
  exact (((h1.mul h2).const_mul _).congr_of_eventuallyEq hev).congr_deriv
    (by rw [h1.deriv, h2.deriv])

/-- Product-rule formula Eq. (62) for `deriv (kappaLogNormalPDFReal μ σ κ) x` at `x > 0`. -/
theorem deriv_kappaLogNormalPDFReal_eq_mul_rule (μ σ κ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (kappaLogNormalPDFReal μ σ κ) x = (1 / (√(2 * Real.pi) * σ)) *
      (deriv (kappaLogNormalPDF_f1 μ σ κ) x * kappaLogNormalPDF_f2 κ x +
        kappaLogNormalPDF_f1 μ σ κ x * deriv (kappaLogNormalPDF_f2 κ) x) :=
  (hasDerivAt_kappaLogNormalPDFReal μ σ κ hx).deriv

/-- **Lemma `lemma:f2-kp-leq-1` (derivative sign)**: for `0 ≤ κ ≤ 1` and `x > 0`,
`deriv f_2 x < 0`. -/
theorem deriv_kappaLogNormalPDF_f2_neg_of_le_one {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {x : ℝ} (hx : 0 < x) : deriv (kappaLogNormalPDF_f2 κ) x < 0 := by
  rw [deriv_kappaLogNormalPDF_f2 κ hx]
  have h1 : (κ - 1) * x ^ κ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκ1) (Real.rpow_pos_of_pos hx _).le
  have h2 : 0 < (κ + 1) * x ^ (-κ) := mul_pos (by linarith) (Real.rpow_pos_of_pos hx _)
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- **Lemma `lemma:f2-kp-leq-1` (monotonicity)**: for `0 ≤ κ ≤ 1`, `f_2` decreases on `(0, ∞)`.
-/
theorem strictAntiOn_kappaLogNormalPDF_f2_of_le_one {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    StrictAntiOn (kappaLogNormalPDF_f2 κ) (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_kappaLogNormalPDF_f2 κ hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ by
      rw [interior_Ioi] at hx
      exact deriv_kappaLogNormalPDF_f2_neg_of_le_one hκ0 hκ1 hx)

private lemma deriv_f2_sign_factor {κ x : ℝ} (hκ : 1 < κ) (hx : 0 < x) :
    ((κ - 1) * x ^ κ - (κ + 1) * x ^ (-κ)) =
      ((κ - 1) * (x ^ (2 * κ) - kappaLogNormalInflection κ ^ (2 * κ))) * x ^ (-κ) := by
  rw [kappaLogNormalInflection_rpow_two_mul hκ]
  have hadd : x ^ (2 * κ) * x ^ (-κ) = x ^ κ := by rw [← Real.rpow_add hx]; congr 1; ring
  have hne := sub_ne_zero.mpr hκ.ne'; rw [← hadd]; field_simp [hne]

/-- **Lemma `lemma:f2-kp-gt-1` (left of `x_+`)**: for `κ > 1` and `0 < x < x_+`,
`deriv f_2 x < 0`. -/
theorem deriv_kappaLogNormalPDF_f2_neg_of_lt_inflection {κ : ℝ} (hκ : 1 < κ) {x : ℝ}
    (hx : 0 < x) (hxlt : x < kappaLogNormalInflection κ) :
    deriv (kappaLogNormalPDF_f2 κ) x < 0 := by
  rw [deriv_kappaLogNormalPDF_f2 κ hx, deriv_f2_sign_factor hκ hx]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hκ)
    (sub_neg.mpr (Real.rpow_lt_rpow hx.le hxlt (by linarith)))) (Real.rpow_pos_of_pos hx _))
    (by positivity)

/-- **Lemma `lemma:f2-kp-gt-1` (at `x_+`)**: for `κ > 1`, `deriv f_2 x_+ = 0`. -/
theorem deriv_kappaLogNormalPDF_f2_inflection {κ : ℝ} (hκ : 1 < κ) :
    deriv (kappaLogNormalPDF_f2 κ) (kappaLogNormalInflection κ) = 0 := by
  have hx := kappaLogNormalInflection_pos hκ
  rw [deriv_kappaLogNormalPDF_f2 κ hx, deriv_f2_sign_factor hκ hx, sub_self, mul_zero, zero_mul,
    zero_div]

/-- **Lemma `lemma:f2-kp-gt-1` (right of `x_+`)**: for `κ > 1` and `x_+ < x`,
`0 < deriv f_2 x`. -/
theorem deriv_kappaLogNormalPDF_f2_pos_of_inflection_lt {κ : ℝ} (hκ : 1 < κ) {x : ℝ}
    (hx : kappaLogNormalInflection κ < x) : 0 < deriv (kappaLogNormalPDF_f2 κ) x := by
  have hx0 : 0 < x := (kappaLogNormalInflection_pos hκ).trans hx
  rw [deriv_kappaLogNormalPDF_f2 κ hx0, deriv_f2_sign_factor hκ hx0]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hκ) (sub_pos.mpr (Real.rpow_lt_rpow
    (kappaLogNormalInflection_pos hκ).le hx (by linarith)))) (Real.rpow_pos_of_pos hx0 _))
    (by positivity)

/-- **Lemma `lemma:f2-kp-gt-1` (decreasing on `(0, x_+]`)**: for `κ > 1`, `f_2` decreases on
`(0, x_+]`. -/
theorem strictAntiOn_kappaLogNormalPDF_f2_Ioc {κ : ℝ} (hκ : 1 < κ) :
    StrictAntiOn (kappaLogNormalPDF_f2 κ) (Set.Ioc 0 (kappaLogNormalInflection κ)) :=
  strictAntiOn_of_deriv_neg (convex_Ioc 0 (kappaLogNormalInflection κ))
    (fun _ hx ↦ (hasDerivAt_kappaLogNormalPDF_f2 κ hx.1).continuousAt.continuousWithinAt)
    (fun _ hx ↦ by
      rw [interior_Ioc] at hx; exact deriv_kappaLogNormalPDF_f2_neg_of_lt_inflection hκ hx.1 hx.2)

/-- **Lemma `lemma:f2-kp-gt-1` (increasing on `[x_+, ∞)`)**: for `κ > 1`, `f_2` increases on
`[x_+, ∞)`. -/
theorem strictMonoOn_kappaLogNormalPDF_f2_Ici {κ : ℝ} (hκ : 1 < κ) :
    StrictMonoOn (kappaLogNormalPDF_f2 κ) (Set.Ici (kappaLogNormalInflection κ)) :=
  strictMonoOn_of_deriv_pos (convex_Ici (kappaLogNormalInflection κ))
    (fun _ hx ↦ (hasDerivAt_kappaLogNormalPDF_f2 κ
      ((kappaLogNormalInflection_pos hκ).trans_le hx)).continuousAt.continuousWithinAt)
    (fun _ hx ↦ by
      rw [interior_Ici] at hx
      exact deriv_kappaLogNormalPDF_f2_pos_of_inflection_lt hκ hx)

private lemma deriv_f1_eq_zero_at_median (μ σ κ : ℝ) :
    deriv (kappaLogNormalPDF_f1 μ σ κ) (kappaLogNormalMedian μ κ) = 0 := by
  rw [deriv_kappaLogNormalPDF_f1 μ σ κ (median_pos μ κ), kappaLogNormalMedian_def,
    Real.kappaLog_kappaExp]; simp

private lemma deriv_f1_pos_of_lt_median (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) {x : ℝ}
    (hx : 0 < x) (hlt : x < kappaLogNormalMedian μ κ) :
    0 < deriv (kappaLogNormalPDF_f1 μ σ κ) x := by
  rw [deriv_kappaLogNormalPDF_f1 μ σ κ hx]
  have hklt := Real.strictMonoOn_kappaLog κ hx (median_pos μ κ) hlt
  rw [kappaLogNormalMedian_def, Real.kappaLog_kappaExp] at hklt
  exact mul_pos (mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hklt)
    (sq_pos_of_pos hσ))) (kappaLogNormalPDF_f1_pos μ σ κ x)) (kappaLogNormalPDF_f2_pos κ hx)

private lemma deriv_f1_neg_of_median_lt (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) {x : ℝ}
    (hgt : kappaLogNormalMedian μ κ < x) : deriv (kappaLogNormalPDF_f1 μ σ κ) x < 0 := by
  have hx : 0 < x := (median_pos μ κ).trans hgt
  rw [deriv_kappaLogNormalPDF_f1 μ σ κ hx]
  have hkgt := Real.strictMonoOn_kappaLog κ (median_pos μ κ) hx hgt
  rw [kappaLogNormalMedian_def, Real.kappaLog_kappaExp] at hkgt
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (sub_pos.mpr hkgt)
    (sq_pos_of_pos hσ))) (kappaLogNormalPDF_f1_pos μ σ κ x)) (kappaLogNormalPDF_f2_pos κ hx)

/-- **Repaired Lemma `lemma_signs-fder` (part i)**: at `μ_{0.5}`,
`f'_X(μ_{0.5}) = c * f'_2(μ_{0.5}) * f_1(μ_{0.5})` where `c = 1 / (√(2π) * σ)`. -/
theorem deriv_kappaLogNormalPDFReal_median (μ σ κ : ℝ) :
    deriv (kappaLogNormalPDFReal μ σ κ) (kappaLogNormalMedian μ κ) =
      (1 / (√(2 * Real.pi) * σ)) * deriv (kappaLogNormalPDF_f2 κ) (kappaLogNormalMedian μ κ) *
        kappaLogNormalPDF_f1 μ σ κ (kappaLogNormalMedian μ κ) := by
  rw [deriv_kappaLogNormalPDFReal_eq_mul_rule μ σ κ (median_pos μ κ), deriv_f1_eq_zero_at_median,
    zero_mul, zero_add]; ring

/-- Sign characterization of `f'_X(μ_{0.5})` (Lemma `lemma_signs-fder` part i). -/
theorem deriv_kappaLogNormalPDFReal_median_pos_iff (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    (0 < deriv (kappaLogNormalPDFReal μ σ κ) (kappaLogNormalMedian μ κ) ↔
      0 < deriv (kappaLogNormalPDF_f2 κ) (kappaLogNormalMedian μ κ)) ∧
    (deriv (kappaLogNormalPDFReal μ σ κ) (kappaLogNormalMedian μ κ) < 0 ↔
      deriv (kappaLogNormalPDF_f2 κ) (kappaLogNormalMedian μ κ) < 0) := by
  rw [deriv_kappaLogNormalPDFReal_median, kappaLogNormalPDF_f1_median, mul_one]
  have hc : 0 < 1 / (√(2 * Real.pi) * σ) := by positivity
  exact ⟨mul_pos_iff_of_pos_left hc, mul_neg_iff_pos_l hc⟩

/-- **Repaired Lemma `lemma_signs-fder` (part ii)**: for `κ > 1`, at `x_+`,
`f'_X(x_+) = c * f'_1(x_+) * f_2(x_+)` (repairing both omitted `c` and `f'_2(x_+) f_1(x_+)`). -/
theorem deriv_kappaLogNormalPDFReal_inflection (μ σ : ℝ) {κ : ℝ} (hκ : 1 < κ) :
    deriv (kappaLogNormalPDFReal μ σ κ) (kappaLogNormalInflection κ) =
      (1 / (√(2 * Real.pi) * σ)) *
        deriv (kappaLogNormalPDF_f1 μ σ κ) (kappaLogNormalInflection κ) *
        kappaLogNormalPDF_f2 κ (kappaLogNormalInflection κ) := by
  rw [deriv_kappaLogNormalPDFReal_eq_mul_rule μ σ κ (kappaLogNormalInflection_pos hκ),
    deriv_kappaLogNormalPDF_f2_inflection hκ, mul_zero, add_zero]; ring

/-- Sign characterization of `f'_X(x_+)` (Lemma `lemma_signs-fder` part ii). -/
theorem deriv_kappaLogNormalPDFReal_inflection_sign_iff (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 1 < κ) :
    (0 < deriv (kappaLogNormalPDFReal μ σ κ) (kappaLogNormalInflection κ) ↔
      0 < deriv (kappaLogNormalPDF_f1 μ σ κ) (kappaLogNormalInflection κ)) ∧
    (deriv (kappaLogNormalPDFReal μ σ κ) (kappaLogNormalInflection κ) < 0 ↔
      deriv (kappaLogNormalPDF_f1 μ σ κ) (kappaLogNormalInflection κ) < 0) := by
  rw [deriv_kappaLogNormalPDFReal_inflection μ σ hκ, mul_assoc,
    mul_comm (deriv (kappaLogNormalPDF_f1 μ σ κ) (kappaLogNormalInflection κ)), ← mul_assoc]
  have hpos : 0 < (1 / (√(2 * Real.pi) * σ)) *
      kappaLogNormalPDF_f2 κ (kappaLogNormalInflection κ) :=
    mul_pos (by positivity) (kappaLogNormalPDF_f2_pos κ (kappaLogNormalInflection_pos hκ))
  exact ⟨mul_pos_iff_of_pos_left hpos, mul_neg_iff_pos_l hpos⟩

/-- **Counterexample to literal Lemma `lemma_signs-fder` (ii)**: at `(0, 1, 2)`,
`μ_{0.5} ≠ x_+` and `f'_2(x_+) * f_1(x_+) = 0 ≠ f'_X(x_+)`. -/
theorem lemma_signs_fder_part2_counterexample :
    ∃ μ σ κ : ℝ, 0 < σ ∧ 1 < κ ∧ kappaLogNormalMedian μ κ ≠ kappaLogNormalInflection κ ∧
      deriv (kappaLogNormalPDF_f2 κ) (kappaLogNormalInflection κ) *
        kappaLogNormalPDF_f1 μ σ κ (kappaLogNormalInflection κ) = 0 ∧
      deriv (kappaLogNormalPDFReal μ σ κ) (kappaLogNormalInflection κ) ≠ 0 := by
  have hlt : kappaLogNormalMedian 0 2 < kappaLogNormalInflection 2 := by
    rw [kappaLogNormalMedian_def, Real.kappaExp_zero_right]
    exact one_lt_kappaLogNormalInflection (by norm_num)
  exact ⟨0, 1, 2, one_pos, by norm_num, hlt.ne,
    by rw [deriv_kappaLogNormalPDF_f2_inflection (by norm_num), zero_mul],
    ((deriv_kappaLogNormalPDFReal_inflection_sign_iff 0 one_pos
      (by norm_num)).2.mpr (deriv_f1_neg_of_median_lt 0 one_pos 2 hlt)).ne⟩

/-! ### 2. Boundary Limits, `κ = 0` Lognormal Mode, and Mode Localization -/

private lemma exp_sub_sq_le_exp_neg {y μ σ : ℝ} (hσ : 0 < σ) (hy : 1 ≤ y)
    (hbig : 2 * |μ| + 8 * σ ^ 2 + 1 ≤ y) :
    Real.exp (-((y - μ) ^ 2) / (2 * σ ^ 2)) ≤ Real.exp (-y) := by
  apply Real.exp_le_exp.mpr
  have htri := abs_sub_abs_le_abs_sub y μ; rw [abs_of_nonneg (zero_le_one.trans hy)] at htri
  have hmu : |μ| ≤ y / 2 := by linarith [sq_nonneg σ]
  have hsq : (y / 2) ^ 2 ≤ (y - μ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity)
      (by linarith [sub_le_sub_left hmu y]) 2).trans_eq (sq_abs _)
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  nlinarith [abs_nonneg μ, show 8 * σ ^ 2 ≤ y by linarith [abs_nonneg μ]]

/-- Boundary limit `f_X(x) → 0` as `x → 0⁺` for `κ > 0, σ > 0`. -/
theorem tendsto_kappaLogNormalPDFReal_nhdsGT_zero (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    Tendsto (kappaLogNormalPDFReal μ σ κ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 + 1 / κ)
  set c := 1 / (2 * √(2 * Real.pi) * σ); have hc : 0 < c := by positivity
  have hpow : Tendsto (fun u : ℝ ↦ c * 2 * (2 * κ * u + 1) ^ N * Real.exp (-u)) atTop (𝓝 0) := by
    have h0 :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul (c * 2 * (2 * κ + 1) ^ N)
    rw [mul_zero] at h0; refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hle : 2 * κ * u + 1 ≤ (2 * κ + 1) * u := by nlinarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc c * 2 * (2 * κ * u + 1) ^ N * Real.exp (-u)
        ≤ c * 2 * ((2 * κ + 1) * u) ^ N * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle N) (by positivity))
            (Real.exp_pos _).le
      _ = c * 2 * (2 * κ + 1) ^ N * (u ^ N * Real.exp (-u)) := by rw [mul_pow]; ring
  have hu : Tendsto (fun x : ℝ ↦ -Real.kappaLog κ x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_kappaLog_nhdsGT_zero κ)
  refine squeeze_zero_norm' ?_ (hpow.comp hu)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    hu.eventually_ge_atTop (2 * |μ| + 8 * σ ^ 2 + 1)] with x hx hbig
  have hx0 := hx.1; have hx1 := hx.2.le; set u := -Real.kappaLog κ x
  have hu1 : 1 ≤ u := by linarith [abs_nonneg μ, sq_nonneg σ]
  rw [kappaLogNormalPDFReal_of_pos μ σ κ hx0, Real.norm_of_nonneg (by positivity)]
  have h1 : x ^ (κ - 1) + x ^ (-κ - 1) ≤ 2 * (2 * κ * u + 1) ^ N := by
    have hpow_le := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith : -κ - 1 ≤ κ - 1)
    have hrpow_id : x ^ (-κ - 1) = (x ^ (-κ)) ^ (1 + 1 / κ) := by
      rw [← Real.rpow_mul hx0.le]; congr 1; field_simp [hκ.ne']; ring
    have hpowN : (x ^ (-κ)) ^ (1 + 1 / κ) ≤ (x ^ (-κ)) ^ N :=
      (Real.rpow_le_rpow_of_exponent_le
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (by linarith)) hN.le).trans_eq
        (Real.rpow_natCast _ N)
    have hklog : x ^ (-κ) = 2 * κ * u + x ^ κ := by
      dsimp [u]; rw [Real.kappaLog_of_ne_zero hκ.ne', Real.rpow_neg hx0.le]; field_simp [hκ.ne']
      ring
    have hbase : x ^ (-κ) ≤ 2 * κ * u + 1 := by linarith [Real.rpow_le_one hx0.le hx1 hκ.le]
    linarith [hrpow_id ▸ hpowN.trans (pow_le_pow_left₀ (Real.rpow_pos_of_pos hx0 _).le hbase N)]
  have h2 : Real.exp (-((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)) ≤ Real.exp (-u) := by
    rw [show (Real.kappaLog κ x - μ) ^ 2 = (u - (-μ)) ^ 2 by dsimp [u]; ring]
    exact exp_sub_sq_le_exp_neg hσ hu1 (by simpa [abs_neg] using hbig)
  calc (1 / (2 * √(2 * Real.pi) * σ)) *
        Real.exp (-((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)) * (x ^ (κ - 1) + x ^ (-κ - 1))
      ≤ c * Real.exp (-u) * (2 * (2 * κ * u + 1) ^ N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hc.le) h1 (by positivity) (by positivity)
    _ = c * 2 * (2 * κ * u + 1) ^ N * Real.exp (-u) := by ring

/-- Boundary limit `f_X(x) → 0` as `x → +∞` for `κ > 0, σ > 0`. -/
theorem tendsto_kappaLogNormalPDFReal_atTop (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    Tendsto (kappaLogNormalPDFReal μ σ κ) atTop (𝓝 0) := by
  set c := 1 / (2 * √(2 * Real.pi) * σ); have hc : 0 < c := by positivity
  have hlin_exp : Tendsto (fun y : ℝ ↦ c * (2 * κ * y + 2) * Real.exp (-y)) atTop (𝓝 0) := by
    have h1 := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (2 * κ)).add
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2)).const_mul c
    simp only [mul_zero, add_zero] at h1; exact h1.congr fun y ↦ by simp only [pow_one]; ring
  have hy := Real.tendsto_kappaLog_atTop κ
  refine squeeze_zero_norm' ?_ (hlin_exp.comp hy)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hy.eventually_ge_atTop (2 * |μ| + 8 * σ ^ 2 + 1)] with x hx1 hbig
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  set y := Real.kappaLog κ x; have hy1 : 1 ≤ y := by linarith [abs_nonneg μ, sq_nonneg σ]
  rw [kappaLogNormalPDFReal_of_pos μ σ κ hx0, Real.norm_of_nonneg (by positivity)]
  have h1 : x ^ (κ - 1) + x ^ (-κ - 1) ≤ 2 * κ * y + 2 := by
    have hneg := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith : -κ - 1 ≤ 0)
    have hxk : x ^ κ = 2 * κ * y + x ^ (-κ) := by
      dsimp [y]; rw [Real.kappaLog_of_ne_zero hκ.ne']; field_simp [hκ.ne']; ring
    have hxnegk := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith : -κ ≤ 0)
    have hpos : x ^ (κ - 1) ≤ 2 * κ * y + 1 := (le_or_gt κ 1).elim (fun _ ↦ by
      linarith [Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith : κ - 1 ≤ 0),
        mul_nonneg (by positivity : 0 ≤ 2 * κ) (zero_le_one.trans hy1)])
      fun _ ↦ by linarith [Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : κ - 1 ≤ κ)]
    linarith
  have h2 := exp_sub_sq_le_exp_neg hσ hy1 hbig
  calc (1 / (2 * √(2 * Real.pi) * σ)) *
        Real.exp (-((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)) * (x ^ (κ - 1) + x ^ (-κ - 1))
      ≤ c * Real.exp (-y) * (2 * κ * y + 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hc.le) h1 (by positivity) (by positivity)
    _ = c * (2 * κ * y + 2) * Real.exp (-y) := by ring

/-- `kappaLogNormalPDFReal μ σ κ` is continuous on `[0, ∞)` for `κ > 0, σ > 0`. -/
theorem continuousOn_kappaLogNormalPDFReal_Ici (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    ContinuousOn (kappaLogNormalPDFReal μ σ κ) (Set.Ici 0) := fun x hx ↦
  hx.eq_or_lt.elim (fun h ↦ by
    rw [← h, ContinuousWithinAt, ← insert_Ioi, nhdsWithin_insert, tendsto_sup]
    exact ⟨tendsto_pure_nhds _ 0, (kappaLogNormalPDFReal_of_nonpos μ σ κ le_rfl).symm ▸
      tendsto_kappaLogNormalPDFReal_nhdsGT_zero μ hσ hκ⟩)
    fun h ↦ ((hasDerivAt_kappaLogNormalPDFReal μ σ κ h).continuousAt).continuousWithinAt

/-- Any `κ > 0, σ > 0` admits at least one global mode in `(0, ∞)`. -/
theorem exists_globalMax_kappaLogNormalPDFReal (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    ∃ x_max ∈ Set.Ioi 0, IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ x_max ∧
      IsLocalMax (kappaLogNormalPDFReal μ σ κ) x_max ∧
        deriv (kappaLogNormalPDFReal μ σ κ) x_max = 0 := by
  have h1pos := kappaLogNormalPDFReal_pos μ hσ κ one_pos
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_kappaLogNormalPDFReal_atTop μ hσ hκ).eventually (Iio_mem_nhds h1pos))
  set M := max 1 R
  obtain ⟨xm, _, hmaxM⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_trans zero_le_one (le_max_left 1 R)))
    ((continuousOn_kappaLogNormalPDFReal_Ici μ hσ hκ).mono Icc_subset_Ici_self)
  have h1_mem : (1 : ℝ) ∈ Set.Icc 0 M := ⟨zero_le_one, le_max_left 1 R⟩
  have hxm_pos : 0 < xm := by
    by_contra hle; push Not at hle
    have hmax1 : kappaLogNormalPDFReal μ σ κ 1 ≤ kappaLogNormalPDFReal μ σ κ xm :=
      hmaxM h1_mem
    have hxm0 := kappaLogNormalPDFReal_of_nonpos μ σ κ hle
    linarith
  have hmaxUniv : IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ xm := fun x _ ↦
    (le_or_gt x 0).elim
      (fun h ↦ show kappaLogNormalPDFReal μ σ κ x ≤ kappaLogNormalPDFReal μ σ κ xm by
        rw [kappaLogNormalPDFReal_of_nonpos μ σ κ h]
        exact (kappaLogNormalPDFReal_pos μ hσ κ hxm_pos).le)
      fun hxpos ↦ (le_or_gt x M).elim (fun hxM ↦ hmaxM ⟨hxpos.le, hxM⟩) fun hMx ↦
        le_trans (hR x (le_trans (le_max_right 1 R) hMx.le)).le (hmaxM h1_mem)
  have hloc := hmaxUniv.isLocalMax Filter.univ_mem
  exact ⟨xm, hxm_pos, hmaxUniv, hloc, hloc.deriv_eq_zero⟩

private lemma exists_localMax_Ioo_of_deriv_neg_right {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hcont : ContinuousOn f (Set.Icc 0 b)) (hf0 : f 0 = 0) (hfb : 0 < f b)
    (hd : DifferentiableAt ℝ f b) (hf' : deriv f b < 0) :
    ∃ x ∈ Set.Ioo 0 b, IsLocalMax f x ∧ deriv f x = 0 := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.le) hcont
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hbm : f b ≤ f 0 := hmax (right_mem_Icc.mpr hb.le)
    linarith
  have hmb : m ≠ b := by
    rintro rfl
    have hev : ∀ᶠ t in 𝓝[≠] m, slope f m t < 0 :=
      (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).eventually (Iio_mem_nhds hf')
    have hIoo : ∀ᶠ t in 𝓝[<] m, t ∈ Set.Ioo 0 m := Ioo_mem_nhdsLT hb
    obtain ⟨t, ht_Ioo, ht_slope⟩ := (hIoo.and (hev.filter_mono (nhdsLT_le_nhdsNE m))).exists
    rw [slope_def_field] at ht_slope
    have hp := mul_pos_of_neg_of_neg ht_slope (sub_neg.mpr ht_Ioo.2)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ht_Ioo.2.ne)] at hp
    have htm : f t ≤ f m := hmax (Ioo_subset_Icc_self ht_Ioo)
    linarith
  have hmIoo : m ∈ Set.Ioo 0 b := ⟨lt_of_le_of_ne hm.1 hm0.symm, lt_of_le_of_ne hm.2 hmb⟩
  have hloc := (show IsMaxOn f (Set.Ioo 0 b) m from fun _ hx ↦
    hmax (Ioo_subset_Icc_self hx)).isLocalMax (isOpen_Ioo.mem_nhds hmIoo)
  exact ⟨m, hmIoo, hloc, hloc.deriv_eq_zero⟩

/-- Strict monotonicity of `kappaLogNormalPDFReal μ σ κ` on a convex subset `s ⊆ (0, ∞)` where
its derivative is strictly positive on `interior s`. -/
theorem strictMonoOn_kappaLogNormalPDFReal_of_deriv_pos {μ σ κ : ℝ} {s : Set ℝ}
    (hc : Convex ℝ s) (hs : ∀ x ∈ s, 0 < x)
    (hd : ∀ x ∈ interior s, 0 < deriv (kappaLogNormalPDFReal μ σ κ) x) :
    StrictMonoOn (kappaLogNormalPDFReal μ σ κ) s :=
  strictMonoOn_of_deriv_pos hc (fun x hx ↦
    (hasDerivAt_kappaLogNormalPDFReal μ σ κ (hs x hx)).continuousAt.continuousWithinAt) hd

/-- Strict antitonicity of `kappaLogNormalPDFReal μ σ κ` on a convex subset `s ⊆ (0, ∞)` where
its derivative is strictly negative on `interior s`. -/
theorem strictAntiOn_kappaLogNormalPDFReal_of_deriv_neg {μ σ κ : ℝ} {s : Set ℝ}
    (hc : Convex ℝ s) (hs : ∀ x ∈ s, 0 < x)
    (hd : ∀ x ∈ interior s, deriv (kappaLogNormalPDFReal μ σ κ) x < 0) :
    StrictAntiOn (kappaLogNormalPDFReal μ σ κ) s :=
  strictAntiOn_of_deriv_neg hc (fun x hx ↦
    (hasDerivAt_kappaLogNormalPDFReal μ σ κ (hs x hx)).continuousAt.continuousWithinAt) hd

/-- If `kappaLogNormalPDFReal μ σ κ` is strictly increasing on `(0, m]` and strictly decreasing on
`[m, ∞)` for some `m > 0` where `0 < f_X(m)`, then `m` is its unique global maximum on `ℝ`. -/
theorem isUniqueGlobalMax_kappaLogNormalPDFReal_of_mono_anti {μ σ κ m : ℝ} (hm : 0 < m)
    (hfpos : 0 < kappaLogNormalPDFReal μ σ κ m)
    (hmono : StrictMonoOn (kappaLogNormalPDFReal μ σ κ) (Set.Ioc 0 m))
    (hanti : StrictAntiOn (kappaLogNormalPDFReal μ σ κ) (Set.Ici m)) :
    IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ m ∧
      ∀ x, x ≠ m → kappaLogNormalPDFReal μ σ κ x < kappaLogNormalPDFReal μ σ κ m := by
  have huniq : ∀ x, x ≠ m →
      kappaLogNormalPDFReal μ σ κ x < kappaLogNormalPDFReal μ σ κ m := fun x hxne ↦
    (le_or_gt x 0).elim
      (fun hx0 ↦ by rwa [kappaLogNormalPDFReal_of_nonpos μ σ κ hx0])
      fun hxpos ↦ (lt_or_gt_of_ne hxne).elim
        (fun hlt ↦ hmono ⟨hxpos, hlt.le⟩ ⟨hm, le_rfl⟩ hlt)
        fun hgt ↦ hanti le_rfl hgt.le hgt
  exact ⟨fun x _ ↦ (eq_or_ne x m).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (huniq x h).le, huniq⟩

/-- Exact derivative formula for `κ = 0` (lognormal PDF) on `(0, ∞)`. -/
theorem deriv_kappaLogNormalPDFReal_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    deriv (kappaLogNormalPDFReal μ σ 0) x = -(1 / (√(2 * Real.pi) * σ)) *
      kappaLogNormalPDF_f1 μ σ 0 x * ((Real.log x - (μ - σ ^ 2)) / (σ ^ 2 * x ^ 2)) := by
  rw [deriv_kappaLogNormalPDFReal_eq_mul_rule μ σ 0 hx, deriv_kappaLogNormalPDF_f1 μ σ 0 hx,
    deriv_kappaLogNormalPDF_f2 0 hx, kappaLogNormalPDF_f2_def]
  simp only [Real.kappaLog_zero_left, zero_sub, neg_zero, zero_add, Real.rpow_neg_one,
    Real.rpow_zero]
  field_simp [hσ.ne', hx.ne']; ring

/-- For `κ = 0` and `σ > 0`, `f_X` is strictly increasing on `(0, exp(μ - σ^2)]`. -/
theorem strictMonoOn_kappaLogNormalPDFReal_zero_left (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (kappaLogNormalPDFReal μ σ 0) (Set.Ioc 0 (Real.exp (μ - σ ^ 2))) :=
  strictMonoOn_kappaLogNormalPDFReal_of_deriv_pos (convex_Ioc _ _) (fun _ hx ↦ hx.1)
    fun x hx ↦ by
      rw [interior_Ioc] at hx; rw [deriv_kappaLogNormalPDFReal_zero μ hσ hx.1]
      nlinarith [mul_pos (by positivity : 0 < 1 / (√(2 * Real.pi) * σ))
        (kappaLogNormalPDF_f1_pos μ σ 0 x),
        div_neg_of_neg_of_pos (sub_neg.mpr ((Real.log_lt_iff_lt_exp hx.1).mpr hx.2))
          (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hx.1))]

/-- For `κ = 0` and `σ > 0`, `f_X` is strictly decreasing on `[exp(μ - σ^2), ∞)`. -/
theorem strictAntiOn_kappaLogNormalPDFReal_zero_right (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (kappaLogNormalPDFReal μ σ 0) (Set.Ici (Real.exp (μ - σ ^ 2))) :=
  strictAntiOn_kappaLogNormalPDFReal_of_deriv_neg (convex_Ici _)
    (fun _ hx ↦ (Real.exp_pos _).trans_le hx) fun x hx ↦ by
      rw [interior_Ici] at hx; have hx0 : 0 < x := (Real.exp_pos _).trans hx
      rw [deriv_kappaLogNormalPDFReal_zero μ hσ hx0]
      nlinarith [mul_pos (by positivity : 0 < 1 / (√(2 * Real.pi) * σ))
        (kappaLogNormalPDF_f1_pos μ σ 0 x),
        div_pos (sub_pos.mpr ((Real.lt_log_iff_exp_lt hx0).mpr hx))
          (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hx0))]

/-- **Theorem 1 (`κ = 0` lognormal mode)**: `exp(μ - σ^2)` is the unique global maximum. -/
theorem isUniqueGlobalMax_kappaLogNormalPDFReal_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsMaxOn (kappaLogNormalPDFReal μ σ 0) Set.univ (Real.exp (μ - σ ^ 2)) ∧
      ∀ x : ℝ, x ≠ Real.exp (μ - σ ^ 2) →
        kappaLogNormalPDFReal μ σ 0 x < kappaLogNormalPDFReal μ σ 0 (Real.exp (μ - σ ^ 2)) :=
  isUniqueGlobalMax_kappaLogNormalPDFReal_of_mono_anti (Real.exp_pos _)
    (kappaLogNormalPDFReal_pos μ hσ 0 (Real.exp_pos _))
    (strictMonoOn_kappaLogNormalPDFReal_zero_left μ hσ)
    (strictAntiOn_kappaLogNormalPDFReal_zero_right μ hσ)

/-- For `0 < κ ≤ 1` and `σ > 0`, `f'_X(x) < 0` for all `x ≥ μ_{0.5}`. -/
theorem deriv_kappaLogNormalPDFReal_neg_of_le_one_of_median_le (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {x : ℝ} (hx : kappaLogNormalMedian μ κ ≤ x) :
    deriv (kappaLogNormalPDFReal μ σ κ) x < 0 := by
  have hx0 : 0 < x := (median_pos μ κ).trans_le hx
  rw [deriv_kappaLogNormalPDFReal_eq_mul_rule μ σ κ hx0]
  have ht1 : deriv (kappaLogNormalPDF_f1 μ σ κ) x * kappaLogNormalPDF_f2 κ x ≤ 0 :=
    hx.eq_or_lt.elim (fun h ↦ by rw [← h, deriv_f1_eq_zero_at_median, zero_mul]) fun h ↦
      mul_nonpos_of_nonpos_of_nonneg (deriv_f1_neg_of_median_lt μ hσ κ h).le
        (kappaLogNormalPDF_f2_pos κ hx0).le
  have ht2 := mul_neg_of_pos_of_neg (kappaLogNormalPDF_f1_pos μ σ κ x)
    (deriv_kappaLogNormalPDF_f2_neg_of_le_one hκ0.le hκ1 hx0)
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- For `0 < κ ≤ 1` and `σ > 0`, `f_X` is strictly decreasing on `[μ_{0.5}, ∞)`. -/
theorem strictAntiOn_kappaLogNormalPDFReal_of_le_one (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    StrictAntiOn (kappaLogNormalPDFReal μ σ κ) (Set.Ici (kappaLogNormalMedian μ κ)) :=
  strictAntiOn_kappaLogNormalPDFReal_of_deriv_neg (convex_Ici _)
    (fun _ hx ↦ (median_pos μ κ).trans_le hx) fun _ hx ↦ by
      rw [interior_Ici] at hx
      exact deriv_kappaLogNormalPDFReal_neg_of_le_one_of_median_le μ hσ hκ0 hκ1 hx.le

private lemma exists_mode_Ioo_zero_median {μ σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hd : deriv (kappaLogNormalPDFReal μ σ κ) (kappaLogNormalMedian μ κ) < 0) :
    ∃ x_star ∈ Set.Ioo 0 (kappaLogNormalMedian μ κ),
      IsLocalMax (kappaLogNormalPDFReal μ σ κ) x_star ∧
        deriv (kappaLogNormalPDFReal μ σ κ) x_star = 0 :=
  exists_localMax_Ioo_of_deriv_neg_right (median_pos μ κ)
    ((continuousOn_kappaLogNormalPDFReal_Ici μ hσ hκ).mono Icc_subset_Ici_self)
    (kappaLogNormalPDFReal_of_nonpos μ σ κ le_rfl)
    (kappaLogNormalPDFReal_pos μ hσ κ (median_pos μ κ))
    (hasDerivAt_kappaLogNormalPDFReal μ σ κ (median_pos μ κ)).differentiableAt hd

/-- **Theorem 1 & Appendix A (`0 < κ ≤ 1`)**: local max in `(0, μ_{0.5})`, no critical points in
`[μ_{0.5}, ∞)`, and every global mode in `(0, μ_{0.5})`. -/
theorem exists_mode_Ioo_zero_median_of_le_one (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    (∃ x_star ∈ Set.Ioo 0 (kappaLogNormalMedian μ κ),
      IsLocalMax (kappaLogNormalPDFReal μ σ κ) x_star ∧
        deriv (kappaLogNormalPDFReal μ σ κ) x_star = 0) ∧
    (∀ x ∈ Set.Ici (kappaLogNormalMedian μ κ), deriv (kappaLogNormalPDFReal μ σ κ) x ≠ 0) ∧
    (∀ x, IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ x →
      x ∈ Set.Ioo 0 (kappaLogNormalMedian μ κ)) := by
  refine ⟨exists_mode_Ioo_zero_median hσ hκ0
    (deriv_kappaLogNormalPDFReal_neg_of_le_one_of_median_le μ hσ hκ0 hκ1 le_rfl),
    fun x hx ↦ (deriv_kappaLogNormalPDFReal_neg_of_le_one_of_median_le μ hσ hκ0 hκ1 hx).ne,
    fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by
    by_contra hle; push Not at hle
    have hxm : kappaLogNormalPDFReal μ σ κ (kappaLogNormalMedian μ κ) ≤
        kappaLogNormalPDFReal μ σ κ x := hx (Set.mem_univ (kappaLogNormalMedian μ κ))
    have hxnonpos := kappaLogNormalPDFReal_of_nonpos μ σ κ hle
    have hmedpos := kappaLogNormalPDFReal_pos μ hσ κ (median_pos μ κ)
    linarith
  exact ⟨hx0, not_le.mp fun hge ↦
    (deriv_kappaLogNormalPDFReal_neg_of_le_one_of_median_le μ hσ hκ0 hκ1 hge).ne
      (hx.isLocalMax Filter.univ_mem).deriv_eq_zero⟩

/-- For `κ > 1`, `σ > 0`, and `μ_{0.5} < x_+`, `f'_X(x) < 0` on `[μ_{0.5}, x_+]`. -/
theorem deriv_kappaLogNormalPDFReal_neg_on_Icc_median_inflection (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 1 < κ) (hmed : kappaLogNormalMedian μ κ < kappaLogNormalInflection κ)
    {x : ℝ} (hx : x ∈ Set.Icc (kappaLogNormalMedian μ κ) (kappaLogNormalInflection κ)) :
    deriv (kappaLogNormalPDFReal μ σ κ) x < 0 := by
  have hx0 : 0 < x := (median_pos μ κ).trans_le hx.1
  rw [deriv_kappaLogNormalPDFReal_eq_mul_rule μ σ κ hx0]
  have ht2 : kappaLogNormalPDF_f1 μ σ κ x * deriv (kappaLogNormalPDF_f2 κ) x ≤ 0 :=
    hx.2.eq_or_lt.elim (fun h ↦ by rw [h, deriv_kappaLogNormalPDF_f2_inflection hκ, mul_zero])
      fun h ↦ (mul_neg_of_pos_of_neg (kappaLogNormalPDF_f1_pos μ σ κ x)
        (deriv_kappaLogNormalPDF_f2_neg_of_lt_inflection hκ hx0 h)).le
  refine mul_neg_of_pos_of_neg (by positivity) (hx.1.eq_or_lt.elim (fun h ↦ by
    rw [← h, deriv_f1_eq_zero_at_median, zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg (kappaLogNormalPDF_f1_pos μ σ κ _)
      (deriv_kappaLogNormalPDF_f2_neg_of_lt_inflection hκ (median_pos μ κ) hmed)) fun h ↦
    add_lt_of_lt_of_nonpos (mul_neg_of_neg_of_pos (deriv_f1_neg_of_median_lt μ hσ κ h)
      (kappaLogNormalPDF_f2_pos κ hx0)) ht2)

/-- **Theorem 1 & Appendix A (`κ > 1`, `μ_{0.5} < x_+`)**: local max in `(0, μ_{0.5})`, no
critical points in `[μ_{0.5}, x_+]`, and all other positive critical points in `(x_+, ∞)`. -/
theorem exists_mode_Ioo_zero_median_of_median_lt_inflection (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 1 < κ) (hmed : kappaLogNormalMedian μ κ < kappaLogNormalInflection κ) :
    (∃ x_star ∈ Set.Ioo 0 (kappaLogNormalMedian μ κ),
      IsLocalMax (kappaLogNormalPDFReal μ σ κ) x_star ∧
        deriv (kappaLogNormalPDFReal μ σ κ) x_star = 0) ∧
    (∀ x ∈ Set.Icc (kappaLogNormalMedian μ κ) (kappaLogNormalInflection κ),
      deriv (kappaLogNormalPDFReal μ σ κ) x ≠ 0) ∧
    (∀ x > 0, deriv (kappaLogNormalPDFReal μ σ κ) x = 0 →
      x ∈ Set.Ioo 0 (kappaLogNormalMedian μ κ) ∪ Set.Ioi (kappaLogNormalInflection κ)) :=
  ⟨exists_mode_Ioo_zero_median hσ (zero_lt_one.trans hκ)
    (deriv_kappaLogNormalPDFReal_neg_on_Icc_median_inflection μ hσ hκ hmed ⟨le_rfl, hmed.le⟩),
    fun x hx ↦ (deriv_kappaLogNormalPDFReal_neg_on_Icc_median_inflection μ hσ hκ hmed hx).ne,
    fun x hx hdx ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, not_or, not_and, not_lt] at hnot
      exact (deriv_kappaLogNormalPDFReal_neg_on_Icc_median_inflection μ hσ hκ hmed
        ⟨hnot.1 hx, hnot.2⟩).ne hdx⟩

/-- For `κ > 1`, `σ > 0`, and `x_+ < μ_{0.5}`, `0 < f'_X(x)` on `[x_+, μ_{0.5}]`. -/
theorem deriv_kappaLogNormalPDFReal_pos_on_Icc_inflection_median (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 1 < κ) (hinf : kappaLogNormalInflection κ < kappaLogNormalMedian μ κ)
    {x : ℝ} (hx : x ∈ Set.Icc (kappaLogNormalInflection κ) (kappaLogNormalMedian μ κ)) :
    0 < deriv (kappaLogNormalPDFReal μ σ κ) x := by
  have hx0 : 0 < x := (kappaLogNormalInflection_pos hκ).trans_le hx.1
  rw [deriv_kappaLogNormalPDFReal_eq_mul_rule μ σ κ hx0]
  have ht2 : 0 ≤ kappaLogNormalPDF_f1 μ σ κ x * deriv (kappaLogNormalPDF_f2 κ) x :=
    hx.1.eq_or_lt.elim (fun h ↦ by rw [← h, deriv_kappaLogNormalPDF_f2_inflection hκ, mul_zero])
      fun h ↦ (mul_pos (kappaLogNormalPDF_f1_pos μ σ κ x)
        (deriv_kappaLogNormalPDF_f2_pos_of_inflection_lt hκ h)).le
  refine mul_pos (by positivity) (hx.2.eq_or_lt.elim (fun h ↦ by
    rw [h, deriv_f1_eq_zero_at_median, zero_mul, zero_add]
    exact mul_pos (kappaLogNormalPDF_f1_pos μ σ κ _)
      (deriv_kappaLogNormalPDF_f2_pos_of_inflection_lt hκ (h ▸ hinf))) fun h ↦
    add_pos_of_pos_of_nonneg (mul_pos (deriv_f1_pos_of_lt_median μ hσ κ hx0 h)
      (kappaLogNormalPDF_f2_pos κ hx0)) ht2)

/-- **Theorem 1 & Appendix A (`κ > 1`, `x_+ < μ_{0.5}`)**: all positive critical points and global
maxima lie in `(0, x_+) ∪ (μ_{0.5}, ∞)`, with none in `[x_+, μ_{0.5}]`. -/
theorem criticalPoints_of_inflection_lt_median (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 1 < κ) (hinf : kappaLogNormalInflection κ < kappaLogNormalMedian μ κ) :
    (∀ x ∈ Set.Icc (kappaLogNormalInflection κ) (kappaLogNormalMedian μ κ),
      deriv (kappaLogNormalPDFReal μ σ κ) x ≠ 0) ∧
    (∀ x > 0, deriv (kappaLogNormalPDFReal μ σ κ) x = 0 →
      x ∈ Set.Ioo 0 (kappaLogNormalInflection κ) ∪ Set.Ioi (kappaLogNormalMedian μ κ)) ∧
    (∃ x_max ∈ Set.Ioo 0 (kappaLogNormalInflection κ) ∪ Set.Ioi (kappaLogNormalMedian μ κ),
      IsMaxOn (kappaLogNormalPDFReal μ σ κ) Set.univ x_max) := by
  have hne : ∀ x ∈ Set.Icc (kappaLogNormalInflection κ) (kappaLogNormalMedian μ κ),
      deriv (kappaLogNormalPDFReal μ σ κ) x ≠ 0 := fun x hx ↦
    (deriv_kappaLogNormalPDFReal_pos_on_Icc_inflection_median μ hσ hκ hinf hx).ne'
  have hloc : ∀ x > 0, deriv (kappaLogNormalPDFReal μ σ κ) x = 0 →
      x ∈ Set.Ioo 0 (kappaLogNormalInflection κ) ∪ Set.Ioi (kappaLogNormalMedian μ κ) :=
    fun x hx hdx ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, not_or, not_and, not_lt] at hnot
      exact hne x ⟨hnot.1 hx, hnot.2⟩ hdx
  obtain ⟨xm, hxm_pos, hmax, _, hdx⟩ :=
    exists_globalMax_kappaLogNormalPDFReal μ hσ (zero_lt_one.trans hκ)
  exact ⟨hne, hloc, ⟨xm, hloc xm hxm_pos hdx, hmax⟩⟩

/-- When `κ > 1` and `μ_{0.5} = x_+`, `f'_X(x_+) = 0` holds unconditionally. -/
theorem deriv_kappaLogNormalPDFReal_inflection_eq_zero_of_median_eq (μ σ : ℝ) {κ : ℝ}
    (hκ : 1 < κ) (heq : kappaLogNormalMedian μ κ = kappaLogNormalInflection κ) :
    deriv (kappaLogNormalPDFReal μ σ κ) (kappaLogNormalInflection κ) = 0 := by
  rw [deriv_kappaLogNormalPDFReal_inflection μ σ hκ, ← heq, deriv_f1_eq_zero_at_median, mul_zero,
    zero_mul]

end Papers.arxiv_2505_14713
