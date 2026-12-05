module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Assunção, Flávio Figueiredo,
   Francisco N. Tinoco Júnior, Léo M. de Sá-Freire, Fábio Silva, "An Interpretable Measure for
   Quantifying Predictive Dependence between Continuous Random Variables -- Extended Version",
   arXiv:2501.10815 (v1), https://arxiv.org/abs/2501.10815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.ConditionalDensity
public import PaperLib.Statistics.Nonparametric.KernelDensity

/-!
# Definitions for the Predictive Dependence Measure (PREDEP)

This module defines the theoretical and empirical quantities underlying the predictive dependence
measure PREDEP ($\alpha_{Y \mid X}$) introduced in Assunção et al. (`arXiv:2501.10815v1`,
Section 3, Section 5, and Algorithm 1 `\label{alg:pseudo}`):

1. Marginal Lebesgue densities `marginalDensityX` and `marginalDensityY` of $f$, with
   nonnegativity, transposition, integrability, and unit-mass lemmas under `HasBivariatePDF`.
2. Real-valued prediction rates `marginalPredRateY`, `marginalPredRateX`, and `condPredRate`
   (`\eqref{eq:SY}`, `\eqref{eq:SYX}`), and PREDEP coefficients `predep` and `predepSwap`.
3. Extended-real (`ℝ≥0∞`) prediction rates `marginalPredRateYENN`, `condPredRateENN`, and
   `predepENN`, supporting unconditional bounds and infinite-rate regimes, plus `ENNReal.ofReal`
   coercion bridges.
4. Empirical binned bootstrap KDE estimator (`pairwiseDiff`, `empiricalMarginalRate`,
   `binSampleFilter`, `empiricalBinWeight`, `empiricalCondRate`, and `empiricalPredep`) from
   Section 5 and Algorithm 1, with nonnegativity and bin-weight partition-of-unity lemmas.

All definitions are verified under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2501.10815v1`):
  - Section 3 (`\label{sec:new-measure}`, `\eqref{eq:SY}`, `\eqref{eq:SYX}`, `\eqref{eq:alpha}`):
    marginal densities, real and `ℝ≥0∞` prediction rates, `predep`, `predepSwap`.
  - Section 5 and Appendix Section B (`\label{alg:pseudo}`): empirical bootstrap KDE estimator.
-/

public section

namespace Papers.arxiv_2501_10815

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

section MarginalDensities

/-- First marginal density $f_X(x) = \int_{\mathbb{R}} f(x, y)\,dy$ obtained from a bivariate
density $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def marginalDensityX (f : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, f x y

/-- Function-level unfolding of `marginalDensityX`. -/
lemma marginalDensityX_def (f : ℝ → ℝ → ℝ) : marginalDensityX f = fun x ↦ ∫ y, f x y := by rfl

/-- Pointwise evaluation of `marginalDensityX`. -/
@[simp, grind =]
lemma marginalDensityX_apply (f : ℝ → ℝ → ℝ) (x : ℝ) : marginalDensityX f x = ∫ y, f x y := by rfl

/-- Second marginal density $f_Y(y) = \int_{\mathbb{R}} f(x, y)\,dx$ obtained from a bivariate
density $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def marginalDensityY (f : ℝ → ℝ → ℝ) (y : ℝ) : ℝ := ∫ x, f x y

/-- Function-level unfolding of `marginalDensityY`. -/
lemma marginalDensityY_def (f : ℝ → ℝ → ℝ) : marginalDensityY f = fun y ↦ ∫ x, f x y := by rfl

/-- Pointwise evaluation of `marginalDensityY`. -/
@[simp, grind =]
lemma marginalDensityY_apply (f : ℝ → ℝ → ℝ) (y : ℝ) : marginalDensityY f y = ∫ x, f x y := by rfl

/-- Pointwise nonnegativity of `marginalDensityX f` when `f` is everywhere nonnegative. -/
theorem marginalDensityX_nonneg {f : ℝ → ℝ → ℝ} (hf : ∀ x y, 0 ≤ f x y) (x : ℝ) :
    0 ≤ marginalDensityX f x := by
  rw [marginalDensityX_apply]; exact integral_nonneg (hf x)

/-- Pointwise nonnegativity of `marginalDensityY f` when `f` is everywhere nonnegative. -/
theorem marginalDensityY_nonneg {f : ℝ → ℝ → ℝ} (hf : ∀ x y, 0 ≤ f x y) (y : ℝ) :
    0 ≤ marginalDensityY f y := by
  rw [marginalDensityY_apply]; exact integral_nonneg fun x ↦ hf x y

/-- Transposing arguments turns `marginalDensityX` into `marginalDensityY`. -/
theorem marginalDensityX_swap (f : ℝ → ℝ → ℝ) (y : ℝ) :
    marginalDensityX (fun y' x' ↦ f x' y') y = marginalDensityY f y := by
  rw [marginalDensityX_apply, marginalDensityY_apply]

/-- Transposing arguments turns `marginalDensityY` into `marginalDensityX`. -/
theorem marginalDensityY_swap (f : ℝ → ℝ → ℝ) (x : ℝ) :
    marginalDensityY (fun y' x' ↦ f x' y') x = marginalDensityX f x := by
  rw [marginalDensityY_apply, marginalDensityX_apply]

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, `marginalDensityX f` is
Lebesgue integrable on $\mathbb{R}$. -/
theorem HasBivariatePDF.integrable_marginalDensityX {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) : Integrable (marginalDensityX f) volume := by
  simpa only [marginalDensityX_def] using h.integrable_marginal_fst

/-- Under `ProbabilityTheory.HasBivariatePDF` on a finite measure space, `marginalDensityY f` is
Lebesgue integrable on $\mathbb{R}$. -/
theorem HasBivariatePDF.integrable_marginalDensityY {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) : Integrable (marginalDensityY f) volume := by
  simpa only [marginalDensityY_def] using h.integrable_marginal_snd

/-- Under `ProbabilityTheory.HasBivariatePDF` on a probability space, `marginalDensityX f`
integrates to $1$. -/
theorem HasBivariatePDF.integral_marginalDensityX_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) : ∫ x, marginalDensityX f x = 1 := by
  simpa only [marginalDensityX_apply] using h.iterated_integral_eq_one

/-- Under `ProbabilityTheory.HasBivariatePDF` on a probability space, `marginalDensityY f`
integrates to $1$. -/
theorem HasBivariatePDF.integral_marginalDensityY_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) : ∫ y, marginalDensityY f y = 1 := by
  simpa only [marginalDensityY_apply] using h.swap.iterated_integral_eq_one

end MarginalDensities

section RealPredictionRates

/-- Marginal prediction rate $S_Y = \int_{\mathbb{R}} f_Y(y)^2\,dy$ (`\eqref{eq:SY}`). -/
noncomputable def marginalPredRateY (f : ℝ → ℝ → ℝ) : ℝ := ∫ y, marginalDensityY f y ^ 2

/-- Definitional unfolding of `marginalPredRateY`. -/
lemma marginalPredRateY_def (f : ℝ → ℝ → ℝ) :
    marginalPredRateY f = ∫ y, marginalDensityY f y ^ 2 := by rfl

/-- Iterated integral expansion of `marginalPredRateY`. -/
lemma marginalPredRateY_eq_integral (f : ℝ → ℝ → ℝ) :
    marginalPredRateY f = ∫ y, (∫ x, f x y) ^ 2 := by
  rw [marginalPredRateY_def]; simp only [marginalDensityY_apply]

/-- Marginal prediction rate $S_X = \int_{\mathbb{R}} f_X(x)^2\,dx$ for the first coordinate. -/
noncomputable def marginalPredRateX (f : ℝ → ℝ → ℝ) : ℝ := ∫ x, marginalDensityX f x ^ 2

/-- Definitional unfolding of `marginalPredRateX`. -/
lemma marginalPredRateX_def (f : ℝ → ℝ → ℝ) :
    marginalPredRateX f = ∫ x, marginalDensityX f x ^ 2 := by rfl

/-- Iterated integral expansion of `marginalPredRateX`. -/
lemma marginalPredRateX_eq_integral (f : ℝ → ℝ → ℝ) :
    marginalPredRateX f = ∫ x, (∫ y, f x y) ^ 2 := by
  rw [marginalPredRateX_def]; simp only [marginalDensityX_apply]

/-- Conditional prediction rate $S_{Y \mid X} = \int_{\mathbb{R}} \left(\int_{\mathbb{R}}
f_{Y \mid X}(y \mid x)^2\,dy\right) f_X(x)\,dx$ (`\eqref{eq:SYX}`). -/
noncomputable def condPredRate (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x, (∫ y, condPDF f x y ^ 2) * marginalDensityX f x

/-- Definitional unfolding of `condPredRate`. -/
lemma condPredRate_def (f : ℝ → ℝ → ℝ) :
    condPredRate f = ∫ x, (∫ y, condPDF f x y ^ 2) * marginalDensityX f x := by rfl

/-- Iterated integral expansion of `condPredRate`. -/
lemma condPredRate_eq_integral (f : ℝ → ℝ → ℝ) :
    condPredRate f = ∫ x, (∫ y, condPDF f x y ^ 2) * (∫ y, f x y) := by
  rw [condPredRate_def]; simp only [marginalDensityX_apply]

/-- Predictive dependence measure $\alpha_{Y \mid X} = (S_{Y \mid X} - S_Y) / S_{Y \mid X}$
(`\eqref{eq:alpha}`), returning $0$ when $S_{Y \mid X} = 0$. -/
noncomputable def predep (f : ℝ → ℝ → ℝ) : ℝ :=
  (condPredRate f - marginalPredRateY f) / condPredRate f

/-- Definitional unfolding of `predep`. -/
lemma predep_def (f : ℝ → ℝ → ℝ) :
    predep f = (condPredRate f - marginalPredRateY f) / condPredRate f := by rfl

/-- Integral-level expansion of `predep`. -/
lemma predep_eq_integral (f : ℝ → ℝ → ℝ) :
    predep f =
      ((∫ x, (∫ y, condPDF f x y ^ 2) * (∫ y, f x y)) - ∫ y, (∫ x, f x y) ^ 2) /
        ∫ x, (∫ y, condPDF f x y ^ 2) * (∫ y, f x y) := by
  rw [predep_def, condPredRate_eq_integral, marginalPredRateY_eq_integral]

/-- Swapped predictive dependence measure $\alpha_{X \mid Y}$ predicting $X$ from $Y$. -/
noncomputable def predepSwap (f : ℝ → ℝ → ℝ) : ℝ := predep (fun y x ↦ f x y)

/-- Definitional unfolding of `predepSwap`. -/
lemma predepSwap_def (f : ℝ → ℝ → ℝ) : predepSwap f = predep (fun y x ↦ f x y) := by rfl

/-- Integral-level expansion of `predepSwap`. -/
lemma predepSwap_eq_integral (f : ℝ → ℝ → ℝ) :
    predepSwap f =
      ((∫ y, (∫ x, condPDF (fun y' x' ↦ f x' y') y x ^ 2) * (∫ x, f x y)) -
          ∫ x, (∫ y, f x y) ^ 2) /
        ∫ y, (∫ x, condPDF (fun y' x' ↦ f x' y') y x ^ 2) * (∫ x, f x y) := by
  rw [predepSwap_def, predep_eq_integral]

/-- `marginalPredRateY f` is always nonnegative. -/
theorem marginalPredRateY_nonneg (f : ℝ → ℝ → ℝ) : 0 ≤ marginalPredRateY f := by
  rw [marginalPredRateY_def]; exact integral_nonneg fun y ↦ sq_nonneg (marginalDensityY f y)

/-- `marginalPredRateX f` is always nonnegative. -/
theorem marginalPredRateX_nonneg (f : ℝ → ℝ → ℝ) : 0 ≤ marginalPredRateX f := by
  rw [marginalPredRateX_def]; exact integral_nonneg fun x ↦ sq_nonneg (marginalDensityX f x)

/-- `condPredRate f` is nonnegative whenever `f` is everywhere nonnegative. -/
theorem condPredRate_nonneg {f : ℝ → ℝ → ℝ} (hf : ∀ x y, 0 ≤ f x y) : 0 ≤ condPredRate f := by
  rw [condPredRate_def]
  exact integral_nonneg fun x ↦
    mul_nonneg (integral_nonneg fun y ↦ sq_nonneg _) (marginalDensityX_nonneg hf x)

/-- Transposing arguments turns `marginalPredRateY` into `marginalPredRateX`. -/
theorem marginalPredRateY_swap (f : ℝ → ℝ → ℝ) :
    marginalPredRateY (fun y x ↦ f x y) = marginalPredRateX f := by
  rw [marginalPredRateY_eq_integral, marginalPredRateX_eq_integral]

/-- Transposing arguments turns `marginalPredRateX` into `marginalPredRateY`. -/
theorem marginalPredRateX_swap (f : ℝ → ℝ → ℝ) :
    marginalPredRateX (fun y x ↦ f x y) = marginalPredRateY f := by
  rw [marginalPredRateX_eq_integral, marginalPredRateY_eq_integral]

/-- Whenever `condPredRate f ≠ 0`, `predep f = 1 - marginalPredRateY f / condPredRate f`. -/
theorem predep_eq_one_sub {f : ℝ → ℝ → ℝ} (h : condPredRate f ≠ 0) :
    predep f = 1 - marginalPredRateY f / condPredRate f := by
  rw [predep_def, sub_div, div_self h]

/-- Whenever `condPredRate f = 0`, `predep f = 0`. -/
theorem predep_of_condPredRate_eq_zero {f : ℝ → ℝ → ℝ} (h : condPredRate f = 0) :
    predep f = 0 := by
  rw [predep_def, h, div_zero]

end RealPredictionRates

section ExtendedRealPredictionRates

/-- Extended-real (`ℝ≥0∞`) marginal prediction rate
$\int_{\mathbb{R}} \mathrm{ofReal}(f_Y(y))^2\,dy$. -/
noncomputable def marginalPredRateYENN (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (marginalDensityY f y) ^ 2

/-- Definitional unfolding of `marginalPredRateYENN`. -/
lemma marginalPredRateYENN_def (f : ℝ → ℝ → ℝ) :
    marginalPredRateYENN f = ∫⁻ y, ENNReal.ofReal (marginalDensityY f y) ^ 2 := by rfl

/-- Extended-real (`ℝ≥0∞`) conditional prediction rate
$\int_{\mathbb{R}} \left(\int_{\mathbb{R}} \mathrm{ofReal}(f_{Y \mid X}(y \mid x))^2\,dy\right)
\mathrm{ofReal}(f_X(x))\,dx$. -/
noncomputable def condPredRateENN (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (∫⁻ y, ENNReal.ofReal (condPDF f x y) ^ 2) * ENNReal.ofReal (marginalDensityX f x)

/-- Definitional unfolding of `condPredRateENN`. -/
lemma condPredRateENN_def (f : ℝ → ℝ → ℝ) :
    condPredRateENN f =
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (condPDF f x y) ^ 2) *
        ENNReal.ofReal (marginalDensityX f x) := by rfl

/-- Extended-real (`ℝ≥0∞`) predictive dependence measure $\alpha_{Y \mid X}$, taking value `0`
when `condPredRateENN f = 0` and `1 - marginalPredRateYENN f / condPredRateENN f` otherwise
(in particular `1` when `condPredRateENN f = ⊤`). -/
noncomputable def predepENN (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  if condPredRateENN f = 0 then 0 else 1 - marginalPredRateYENN f / condPredRateENN f

/-- Definitional unfolding of `predepENN`. -/
lemma predepENN_def (f : ℝ → ℝ → ℝ) :
    predepENN f =
      if condPredRateENN f = 0 then 0 else 1 - marginalPredRateYENN f / condPredRateENN f := by
  rfl

/-- When `f ≥ 0` and `y ↦ marginalDensityY f y ^ 2` is integrable, `marginalPredRateYENN f`
equals `ENNReal.ofReal (marginalPredRateY f)`. -/
theorem marginalPredRateYENN_eq_ofReal {f : ℝ → ℝ → ℝ} (hf : ∀ x y, 0 ≤ f x y)
    (hint : Integrable (fun y ↦ marginalDensityY f y ^ 2) volume) :
    marginalPredRateYENN f = ENNReal.ofReal (marginalPredRateY f) := by
  rw [marginalPredRateYENN_def, marginalPredRateY_def]
  have hcongr : ∀ y, ENNReal.ofReal (marginalDensityY f y) ^ 2 =
      ENNReal.ofReal (marginalDensityY f y ^ 2) :=
    fun y ↦ (ENNReal.ofReal_pow (marginalDensityY_nonneg hf y) 2).symm
  simp_rw [hcongr]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun y ↦ sq_nonneg (marginalDensityY f y))).symm

/-- When `f ≥ 0`, every fiber `y ↦ condPDF f x y ^ 2` is integrable, and the outer integrand is
integrable, `condPredRateENN f` equals `ENNReal.ofReal (condPredRate f)`. -/
theorem condPredRateENN_eq_ofReal {f : ℝ → ℝ → ℝ} (hf : ∀ x y, 0 ≤ f x y)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    condPredRateENN f = ENNReal.ofReal (condPredRate f) := by
  rw [condPredRateENN_def, condPredRate_def]
  have hcongr : ∀ x,
      (∫⁻ y, ENNReal.ofReal (condPDF f x y) ^ 2) * ENNReal.ofReal (marginalDensityX f x) =
        ENNReal.ofReal ((∫ y, condPDF f x y ^ 2) * marginalDensityX f x) := fun x ↦ by
    have hy : ∀ y, ENNReal.ofReal (condPDF f x y) ^ 2 = ENNReal.ofReal (condPDF f x y ^ 2) :=
      fun y ↦ (ENNReal.ofReal_pow (condPDF_nonneg (hf x) y) 2).symm
    simp_rw [hy]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_y x)
      (Filter.Eventually.of_forall fun y ↦ sq_nonneg (condPDF f x y)),
      ← ENNReal.ofReal_mul (integral_nonneg fun y ↦ sq_nonneg (condPDF f x y))]
  simp_rw [hcongr]
  exact (ofReal_integral_eq_lintegral_ofReal hint_x (Filter.Eventually.of_forall fun x ↦
    mul_nonneg (integral_nonneg fun y ↦ sq_nonneg _) (marginalDensityX_nonneg hf x))).symm

/-- Whenever `condPredRateENN f = 0`, `predepENN f = 0`. -/
theorem predepENN_of_condPredRateENN_eq_zero {f : ℝ → ℝ → ℝ} (h : condPredRateENN f = 0) :
    predepENN f = 0 := by
  rw [predepENN_def, ite_eq_left h]

/-- Whenever `condPredRateENN f ≠ 0`,
`predepENN f = 1 - marginalPredRateYENN f / condPredRateENN f`. -/
theorem predepENN_eq_one_sub {f : ℝ → ℝ → ℝ} (h : condPredRateENN f ≠ 0) :
    predepENN f = 1 - marginalPredRateYENN f / condPredRateENN f := by
  rw [predepENN_def, ite_eq_right h]

/-- When `condPredRateENN f = ⊤`, the extended-real `predepENN f` equals `1`. -/
theorem predepENN_eq_one_of_top {f : ℝ → ℝ → ℝ} (htop : condPredRateENN f = ⊤) :
    predepENN f = 1 := by
  rw [predepENN_eq_one_sub (by rw [htop]; exact ENNReal.top_ne_zero), htop,
    ENNReal.div_top, tsub_zero]

/-- The extended-real predictive dependence `predepENN f` is always at most `1`. -/
theorem predepENN_le_one (f : ℝ → ℝ → ℝ) : predepENN f ≤ 1 := by
  rw [predepENN_def]
  split_ifs
  · exact zero_le_one
  · exact tsub_le_self

/-- When `0 < condPredRate f` and the finite integrability hypotheses hold, `predepENN f` equals
`ENNReal.ofReal (predep f)`. -/
theorem predepENN_eq_ofReal_predep {f : ℝ → ℝ → ℝ} (hf : ∀ x y, 0 ≤ f x y)
    (hint_ym : Integrable (fun y ↦ marginalDensityY f y ^ 2) volume)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume)
    (hpos : 0 < condPredRate f) :
    predepENN f = ENNReal.ofReal (predep f) := by
  have hm_eq := marginalPredRateYENN_eq_ofReal hf hint_ym
  have hc_eq := condPredRateENN_eq_ofReal hf hint_y hint_x
  have hc_ne : condPredRateENN f ≠ 0 := by
    rw [hc_eq]; exact (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [predepENN_eq_one_sub hc_ne, hm_eq, hc_eq, predep_eq_one_sub hpos.ne',
    ← ENNReal.ofReal_div_of_pos hpos]
  nth_rw 1 [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_sub 1 (div_nonneg (marginalPredRateY_nonneg f) hpos.le)).symm

end ExtendedRealPredictionRates

section EmpiricalEstimator

/-- Pointwise sample differences $w_i = y_{1, i} - y_{2, i}$ from paired bootstrap samples
(Section 5 and Algorithm 1 `\label{alg:pseudo}`). -/
def pairwiseDiff {κ : Type*} (y₁ y₂ : κ → ℝ) (i : κ) : ℝ := y₁ i - y₂ i

/-- Function-level unfolding of `pairwiseDiff`. -/
lemma pairwiseDiff_def {κ : Type*} (y₁ y₂ : κ → ℝ) :
    pairwiseDiff y₁ y₂ = fun i ↦ y₁ i - y₂ i := by rfl

/-- Pointwise evaluation of `pairwiseDiff`. -/
@[simp, grind =]
lemma pairwiseDiff_apply {κ : Type*} (y₁ y₂ : κ → ℝ) (i : κ) :
    pairwiseDiff y₁ y₂ i = y₁ i - y₂ i := by rfl

/-- Empirical marginal prediction rate $\hat{S}_Y = \hat{f}_{K, h}(y_1 - y_2; 0)$ computed via a
Parzen–Rosenblatt KDE evaluated at $0$ on pairwise bootstrap differences. -/
noncomputable def empiricalMarginalRate {κ : Type*} [Fintype κ] (K : ℝ → ℝ) (h : ℝ)
    (y₁ y₂ : κ → ℝ) : ℝ :=
  parzenRosenblattKDE K h (pairwiseDiff y₁ y₂) 0

/-- Function-level unfolding of `empiricalMarginalRate`. -/
lemma empiricalMarginalRate_def {κ : Type*} [Fintype κ] (K : ℝ → ℝ) (h : ℝ) :
    empiricalMarginalRate (κ := κ) K h =
      fun y₁ y₂ ↦ parzenRosenblattKDE K h (pairwiseDiff y₁ y₂) 0 := by rfl

/-- Pointwise evaluation of `empiricalMarginalRate`. -/
@[simp, grind =]
lemma empiricalMarginalRate_apply {κ : Type*} [Fintype κ] (K : ℝ → ℝ) (h : ℝ)
    (y₁ y₂ : κ → ℝ) :
    empiricalMarginalRate K h y₁ y₂ = parzenRosenblattKDE K h (pairwiseDiff y₁ y₂) 0 := by rfl

/-- Indices $k \in \mathrm{Fin}\,n$ whose conditioning coordinate $x_k$ falls in the half-open
bin $[bg, ed)$. -/
noncomputable def binSampleFilter {n : ℕ} (x : Fin n → ℝ) (bg ed : ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun k ↦ bg ≤ x k ∧ x k < ed)

/-- Definitional unfolding of `binSampleFilter`. -/
lemma binSampleFilter_def {n : ℕ} (x : Fin n → ℝ) (bg ed : ℝ) :
    binSampleFilter x bg ed = by
      classical exact Finset.univ.filter (fun k ↦ bg ≤ x k ∧ x k < ed) := by rfl

/-- Membership characterization for `binSampleFilter`. -/
@[simp, grind =]
lemma mem_binSampleFilter {n : ℕ} (x : Fin n → ℝ) (bg ed : ℝ) (k : Fin n) :
    k ∈ binSampleFilter x bg ed ↔ bg ≤ x k ∧ x k < ed := by
  classical
  rw [binSampleFilter_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ k, h⟩⟩

/-- Empirical bin probability weight $p = |\{k : bg \le x_k < ed\}| / n$ for bin $[bg, ed)$. -/
noncomputable def empiricalBinWeight {n : ℕ} (x : Fin n → ℝ) (bg ed : ℝ) : ℝ :=
  ((binSampleFilter x bg ed).card : ℝ) / (n : ℝ)

/-- Function-level unfolding of `empiricalBinWeight`. -/
lemma empiricalBinWeight_def {n : ℕ} (x : Fin n → ℝ) :
    empiricalBinWeight x = fun bg ed ↦ ((binSampleFilter x bg ed).card : ℝ) / (n : ℝ) := by rfl

/-- Pointwise evaluation of `empiricalBinWeight`. -/
@[simp, grind =]
lemma empiricalBinWeight_apply {n : ℕ} (x : Fin n → ℝ) (bg ed : ℝ) :
    empiricalBinWeight x bg ed = ((binSampleFilter x bg ed).card : ℝ) / (n : ℝ) := by rfl

/-- Empirical conditional prediction rate $\hat{S}_{Y \mid X} = \sum_i p_i \,
\hat{f}_{K, h}(\mathrm{binDiffs}_i; 0)$ over bin edges `edges` and within-bin bootstrap
differences `binDiffs` (Algorithm 1 `\label{alg:pseudo}`). -/
noncomputable def empiricalCondRate {n m : ℕ} {b : Fin m → ℕ} (K : ℝ → ℝ) (h : ℝ)
    (x : Fin n → ℝ) (edges : Fin (m + 1) → ℝ) (binDiffs : (i : Fin m) → Fin (b i) → ℝ) : ℝ :=
  ∑ i : Fin m, empiricalBinWeight x (edges i.castSucc) (edges i.succ) *
    parzenRosenblattKDE K h (binDiffs i) 0

/-- Function-level unfolding of `empiricalCondRate`. -/
lemma empiricalCondRate_def {n m : ℕ} {b : Fin m → ℕ} (K : ℝ → ℝ) (h : ℝ)
    (x : Fin n → ℝ) (edges : Fin (m + 1) → ℝ) :
    empiricalCondRate (b := b) K h x edges = fun binDiffs ↦
      ∑ i : Fin m, empiricalBinWeight x (edges i.castSucc) (edges i.succ) *
        parzenRosenblattKDE K h (binDiffs i) 0 := by rfl

/-- Pointwise evaluation of `empiricalCondRate`. -/
@[simp, grind =]
lemma empiricalCondRate_apply {n m : ℕ} {b : Fin m → ℕ} (K : ℝ → ℝ) (h : ℝ)
    (x : Fin n → ℝ) (edges : Fin (m + 1) → ℝ) (binDiffs : (i : Fin m) → Fin (b i) → ℝ) :
    empiricalCondRate K h x edges binDiffs =
      ∑ i : Fin m, empiricalBinWeight x (edges i.castSucc) (edges i.succ) *
        parzenRosenblattKDE K h (binDiffs i) 0 := by rfl

/-- Empirical PREDEP estimator $\hat{\alpha}_{Y \mid X} = (\hat{S}_{Y \mid X} - \hat{S}_Y) /
\hat{S}_{Y \mid X}$ from Algorithm 1 (`\label{alg:pseudo}`). -/
noncomputable def empiricalPredep {κ : Type*} [Fintype κ] {n m : ℕ} {b : Fin m → ℕ}
    (K : ℝ → ℝ) (h : ℝ) (y₁ y₂ : κ → ℝ) (x : Fin n → ℝ) (edges : Fin (m + 1) → ℝ)
    (binDiffs : (i : Fin m) → Fin (b i) → ℝ) : ℝ :=
  (empiricalCondRate K h x edges binDiffs - empiricalMarginalRate K h y₁ y₂) /
    empiricalCondRate K h x edges binDiffs

/-- Function-level unfolding of `empiricalPredep`. -/
lemma empiricalPredep_def {κ : Type*} [Fintype κ] {n m : ℕ} {b : Fin m → ℕ}
    (K : ℝ → ℝ) (h : ℝ) (y₁ y₂ : κ → ℝ) (x : Fin n → ℝ) (edges : Fin (m + 1) → ℝ) :
    empiricalPredep (b := b) K h y₁ y₂ x edges = fun binDiffs ↦
      (empiricalCondRate K h x edges binDiffs - empiricalMarginalRate K h y₁ y₂) /
        empiricalCondRate K h x edges binDiffs := by rfl

/-- Pointwise evaluation of `empiricalPredep`. -/
@[simp, grind =]
lemma empiricalPredep_apply {κ : Type*} [Fintype κ] {n m : ℕ} {b : Fin m → ℕ}
    (K : ℝ → ℝ) (h : ℝ) (y₁ y₂ : κ → ℝ) (x : Fin n → ℝ) (edges : Fin (m + 1) → ℝ)
    (binDiffs : (i : Fin m) → Fin (b i) → ℝ) :
    empiricalPredep K h y₁ y₂ x edges binDiffs =
      (empiricalCondRate K h x edges binDiffs - empiricalMarginalRate K h y₁ y₂) /
        empiricalCondRate K h x edges binDiffs := by rfl

/-- Nonnegativity of `empiricalMarginalRate` for a probability density kernel `K` and `h > 0`. -/
theorem empiricalMarginalRate_nonneg {κ : Type*} [Fintype κ] {K : ℝ → ℝ} (hK : IsDensityKernel K)
    {h : ℝ} (hh : 0 < h) (y₁ y₂ : κ → ℝ) : 0 ≤ empiricalMarginalRate K h y₁ y₂ := by
  rw [empiricalMarginalRate_apply]; exact parzenRosenblattKDE_nonneg hK hh (pairwiseDiff y₁ y₂) 0

/-- Every empirical bin weight is nonnegative. -/
theorem empiricalBinWeight_nonneg {n : ℕ} (x : Fin n → ℝ) (bg ed : ℝ) :
    0 ≤ empiricalBinWeight x bg ed := by
  rw [empiricalBinWeight_apply]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every empirical bin weight is at most `1`. -/
theorem empiricalBinWeight_le_one {n : ℕ} (x : Fin n → ℝ) (bg ed : ℝ) :
    empiricalBinWeight x bg ed ≤ 1 := by
  rw [empiricalBinWeight_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcard : (binSampleFilter x bg ed).card ≤ n := by
      simpa using (binSampleFilter x bg ed).card_le_univ
    exact div_le_one_of_le₀ (Nat.cast_le.mpr hcard) (Nat.cast_nonneg n)

private lemma pairwiseDisjoint_binSampleFilter {n m : ℕ} (x : Fin n → ℝ)
    {edges : Fin (m + 1) → ℝ} (hedges : Monotone edges) :
    ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun i ↦ binSampleFilter x (edges i.castSucc) (edges i.succ)) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro k hki hkj
  rw [mem_binSampleFilter] at hki hkj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · linarith [hedges (Fin.succ_le_castSucc_iff.mpr hlt)]
  · linarith [hedges (Fin.succ_le_castSucc_iff.mpr hlt)]

private lemma biUnion_binSampleFilter_eq_univ {n m : ℕ} (x : Fin n → ℝ)
    {edges : Fin (m + 1) → ℝ} (hbound : ∀ k : Fin n, edges 0 ≤ x k ∧ x k < edges (Fin.last m)) :
    (Finset.univ : Finset (Fin m)).biUnion
        (fun i ↦ binSampleFilter x (edges i.castSucc) (edges i.succ)) = Finset.univ := by
  classical
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_binSampleFilter, iff_true]
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun j ↦ x k < edges j)
  have hS_ne : S.Nonempty := ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbound k).2⟩⟩
  let j : Fin (m + 1) := S.min' hS_ne
  have hj_lt : x k < edges j := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hj_ne_zero : j ≠ 0 := fun h0 ↦ by linarith [(hbound k).1, h0 ▸ hj_lt]
  have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hj_ne_zero (Fin.ext h))
  let i : Fin m := ⟨(j : ℕ) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hj_pos Nat.zero_lt_one)
    (Nat.le_of_lt_succ j.isLt)⟩
  have hi_succ : i.succ = j := Fin.ext (Nat.sub_add_cancel hj_pos)
  have hi_cast_lt : i.castSucc < j := hi_succ ▸ Fin.castSucc_lt_succ
  have hi_not_mem : i.castSucc ∉ S := fun hm ↦
    not_le_of_gt hi_cast_lt (Finset.min'_le S i.castSucc hm)
  have hi_le : edges i.castSucc ≤ x k := by
    rw [Finset.mem_filter] at hi_not_mem
    exact not_lt.mp fun hlt ↦ hi_not_mem ⟨Finset.mem_univ _, hlt⟩
  exact ⟨i, hi_le, hi_succ ▸ hj_lt⟩

/-- Partition of unity for empirical bin weights when `0 < n`, `edges` is monotone, and all
observations fall in `[edges 0, edges (Fin.last m))`. -/
theorem sum_empiricalBinWeight_eq_one {n m : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {edges : Fin (m + 1) → ℝ} (hedges : Monotone edges)
    (hbound : ∀ k : Fin n, edges 0 ≤ x k ∧ x k < edges (Fin.last m)) :
    ∑ i : Fin m, empiricalBinWeight x (edges i.castSucc) (edges i.succ) = 1 := by
  simp only [empiricalBinWeight_apply, ← Finset.sum_div]
  have hcard : ∑ i : Fin m, (binSampleFilter x (edges i.castSucc) (edges i.succ)).card = n := by
    rw [← Finset.card_biUnion (pairwiseDisjoint_binSampleFilter x hedges),
      biUnion_binSampleFilter_eq_univ x hbound, Finset.card_fin]
  have hcast : (∑ i : Fin m, ((binSampleFilter x (edges i.castSucc) (edges i.succ)).card : ℝ)) =
      n := by exact_mod_cast hcard
  rw [hcast, div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-- Nonnegativity of `empiricalCondRate` for a probability density kernel `K` and `h > 0`. -/
theorem empiricalCondRate_nonneg {n m : ℕ} {b : Fin m → ℕ} {K : ℝ → ℝ} (hK : IsDensityKernel K)
    {h : ℝ} (hh : 0 < h) (x : Fin n → ℝ) (edges : Fin (m + 1) → ℝ)
    (binDiffs : (i : Fin m) → Fin (b i) → ℝ) :
    0 ≤ empiricalCondRate K h x edges binDiffs := by
  rw [empiricalCondRate_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (empiricalBinWeight_nonneg x _ _) (parzenRosenblattKDE_nonneg hK hh (binDiffs i) 0)

/-- The empirical PREDEP estimator is always at most `1` for a probability density kernel `K`
and `h > 0`. -/
theorem empiricalPredep_le_one {κ : Type*} [Fintype κ] {n m : ℕ} {b : Fin m → ℕ}
    {K : ℝ → ℝ} (hK : IsDensityKernel K) {h : ℝ} (hh : 0 < h) (y₁ y₂ : κ → ℝ)
    (x : Fin n → ℝ) (edges : Fin (m + 1) → ℝ) (binDiffs : (i : Fin m) → Fin (b i) → ℝ) :
    empiricalPredep K h y₁ y₂ x edges binDiffs ≤ 1 := by
  rw [empiricalPredep_apply]
  rcases eq_or_lt_of_le (empiricalCondRate_nonneg hK hh x edges binDiffs) with hc0 | hcpos
  · rw [← hc0, div_zero]; exact zero_le_one
  · rw [sub_div, div_self hcpos.ne']
    exact sub_le_self 1 (div_nonneg (empiricalMarginalRate_nonneg hK hh y₁ y₂) hcpos.le)

end EmpiricalEstimator

end Papers.arxiv_2501_10815

end
