module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Zapata, "Sharp large deviation
   estimates for Gaussian extrema", arXiv:2512.18297, https://arxiv.org/abs/2512.18297. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian Extrema Normalizations, Density, and Rate Function

Core definitions and finite-sample distribution identities for the rescaled maximum order
statistic $Z_n = a_n (X_{(n)} - b_n) / \log n$ of i.i.d. standard Gaussian random variables.

## Main declarations

- `Papers.arxiv_2512_18297.normScale`, `Papers.arxiv_2512_18297.normShift`: classical Gaussian
  extreme-value normalization sequences $a_n = \sqrt{2 \log n}$ and
  $b_n = a_n - \log(\sqrt{2\pi}\,a_n) / a_n$.
- `Papers.arxiv_2512_18297.maxOrderStat`, `Papers.arxiv_2512_18297.rescaledMax`: the maximum
  order statistic $X_{(n)} = \max_{1 \le i \le n} X_i$ and the large-deviation rescaled maximum
  $Z_n = a_n (X_{(n)} - b_n) / \log n = (X_{(n)} - b_n) / (a_n / 2)$.
- `Papers.arxiv_2512_18297.thresholdShift`, `Papers.arxiv_2512_18297.rateFunction`: the
  affine threshold $t_n(x) = b_n + \frac{1}{2} a_n x$ and the large-deviation rate function
  $I(x) = x + x^2 / 4$.
- `Papers.arxiv_2512_18297.rescaledMaxCDF`, `Papers.arxiv_2512_18297.rescaledMaxPDF`,
  `Papers.arxiv_2512_18297.probReal_rescaledMax_le_eq_cdf`,
  `Papers.arxiv_2512_18297.map_rescaledMax_eq_withDensity`: cumulative distribution function
  $F_n(x) = \Phi^n(t_n(x))$ and Lebesgue density
  $f_n(x) = \frac{n a_n}{2} \Phi^{n-1}(t_n(x)) \phi(t_n(x))$ of $Z_n$.

## Source correspondence

`paper.tex` (`arXiv:2512.18297`):
- Section 1 (`eq:normalized`, lines 102–120): `normScale`, `normShift`, `maxOrderStat`,
  `rescaledMax`, `rescaledMax_eq_div_half_normScale`.
- Section 2 (`eq:distribution`, lines 203–212): `thresholdShift`, `rateFunction`,
  `rescaledMaxCDF`, `rescaledMaxPDF`, `probReal_rescaledMax_le_eq_cdf`,
  `map_rescaledMax_eq_withDensity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_18297

/-! ### Normalization sequences and rescaled maxima -/

/-- Standard Gaussian extreme-value scaling sequence $a_n = \sqrt{2 \log n}$. -/
def normScale (n : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log n)

/-- Defining formula for `normScale`. -/
theorem normScale_def (n : ℕ) : normScale n = Real.sqrt (2 * Real.log n) := by rfl

/-- `normScale n` is nonnegative for every `n`. -/
theorem normScale_nonneg (n : ℕ) : 0 ≤ normScale n :=
  Real.sqrt_nonneg _

/-- `normScale n` is strictly positive for `2 ≤ n`. -/
theorem normScale_pos {n : ℕ} (hn : 2 ≤ n) : 0 < normScale n := by
  rw [normScale_def]
  apply Real.sqrt_pos.mpr
  have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
  exact mul_pos two_pos (Real.log_pos hn1)

/-- `normScale n` is nonzero for `2 ≤ n`. -/
theorem normScale_ne_zero {n : ℕ} (hn : 2 ≤ n) : normScale n ≠ 0 :=
  (normScale_pos hn).ne'

/-- Square identity $a_n^2 = 2 \log n$ for `1 ≤ n`. -/
theorem normScale_sq {n : ℕ} (hn : 1 ≤ n) : normScale n ^ 2 = 2 * Real.log n := by
  rw [normScale_def, Real.sq_sqrt]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg two_pos.le (Real.log_nonneg hn1)

/-- Standard Gaussian extreme-value centering sequence
$b_n = a_n - \frac{\log(\sqrt{2\pi}\, a_n)}{a_n}$. -/
def normShift (n : ℕ) : ℝ :=
  normScale n - Real.log (Real.sqrt (2 * Real.pi) * normScale n) / normScale n

/-- Defining formula for `normShift`. -/
theorem normShift_def (n : ℕ) :
    normShift n =
      normScale n - Real.log (Real.sqrt (2 * Real.pi) * normScale n) / normScale n := by
  rfl

/-- Maximum order statistic $X_{(n)} = \max_{1 \le i \le n} X_i$ for $n \ge 1$. -/
def maxOrderStat {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if h : 1 ≤ n then
    (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ (fun i ↦ X i ω)
  else
    0

/-- Unfolding of `maxOrderStat` for `1 ≤ n`. -/
theorem maxOrderStat_apply {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    maxOrderStat X n ω =
      (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩ (fun i ↦ X i ω) := by
  simp [maxOrderStat, hn]

/-- Characterization of the sublevel set $\{X_{(n)} \le t\}$ for `1 ≤ n`. -/
theorem maxOrderStat_le_iff {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (t : ℝ) :
    maxOrderStat X n ω ≤ t ↔ ∀ i ∈ Finset.Icc 1 n, X i ω ≤ t := by
  rw [maxOrderStat_apply X hn ω]
  exact Finset.sup'_le_iff _ (fun i ↦ X i ω)

/-- Measurability of the maximum order statistic `maxOrderStat X n`. -/
theorem measurable_maxOrderStat {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (maxOrderStat X n) := by
  by_cases hn : 1 ≤ n
  · let H : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    have hfun : maxOrderStat X n = (Finset.Icc 1 n).sup' H X := by
      ext ω
      rw [Finset.sup'_apply]
      exact maxOrderStat_apply X hn ω
    rw [hfun]
    exact Finset.measurable_sup' _ fun i _ ↦ hX i
  · have hfun : maxOrderStat X n = fun _ ↦ (0 : ℝ) := by
      ext ω
      simp [maxOrderStat, hn]
    rw [hfun]
    exact measurable_const

/-- Large-deviation rescaled maximum $Z_n = \frac{a_n(X_{(n)} - b_n)}{\log n}$. -/
def rescaledMax {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  normScale n * (maxOrderStat X n ω - normShift n) / Real.log n

/-- Evaluation formula for `rescaledMax`. -/
theorem rescaledMax_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rescaledMax X n ω = normScale n * (maxOrderStat X n ω - normShift n) / Real.log n := by
  rfl

/-- Equivalent representation $Z_n = \frac{X_{(n)} - b_n}{a_n / 2}$ for `2 ≤ n`. -/
theorem rescaledMax_eq_div_half_normScale {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) :
    rescaledMax X n ω = (maxOrderStat X n ω - normShift n) / (normScale n / 2) := by
  have ha : normScale n ≠ 0 := normScale_ne_zero hn
  have hlog : Real.log n ≠ 0 := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
    exact (Real.log_pos hn1).ne'
  have hsq : normScale n ^ 2 = 2 * Real.log n := normScale_sq (le_trans (by decide : 1 ≤ 2) hn)
  rw [rescaledMax_apply]
  field_simp [ha, hlog]
  calc
    normScale n ^ 2 * (maxOrderStat X n ω - normShift n)
      = (2 * Real.log n) * (maxOrderStat X n ω - normShift n) := by rw [hsq]
    _ = (maxOrderStat X n ω - normShift n) * Real.log n * 2 := by ring

/-- Measurability of the rescaled maximum `rescaledMax X n`. -/
theorem measurable_rescaledMax {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (rescaledMax X n) :=
  ((measurable_const.mul ((measurable_maxOrderStat hX n).sub measurable_const)).div
    measurable_const)

/-! ### Threshold shift, rate function, CDF, and density -/

/-- Threshold shift $t_n(x) = b_n + \frac{1}{2} a_n x$. -/
def thresholdShift (n : ℕ) (x : ℝ) : ℝ :=
  normShift n + (1 / 2) * normScale n * x

/-- Defining formula for `thresholdShift`. -/
theorem thresholdShift_def (n : ℕ) (x : ℝ) :
    thresholdShift n x = normShift n + (1 / 2) * normScale n * x := by
  rfl

/-- At `x = 0`, `thresholdShift n 0 = normShift n`. -/
@[simp, grind =]
theorem thresholdShift_zero (n : ℕ) : thresholdShift n 0 = normShift n := by
  simp [thresholdShift_def]

/-- Monotonicity of `thresholdShift n`. -/
theorem thresholdShift_mono (n : ℕ) : Monotone (thresholdShift n) := by
  intro x y hxy
  rw [thresholdShift_def, thresholdShift_def]
  have ha : 0 ≤ (1 / 2) * normScale n := by linarith [normScale_nonneg n]
  nlinarith

/-- Equivalence $\{Z_n \le x\} \iff \{X_{(n)} \le t_n(x)\}$ for `2 ≤ n`. -/
theorem rescaledMax_le_iff_maxOrderStat_le {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) (x : ℝ) :
    rescaledMax X n ω ≤ x ↔ maxOrderStat X n ω ≤ thresholdShift n x := by
  rw [rescaledMax_eq_div_half_normScale X hn ω, thresholdShift_def]
  have hhalf : 0 < normScale n / 2 := half_pos (normScale_pos hn)
  rw [div_le_iff₀ hhalf]
  constructor <;> intro h <;> linarith

/-- Large-deviation rate function $I(x) = x + \frac{x^2}{4}$ on $[0, \infty)$. -/
def rateFunction (x : ℝ) : ℝ :=
  x + x ^ 2 / 4

/-- Defining formula for `rateFunction`. -/
theorem rateFunction_def (x : ℝ) : rateFunction x = x + x ^ 2 / 4 := by rfl

/-- `rateFunction 0 = 0`. -/
@[simp, grind =]
theorem rateFunction_zero : rateFunction 0 = 0 := by
  simp [rateFunction_def]

/-- Nonnegativity of `rateFunction` on $[0, \infty)$. -/
theorem rateFunction_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rateFunction x := by
  rw [rateFunction_def]
  positivity

/-- Strict positivity of `rateFunction` on $(0, \infty)$. -/
theorem rateFunction_pos {x : ℝ} (hx : 0 < x) : 0 < rateFunction x := by
  rw [rateFunction_def]
  positivity

/-- Strict monotonicity of `rateFunction` on $[0, \infty)$. -/
theorem rateFunction_strictMonoOn : StrictMonoOn rateFunction (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [rateFunction_def, rateFunction_def]
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  nlinarith

/-- `rateFunction` tends to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_rateFunction_atTop : Tendsto rateFunction atTop atTop := by
  have h : (fun x : ℝ ↦ x) ≤ᶠ[atTop] rateFunction := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    rw [rateFunction_def]
    linarith [sq_nonneg x]
  exact tendsto_atTop_mono' atTop h tendsto_id

/-- Cumulative distribution function $F_n(x) = \Phi^n(t_n(x))$ of $Z_n$. -/
def rescaledMaxCDF (n : ℕ) (x : ℝ) : ℝ :=
  (cdf (gaussianReal 0 1) (thresholdShift n x)) ^ n

/-- Defining formula for `rescaledMaxCDF`. -/
theorem rescaledMaxCDF_def (n : ℕ) (x : ℝ) :
    rescaledMaxCDF n x = (cdf (gaussianReal 0 1) (thresholdShift n x)) ^ n := by
  rfl

/-- Strict positivity of `rescaledMaxCDF n x`. -/
theorem rescaledMaxCDF_pos (n : ℕ) (x : ℝ) : 0 < rescaledMaxCDF n x := by
  rw [rescaledMaxCDF_def]
  exact pow_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _) n

/-- Strict upper bound `rescaledMaxCDF n x < 1` for `1 ≤ n`. -/
theorem rescaledMaxCDF_lt_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : rescaledMaxCDF n x < 1 := by
  rw [rescaledMaxCDF_def]
  exact pow_lt_one₀ (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le
    (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _) (by omega)

/-- Monotonicity of `rescaledMaxCDF n`. -/
theorem rescaledMaxCDF_mono (n : ℕ) : Monotone (rescaledMaxCDF n) := by
  intro x y hxy
  rw [rescaledMaxCDF_def, rescaledMaxCDF_def]
  have hmono : cdf (gaussianReal 0 1) (thresholdShift n x) ≤
      cdf (gaussianReal 0 1) (thresholdShift n y) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (thresholdShift_mono n hxy)
  exact pow_le_pow_left₀ (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le hmono n

/-- `rescaledMaxCDF n x` tends to `1` as $x \to +\infty$ for `2 ≤ n`. -/
theorem tendsto_rescaledMaxCDF_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (rescaledMaxCDF n) atTop (𝓝 1) := by
  have ht : Tendsto (thresholdShift n) atTop atTop := by
    have hc : 0 < (1 / 2) * normScale n := by linarith [normScale_pos hn]
    have hmul : Tendsto (fun x : ℝ ↦ (1 / 2) * normScale n * x) atTop atTop :=
      Tendsto.const_mul_atTop hc tendsto_id
    change Tendsto (fun x : ℝ ↦ normShift n + (1 / 2) * normScale n * x) atTop atTop
    exact tendsto_atTop_add_const_left atTop (normShift n) hmul
  have hcdf : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (thresholdShift n x)) atTop (𝓝 1) := by
    have hQ := ProbabilityTheory.tendsto_gaussianQ_atTop.comp ht
    have h1 : Tendsto (fun x ↦ 1 - ProbabilityTheory.gaussianQ (thresholdShift n x))
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hQ
    simpa [ProbabilityTheory.gaussianQ_eq_one_sub_cdf] using h1
  change Tendsto (fun x ↦ (cdf (gaussianReal 0 1) (thresholdShift n x)) ^ n) atTop (𝓝 1)
  simpa only [one_pow] using hcdf.pow n

/-- `rescaledMaxCDF n x` tends to `0` as $x \to -\infty$ for `2 ≤ n`. -/
theorem tendsto_rescaledMaxCDF_atBot {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (rescaledMaxCDF n) atBot (𝓝 0) := by
  have ht : Tendsto (thresholdShift n) atBot atBot := by
    have hc : 0 < (1 / 2) * normScale n := by linarith [normScale_pos hn]
    have hmul : Tendsto (fun x : ℝ ↦ (1 / 2) * normScale n * x) atBot atBot :=
      Tendsto.const_mul_atBot hc tendsto_id
    change Tendsto (fun x : ℝ ↦ normShift n + (1 / 2) * normScale n * x) atBot atBot
    exact tendsto_atBot_add_const_left atBot (normShift n) hmul
  have hcdf : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (thresholdShift n x)) atBot (𝓝 0) := by
    have hQ := ProbabilityTheory.tendsto_gaussianQ_atBot.comp ht
    have h1 : Tendsto (fun x ↦ 1 - ProbabilityTheory.gaussianQ (thresholdShift n x))
        atBot (𝓝 (1 - 1)) := tendsto_const_nhds.sub hQ
    simpa [ProbabilityTheory.gaussianQ_eq_one_sub_cdf] using h1
  have hn0 : n ≠ 0 := by omega
  change Tendsto (fun x ↦ (cdf (gaussianReal 0 1) (thresholdShift n x)) ^ n) atBot (𝓝 0)
  simpa only [zero_pow hn0] using hcdf.pow n

/-- Lebesgue density $f_n(x) = \frac{n a_n}{2} \Phi^{n-1}(t_n(x)) \phi(t_n(x))$ of $Z_n$. -/
def rescaledMaxPDF (n : ℕ) (x : ℝ) : ℝ :=
  (n * normScale n / 2) * (cdf (gaussianReal 0 1) (thresholdShift n x)) ^ (n - 1) *
    gaussianPDFReal 0 1 (thresholdShift n x)

/-- Defining formula for `rescaledMaxPDF`. -/
theorem rescaledMaxPDF_def (n : ℕ) (x : ℝ) :
    rescaledMaxPDF n x =
      (n * normScale n / 2) * (cdf (gaussianReal 0 1) (thresholdShift n x)) ^ (n - 1) *
        gaussianPDFReal 0 1 (thresholdShift n x) := by
  rfl

/-- Strict positivity of `rescaledMaxPDF n x` for `2 ≤ n`. -/
theorem rescaledMaxPDF_pos {n : ℕ} (hn : 2 ≤ n) (x : ℝ) : 0 < rescaledMaxPDF n x := by
  rw [rescaledMaxPDF_def]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
  have hc : 0 < (n : ℝ) * normScale n / 2 := by positivity [normScale_pos hn]
  have hcdf : 0 < (cdf (gaussianReal 0 1) (thresholdShift n x)) ^ (n - 1) :=
    pow_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _) _
  have hpdf : 0 < gaussianPDFReal 0 1 (thresholdShift n x) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  positivity

/-- Continuity of `rescaledMaxPDF n`. -/
theorem continuous_rescaledMaxPDF (n : ℕ) : Continuous (rescaledMaxPDF n) := by
  have ht : Continuous (thresholdShift n) := by
    unfold thresholdShift
    fun_prop
  have hcdf : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).continuous
  have hpdf : Continuous (gaussianPDFReal 0 1) :=
    (TauCeti.Probability.contDiff_gaussianPDFReal (n := 1) 0 1).continuous
  unfold rescaledMaxPDF
  fun_prop

/-- Derivative relation $F_n'(x) = f_n(x)$ for every $n \in \mathbb{N}$. -/
theorem hasDerivAt_rescaledMaxCDF (n : ℕ) (x : ℝ) :
    HasDerivAt (rescaledMaxCDF n) (rescaledMaxPDF n x) x := by
  have hmul : HasDerivAt (fun y : ℝ ↦ (1 / 2) * normScale n * y) ((1 / 2) * normScale n) x := by
    simpa using (hasDerivAt_id x).const_mul ((1 / 2) * normScale n)
  have ht : HasDerivAt (thresholdShift n) ((1 / 2) * normScale n) x := by
    change HasDerivAt (fun y : ℝ ↦ normShift n + (1 / 2) * normScale n * y)
      ((1 / 2) * normScale n) x
    exact hmul.const_add (normShift n)
  have hcdf : HasDerivAt (cdf (gaussianReal 0 1))
      (gaussianPDFReal 0 1 (thresholdShift n x)) (thresholdShift n x) :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (thresholdShift n x)
  have hcomp : HasDerivAt (fun y ↦ cdf (gaussianReal 0 1) (thresholdShift n y))
      (gaussianPDFReal 0 1 (thresholdShift n x) * ((1 / 2) * normScale n)) x :=
    hcdf.comp x ht
  have hpow : HasDerivAt (rescaledMaxCDF n)
      (n * (cdf (gaussianReal 0 1) (thresholdShift n x)) ^ (n - 1) *
        (gaussianPDFReal 0 1 (thresholdShift n x) * ((1 / 2) * normScale n))) x :=
    hcomp.pow n
  convert hpow using 1
  rw [rescaledMaxPDF_def]
  ring

/-! ### Finite-sample distribution and density identities -/

/-- Cumulative distribution function of $X_{(n)}$ for i.i.d. standard Gaussian variables:
$\mathbb{P}(X_{(n)} \le t) = \Phi(t)^n$ for `1 ≤ n`. -/
theorem probReal_maxOrderStat_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hX_indep : iIndepFun X P)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    P.real {ω | maxOrderStat X n ω ≤ t} = (cdf (gaussianReal 0 1) t) ^ n := by
  have hset : {ω | maxOrderStat X n ω ≤ t} = ⋂ i ∈ Finset.Icc 1 n, X i ⁻¹' Set.Iic t := by
    ext ω
    simp [maxOrderStat_le_iff X hn ω t]
  have hindep := hX_indep.measure_inter_preimage_eq_mul (Finset.Icc 1 n)
    (sets := fun _ ↦ Set.Iic t) (fun i _ ↦ measurableSet_Iic)
  have hmeas_eq : P {ω | maxOrderStat X n ω ≤ t} =
      ∏ i ∈ Finset.Icc 1 n, P (X i ⁻¹' Set.Iic t) := by
    rw [hset, hindep]
  have hreal : P.real {ω | maxOrderStat X n ω ≤ t} =
      ∏ i ∈ Finset.Icc 1 n, P.real (X i ⁻¹' Set.Iic t) := by
    simp only [Measure.real, hmeas_eq, ENNReal.toReal_prod]
  rw [hreal]
  have hterm : ∀ i ∈ Finset.Icc 1 n, P.real (X i ⁻¹' Set.Iic t) = cdf (gaussianReal 0 1) t := by
    intro i _
    have hmap : P.real (X i ⁻¹' Set.Iic t) = (P.map (X i)).real (Set.Iic t) := by
      rw [Measure.real, Measure.real, Measure.map_apply (hX_meas i) measurableSet_Iic]
    rw [hmap, (hX_law i).map_eq, cdf_eq_real]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc]
  have hcard : n + 1 - 1 = n := by omega
  rw [hcard]

/-- Cumulative distribution function of $Z_n$ for `2 ≤ n`:
$\mathbb{P}(Z_n \le x) = F_n(x) = \Phi^n(t_n(x))$. -/
theorem probReal_rescaledMax_le_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hX_indep : iIndepFun X P)
    {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    P.real {ω | rescaledMax X n ω ≤ x} = rescaledMaxCDF n x := by
  have hset : {ω | rescaledMax X n ω ≤ x} = {ω | maxOrderStat X n ω ≤ thresholdShift n x} := by
    ext ω
    exact rescaledMax_le_iff_maxOrderStat_le X hn ω x
  rw [hset, probReal_maxOrderStat_le hX_meas hX_law hX_indep (le_trans (by decide : 1 ≤ 2) hn),
    rescaledMaxCDF_def]

/-- Upper tail probability of $Z_n$ for `2 ≤ n`:
$\mathbb{P}(Z_n > x) = 1 - F_n(x)$. -/
theorem probReal_rescaledMax_gt_eq_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hX_indep : iIndepFun X P)
    {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    P.real {ω | x < rescaledMax X n ω} = 1 - rescaledMaxCDF n x := by
  have hmeas : MeasurableSet {ω | rescaledMax X n ω ≤ x} :=
    (measurable_rescaledMax hX_meas n) measurableSet_Iic
  have hcomp : {ω | x < rescaledMax X n ω} = {ω | rescaledMax X n ω ≤ x}ᶜ := by
    ext ω
    simp
  rw [hcomp, Measure.real, MeasureTheory.measure_compl hmeas (measure_ne_top P _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  exact congrArg (1 - ·) (probReal_rescaledMax_le_eq_cdf hX_meas hX_law hX_indep hn x)

private lemma integrableOn_Iic_rescaledMaxPDF {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    IntegrableOn (rescaledMaxPDF n) (Set.Iic a) volume := by
  let g : ℝ → ℝ := fun y ↦ -rescaledMaxCDF n (-y)
  let g' : ℝ → ℝ := fun y ↦ rescaledMaxPDF n (-y)
  have hderiv : ∀ y ∈ Set.Ici (-a), HasDerivAt g (g' y) y := by
    intro y _
    have h1 := (hasDerivAt_rescaledMaxCDF n (-y)).comp y (hasDerivAt_neg y)
    exact h1.neg.congr_deriv (by ring)
  have hnonneg : ∀ y ∈ Set.Ioi (-a), 0 ≤ g' y := fun y _ ↦ (rescaledMaxPDF_pos hn (-y)).le
  have htend : Tendsto g atTop (𝓝 0) := by
    have h := (tendsto_rescaledMaxCDF_atBot hn).comp tendsto_neg_atTop_atBot
    simpa [g] using h.neg
  have hint_oi : IntegrableOn g' (Set.Ioi (-a)) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have hcomp : IntegrableOn (fun x ↦ g' (-x)) (Set.Iio a) volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Set.Ioi (-a) = Set.Iio a := by
      ext x
      simp
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_oi
  have hsimp : IntegrableOn (rescaledMaxPDF n) (Set.Iio a) volume := by
    simpa [g'] using hcomp
  exact hsimp.congr_set_ae Iio_ae_eq_Iic.symm

private lemma integrable_rescaledMaxPDF {n : ℕ} (hn : 2 ≤ n) :
    Integrable (rescaledMaxPDF n) volume := by
  have h1 : IntegrableOn (rescaledMaxPDF n) (Set.Iic 0) volume :=
    integrableOn_Iic_rescaledMaxPDF hn 0
  have h2 : IntegrableOn (rescaledMaxPDF n) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ ↦ hasDerivAt_rescaledMaxCDF n x)
      (fun x _ ↦ (rescaledMaxPDF_pos hn x).le)
      (tendsto_rescaledMaxCDF_atTop hn)
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

/-- For `2 ≤ n`, the law of $Z_n$ has Lebesgue density $f_n$:
`P.map (rescaledMax X n) = volume.withDensity (fun x ↦ ENNReal.ofReal (rescaledMaxPDF n x))`. -/
theorem map_rescaledMax_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hX_indep : iIndepFun X P)
    {n : ℕ} (hn : 2 ≤ n) :
    P.map (rescaledMax X n) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (rescaledMaxPDF n x)) := by
  have hZ_meas : Measurable (rescaledMax X n) := measurable_rescaledMax hX_meas n
  have hnonneg : ∀ x, 0 ≤ rescaledMaxPDF n x := fun x ↦ (rescaledMaxPDF_pos hn x).le
  have hderiv : ∀ x, HasDerivAt (rescaledMaxCDF n) (rescaledMaxPDF n x) x :=
    hasDerivAt_rescaledMaxCDF n
  have hbot := tendsto_rescaledMaxCDF_atBot hn
  have htop := tendsto_rescaledMaxCDF_atTop hn
  have hint_all : Integrable (rescaledMaxPDF n) volume := integrable_rescaledMaxPDF hn
  have hint_val : ∫ x, rescaledMaxPDF n x = 1 := by
    have h := integral_of_hasDerivAt_of_tendsto hderiv hint_all hbot htop
    simpa using h
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (rescaledMaxPDF n x))
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_all (ae_of_all _ hnonneg), hint_val,
      ENNReal.ofReal_one]
  have hμ_prob : IsProbabilityMeasure (P.map (rescaledMax X n)) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr ‹_›
  refine Measure.ext_of_Iic (P.map (rescaledMax X n)) ν fun x ↦ ?_
  have hint_Iic : ∫ u in Set.Iic x, rescaledMaxPDF n u = rescaledMaxCDF n x := by
    have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (fun y _ ↦ hderiv y)
      hint_all.integrableOn hbot
    simpa using h
  have hν_Iic : ν (Set.Iic x) = ENNReal.ofReal (rescaledMaxCDF n x) := by
    rw [withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hint_all.integrableOn (ae_of_all _ hnonneg), hint_Iic]
  have hμ_Iic : (P.map (rescaledMax X n)) (Set.Iic x) = ENNReal.ofReal (rescaledMaxCDF n x) := by
    rw [Measure.map_apply hZ_meas measurableSet_Iic,
      ← probReal_rescaledMax_le_eq_cdf hX_meas hX_law hX_indep hn x,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rfl
  rw [hμ_Iic, hν_Iic]

/-- Probability representation $\mathbb{P}(Z_n \in B) = \int_B f_n(x)\,dx$ for every Borel set
`B` and `2 ≤ n`. -/
theorem probReal_rescaledMax_mem_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hX_indep : iIndepFun X P)
    {n : ℕ} (hn : 2 ≤ n) {B : Set ℝ} (hB : MeasurableSet B) :
    P.real (rescaledMax X n ⁻¹' B) = ∫ x in B, rescaledMaxPDF n x := by
  have hZ_meas : Measurable (rescaledMax X n) := measurable_rescaledMax hX_meas n
  have hnonneg : ∀ x, 0 ≤ rescaledMaxPDF n x := fun x ↦ (rescaledMaxPDF_pos hn x).le
  have hint_all : Integrable (rescaledMaxPDF n) volume := integrable_rescaledMaxPDF hn
  rw [Measure.real, ← Measure.map_apply hZ_meas hB, map_rescaledMax_eq_withDensity hX_meas hX_law
    hX_indep hn, withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal hint_all.integrableOn (ae_of_all _ hnonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hB fun x _ ↦ hnonneg x)]

end Papers.arxiv_2512_18297
