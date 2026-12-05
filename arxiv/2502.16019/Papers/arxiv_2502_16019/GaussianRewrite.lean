module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter M. Koolen, Muriel Felipe
   Pérez-Ortiz, Tyron Lardy, "A Generalisation of Ville's Inequality to Monotonic Lower Bounds
   and Thresholds", arXiv:2502.16019, https://arxiv.org/abs/2502.16019. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2502_16019.ErfPotential

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.ConditionalExpectation

/-!
# Gaussian Mixture Process Rewrite

This module formalizes the improper Gaussian mixture supermartingale, its closed-form
error-function potential representation via Feynman's differentiation-under-the-integral-sign trick,
the prior scaling identity, and the supermartingale and martingale properties for conditionally
sub-Gaussian and independent standard normal sequences under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_16019.gaussianMixtureIntegrand`,
  `Papers.arxiv_2502_16019.gaussianMixtureAux`,
  `Papers.arxiv_2502_16019.gaussianMixtureKernel`, and
  `Papers.arxiv_2502_16019.gaussianMixtureProcess`: the improper Gaussian mixture integral and
  process, with Bochner integrability, parametric derivative `hasDerivAt_gaussianMixtureAux`,
  limit at infinity `tendsto_gaussianMixtureAux_atTop`, closed-form rewrite
  `gaussianMixtureKernel_eq`, and lower bound `gaussianMixtureKernel_ge`.
* `Papers.arxiv_2502_16019.scaledGaussianMixtureKernel` and
  `Papers.arxiv_2502_16019.scaledGaussianMixtureProcess`: the `κ`-scaled improper Gaussian prior
  variant and its scaling laws.
* `Papers.arxiv_2502_16019.supermartingale_gaussianMixtureProcess_of_condExp_le`,
  `Papers.arxiv_2502_16019.supermartingale_gaussianMixtureProcess_of_iIndepFun`, and
  `Papers.arxiv_2502_16019.martingale_gaussianMixtureProcess_of_gaussianReal`: the
  supermartingale and martingale properties of the improper Gaussian mixture process.

## Source correspondence

* Section 4, Equation `\label{eq:gaussian_martingale}`: `gaussianMixtureKernel`,
  `gaussianMixtureProcess`, `supermartingale_gaussianMixtureProcess_of_condExp_le`,
  `supermartingale_gaussianMixtureProcess_of_iIndepFun`, and
  `martingale_gaussianMixtureProcess_of_gaussianReal`.
* Appendix B, prior-scaling remark following Lemma `\label{lem:explicit_lil}`:
  `scaledGaussianMixtureKernel`, `scaledGaussianMixtureProcess`, `scaledGaussianMixtureKernel_eq`,
  and `scaledGaussianMixture_abs_bound_of_unit_bound`.
* Appendix B, Lemma `\label{lem:gaussian_rewrite}` and Equation `\label{eq:vderiv}`:
  `gaussianMixtureAux`, `hasDerivAt_gaussianMixtureAux`, `tendsto_gaussianMixtureAux_atTop`,
  `gaussianMixtureAux_eq`, `gaussianMixtureKernel_eq`, `gaussianMixtureKernel_ge`,
  `gaussianMixtureProcess_eq`, and `gaussianMixtureProcess_ge`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2502_16019

/-! ### Improper Gaussian mixture definitions -/

/-- The integrand `(exp(η s - a η^2 / 2) - 1) * exp(-η^2 x^2 / 2) / |η|` of the improper Gaussian
mixture integral with auxiliary prior-scale parameter `x`. -/
def gaussianMixtureIntegrand (s a x η : ℝ) : ℝ :=
  (Real.exp (η * s - a * η ^ 2 / 2) - 1) * Real.exp (-η ^ 2 * x ^ 2 / 2) / |η|

/-- Defining formula for `gaussianMixtureIntegrand`. -/
theorem gaussianMixtureIntegrand_def (s a x η : ℝ) :
    gaussianMixtureIntegrand s a x η =
      (Real.exp (η * s - a * η ^ 2 / 2) - 1) * Real.exp (-η ^ 2 * x ^ 2 / 2) / |η| := by
  rfl

/-- At `η = 0`, `gaussianMixtureIntegrand` takes the totalized value `0`. -/
@[simp]
theorem gaussianMixtureIntegrand_zero (s a x : ℝ) : gaussianMixtureIntegrand s a x 0 = 0 := by
  simp [gaussianMixtureIntegrand_def]

/-- Joint Borel measurability of `(s, η) ↦ gaussianMixtureIntegrand s a x η`. -/
private theorem measurable_pair_gaussianMixtureIntegrand (a x : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ gaussianMixtureIntegrand q.1 a x q.2) := by
  unfold gaussianMixtureIntegrand
  have hnum : Measurable (fun q : ℝ × ℝ ↦
      (Real.exp (q.2 * q.1 - a * q.2 ^ 2 / 2) - 1) * Real.exp (-q.2 ^ 2 * x ^ 2 / 2)) :=
    ((((measurable_snd.mul measurable_fst).sub
      ((measurable_const.mul (measurable_snd.pow_const 2)).div_const 2)).exp.sub
      measurable_const).mul
      ((((measurable_snd.pow_const 2).neg.mul measurable_const).div_const 2).exp))
  exact hnum.div (continuous_abs.measurable.comp measurable_snd)

/-- Measurability of `gaussianMixtureIntegrand s a x` in the integration variable `η`. -/
@[fun_prop]
theorem measurable_gaussianMixtureIntegrand (s a x : ℝ) :
    Measurable (gaussianMixtureIntegrand s a x) :=
  (measurable_pair_gaussianMixtureIntegrand a x).comp (measurable_const.prodMk measurable_id)

/-- Auxiliary parametric integral
`v(x) = (1 / √(2π)) * ∫ η, (exp(η s - a η^2 / 2) - 1) * exp(-η^2 x^2 / 2) / |η|` used in Feynman's
differentiation-under-the-integral-sign rewrite. -/
def gaussianMixtureAux (s a x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) *
    ∫ η : ℝ, (Real.exp (η * s - a * η ^ 2 / 2) - 1) * Real.exp (-η ^ 2 * x ^ 2 / 2) / |η|

/-- Defining formula for `gaussianMixtureAux`. -/
theorem gaussianMixtureAux_def (s a x : ℝ) :
    gaussianMixtureAux s a x =
      (1 / Real.sqrt (2 * Real.pi)) *
        ∫ η : ℝ, (Real.exp (η * s - a * η ^ 2 / 2) - 1) * Real.exp (-η ^ 2 * x ^ 2 / 2) / |η| := by
  rfl

/-- Deterministic improper Gaussian mixture kernel
`(1 / √(2π)) * ∫ η, (exp(η s - η^2 n / 2) - 1) * exp(-η^2 / 2) / |η|`. -/
def gaussianMixtureKernel (s : ℝ) (n : ℕ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) *
    ∫ η : ℝ, (Real.exp (η * s - η ^ 2 * (n : ℝ) / 2) - 1) * Real.exp (-η ^ 2 / 2) / |η|

/-- Defining formula for `gaussianMixtureKernel`. -/
theorem gaussianMixtureKernel_def (s : ℝ) (n : ℕ) :
    gaussianMixtureKernel s n =
      (1 / Real.sqrt (2 * Real.pi)) *
        ∫ η : ℝ, (Real.exp (η * s - η ^ 2 * (n : ℝ) / 2) - 1) * Real.exp (-η ^ 2 / 2) / |η| := by
  rfl

/-- `gaussianMixtureKernel s n` is `gaussianMixtureAux s n 1`. -/
theorem gaussianMixtureKernel_eq_aux (s : ℝ) (n : ℕ) :
    gaussianMixtureKernel s n = gaussianMixtureAux s (n : ℝ) 1 := by
  rw [gaussianMixtureKernel_def, gaussianMixtureAux_def]; congr 2; ext η; ring_nf

/-- At `s = 0` and `n = 0`, the improper Gaussian mixture kernel vanishes. -/
@[simp, grind =]
theorem gaussianMixtureKernel_zero : gaussianMixtureKernel 0 0 = 0 := by
  simp [gaussianMixtureKernel_def]

/-- The improper Gaussian mixture process `M_n(ω) = gaussianMixtureKernel (S_n(ω)) n`. -/
def gaussianMixtureProcess {Ω : Type*} (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  gaussianMixtureKernel (S n ω) n

/-- Defining formula for `gaussianMixtureProcess`. -/
theorem gaussianMixtureProcess_def {Ω : Type*} (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gaussianMixtureProcess S n ω = gaussianMixtureKernel (S n ω) n := by
  rfl

/-- At `n = 0`, the Gaussian mixture process of `centeredPartialSum X μ` is identically `0`. -/
@[simp, grind =]
theorem gaussianMixtureProcess_centeredPartialSum_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ)
    (ω : Ω) :
    gaussianMixtureProcess (centeredPartialSum X μ) 0 ω = 0 := by
  simp [gaussianMixtureProcess_def]

/-! ### Elementary Gaussian-tail and singularity bounds -/

/-- Elementary global bound `|exp u - 1| ≤ |u| * exp |u|` valid for all `u : ℝ`. -/
private theorem abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rw [abs_le]
  constructor
  · have := Real.add_one_le_exp u
    have := Real.one_le_exp (abs_nonneg u)
    nlinarith [abs_nonneg u, neg_abs_le u]
  · have h1 : (-u + 1) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_nonneg u)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]; linarith
    · have : u * Real.exp u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu.le (Real.exp_nonneg u)
      linarith [show (0 : ℝ) ≤ |u| * Real.exp |u| by positivity]

/-- Elementary global bound `|u| ≤ exp u + exp (-u)`. -/
private theorem abs_le_exp_add_exp_neg (u : ℝ) : |u| ≤ Real.exp u + Real.exp (-u) := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.add_one_le_exp u, Real.exp_pos (-u)]
  · rw [abs_of_neg hu]; linarith [Real.add_one_le_exp (-u), Real.exp_pos u]

/-- Global bound `|exp(η * s - a * η^2 / 2) - 1| ≤ exp(-a * η^2 / 2) * exp(η * s) + 1`. -/
private theorem abs_exp_sub_sq_sub_one_le (s a η : ℝ) :
    |Real.exp (η * s - a * η ^ 2 / 2) - 1| ≤
      Real.exp (-a * η ^ 2 / 2) * Real.exp (η * s) + 1 := by
  calc |Real.exp (η * s - a * η ^ 2 / 2) - 1|
    _ ≤ |Real.exp (η * s - a * η ^ 2 / 2)| + |1| := abs_sub _ _
    _ = Real.exp (-a * η ^ 2 / 2) * Real.exp (η * s) + 1 := by
        rw [abs_of_pos (Real.exp_pos _), abs_one, ← Real.exp_add]; congr 2; ring

/-- Every shifted Gaussian `η ↦ exp (b * η - c * η ^ 2)` with `0 < c` is integrable on `ℝ`. -/
private theorem integrable_exp_linear_sub_sq {c : ℝ} (hc : 0 < c) (b : ℝ) :
    Integrable (fun η : ℝ ↦ Real.exp (b * η - c * η ^ 2)) := by
  have hshift := ((integrable_exp_neg_mul_sq hc).comp_sub_right (b / (2 * c))).const_mul
    (Real.exp (b ^ 2 / (4 * c)))
  refine hshift.congr (ae_of_all _ fun η ↦ ?_)
  dsimp only; rw [← Real.exp_add]; congr 1; field_simp [hc.ne']; ring

/-- Integrability of `η ↦ |η| * exp(η * s - c * η^2 / 2)` for `0 < c`. -/
private theorem integrable_abs_mul_exp_linear_sub_sq {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Integrable (fun η : ℝ ↦ |η| * Real.exp (η * s - c * η ^ 2 / 2)) := by
  have hdom := (integrable_exp_linear_sub_sq (half_pos hc) (s + 1)).add
    (integrable_exp_linear_sub_sq (half_pos hc) (s - 1))
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun η ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
  calc |η| * Real.exp (η * s - c * η ^ 2 / 2)
    _ ≤ (Real.exp η + Real.exp (-η)) * Real.exp (η * s - c * η ^ 2 / 2) := by
        gcongr; exact abs_le_exp_add_exp_neg η
    _ = _ := by
        dsimp only [Pi.add_apply]; rw [add_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1 <;> congr 1 <;> ring

/-- Near `η = 0` (`|η| ≤ 1`), `gaussianMixtureIntegrand` is bounded by a finite constant. -/
private theorem norm_gaussianMixtureIntegrand_le_of_abs_le_one (s a x : ℝ) {η : ℝ}
    (hη : |η| ≤ 1) (hx : 0 ≤ x ^ 2) :
    ‖gaussianMixtureIntegrand s a x η‖ ≤ (|s| + |a| / 2) * Real.exp (|s| + |a| / 2) := by
  by_cases hη0 : η = 0
  · simp only [hη0, gaussianMixtureIntegrand_zero, Real.norm_eq_abs, abs_zero]; positivity
  have hηpos : 0 < |η| := abs_pos.mpr hη0
  rw [gaussianMixtureIntegrand_def, Real.norm_eq_abs, abs_div, abs_mul, abs_abs,
    abs_of_pos (Real.exp_pos _)]
  have hexp_x : Real.exp (-η ^ 2 * x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have : 0 ≤ η ^ 2 * x ^ 2 := mul_nonneg (sq_nonneg η) hx; linarith)
  have hsq : |η| ^ 2 ≤ |η| := by nlinarith [abs_nonneg η]
  have hu : |η * s - a * η ^ 2 / 2| ≤ |η| * (|s| + |a| / 2) :=
    (abs_sub _ _).trans (by
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg a])
  have hu1 : |η * s - a * η ^ 2 / 2| ≤ |s| + |a| / 2 :=
    hu.trans (by nlinarith [abs_nonneg s, abs_nonneg a])
  have hnum : |Real.exp (η * s - a * η ^ 2 / 2) - 1| ≤
      |η| * ((|s| + |a| / 2) * Real.exp (|s| + |a| / 2)) := by
    calc |Real.exp (η * s - a * η ^ 2 / 2) - 1|
      _ ≤ |η * s - a * η ^ 2 / 2| * Real.exp |η * s - a * η ^ 2 / 2| := abs_exp_sub_one_le _
      _ ≤ (|η| * (|s| + |a| / 2)) * Real.exp (|s| + |a| / 2) := by gcongr
      _ = |η| * ((|s| + |a| / 2) * Real.exp (|s| + |a| / 2)) := by ring
  rw [div_le_iff₀ hηpos]
  calc |Real.exp (η * s - a * η ^ 2 / 2) - 1| * Real.exp (-η ^ 2 * x ^ 2 / 2)
    _ ≤ |Real.exp (η * s - a * η ^ 2 / 2) - 1| * 1 := by gcongr
    _ ≤ ((|s| + |a| / 2) * Real.exp (|s| + |a| / 2)) * |η| := by linarith

/-- Uniform dominating function on `ℝ` for `gaussianMixtureIntegrand s a x` whenever `0 ≤ a` and
`0 < x₀ ≤ x`. -/
private theorem norm_gaussianMixtureIntegrand_le_bound (s : ℝ) {a x x₀ : ℝ}
    (ha : 0 ≤ a) (hx₀ : 0 < x₀) (hxx₀ : x₀ ≤ x) (η : ℝ) :
    ‖gaussianMixtureIntegrand s a x η‖ ≤
      (Set.Icc (-1 : ℝ) 1).indicator
        (fun _ ↦ (|s| + |a| / 2) * Real.exp (|s| + |a| / 2)) η +
      Real.exp (s * η - (x₀ ^ 2 / 2) * η ^ 2) + Real.exp (-(x₀ ^ 2 / 2) * η ^ 2) := by
  by_cases hmem : η ∈ Set.Icc (-1 : ℝ) 1
  · have h1 := norm_gaussianMixtureIntegrand_le_of_abs_le_one s a x (abs_le.mpr hmem) (sq_nonneg x)
    rw [Set.indicator_of_mem hmem]
    linarith [Real.exp_pos (s * η - (x₀ ^ 2 / 2) * η ^ 2), Real.exp_pos (-(x₀ ^ 2 / 2) * η ^ 2)]
  · have hη : 1 < |η| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · exact h.trans_le (le_abs_self η)
    rw [Set.indicator_of_notMem hmem, zero_add, gaussianMixtureIntegrand_def, Real.norm_eq_abs,
      abs_div, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    refine (div_le_self (by positivity) hη.le).trans ?_
    have hsub : |Real.exp (η * s - a * η ^ 2 / 2) - 1| ≤ Real.exp (η * s) + 1 := by
      have hae : Real.exp (-a * η ^ 2 / 2) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have : 0 ≤ a * η ^ 2 / 2 := by positivity
        linarith
      exact (abs_exp_sub_sq_sub_one_le s a η).trans (by nlinarith [Real.exp_pos (η * s)])
    have hxsq : x₀ ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hxx₀
    have hexpx : Real.exp (-η ^ 2 * x ^ 2 / 2) ≤ Real.exp (-(x₀ ^ 2 / 2) * η ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg η])
    calc |Real.exp (η * s - a * η ^ 2 / 2) - 1| * Real.exp (-η ^ 2 * x ^ 2 / 2)
      _ ≤ (Real.exp (η * s) + 1) * Real.exp (-(x₀ ^ 2 / 2) * η ^ 2) := by gcongr
      _ = Real.exp (s * η - (x₀ ^ 2 / 2) * η ^ 2) + Real.exp (-(x₀ ^ 2 / 2) * η ^ 2) := by
          rw [add_mul, one_mul, ← Real.exp_add]; ring_nf

/-- Integrability of the uniform dominating bound for `0 < x₀`. -/
private theorem integrable_gaussianMixtureBound (s a : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Integrable (fun η : ℝ ↦
      (Set.Icc (-1 : ℝ) 1).indicator
        (fun _ ↦ (|s| + |a| / 2) * Real.exp (|s| + |a| / 2)) η +
      Real.exp (s * η - (x₀ ^ 2 / 2) * η ^ 2) + Real.exp (-(x₀ ^ 2 / 2) * η ^ 2)) := by
  have hc : 0 < x₀ ^ 2 / 2 := by positivity
  have h1 : Integrable ((Set.Icc (-1 : ℝ) 1).indicator
      (fun _ : ℝ ↦ (|s| + |a| / 2) * Real.exp (|s| + |a| / 2))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  exact (h1.add (integrable_exp_linear_sub_sq hc s)).add
    (by simpa using integrable_exp_linear_sub_sq hc 0)

/-- The improper Gaussian mixture integrand is Bochner integrable on `ℝ` for every `0 ≤ a` and
`0 < x`. -/
theorem integrable_gaussianMixtureIntegrand (s : ℝ) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    Integrable (gaussianMixtureIntegrand s a x) :=
  (integrable_gaussianMixtureBound s a hx).mono'
    (measurable_gaussianMixtureIntegrand s a x).aestronglyMeasurable
    (ae_of_all _ (norm_gaussianMixtureIntegrand_le_bound s ha hx le_rfl))

/-! ### Feynman's trick: Gaussian integral evaluation and closed-form rewrite -/

/-- Exact evaluation of `∫ η in (0, ∞), η * exp(η s - c η^2 / 2)` for `0 < c` via the fundamental
theorem of calculus on `(0, ∞)`. -/
private theorem integral_Ioi_mul_exp_linear_sub_sq {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∫ η in Set.Ioi (0 : ℝ), η * Real.exp (η * s - c * η ^ 2 / 2) =
      1 / c + (s / c) * Real.sqrt (Real.pi / (2 * c)) * Real.exp (s ^ 2 / (2 * c)) *
        (1 + TauCeti.Real.erf (s / Real.sqrt (2 * c))) := by
  let Φ : ℝ → ℝ := fun η ↦
    -(1 / c) * Real.exp (η * s - c * η ^ 2 / 2) +
      (s / c) * Real.sqrt (Real.pi / (2 * c)) * Real.exp (s ^ 2 / (2 * c)) *
        TauCeti.Real.erf (Real.sqrt (c / 2) * η - s / Real.sqrt (2 * c))
  have hderiv : ∀ η ∈ Set.Ici (0 : ℝ),
      HasDerivAt Φ (η * Real.exp (η * s - c * η ^ 2 / 2)) η := by
    intro η _
    have hq1 : HasDerivAt (fun t : ℝ ↦ t * s) s η := by simpa using (hasDerivAt_id η).mul_const s
    have hq2 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2 / 2) (c * η) η :=
      (((hasDerivAt_pow 2 η).const_mul c).div_const 2).congr_deriv (by ring)
    have hΦ1 := ((hq1.sub hq2).exp).const_mul (-(1 / c))
    have hz : HasDerivAt (fun t : ℝ ↦ Real.sqrt (c / 2) * t - s / Real.sqrt (2 * c))
        (Real.sqrt (c / 2)) η := by
      simpa using ((hasDerivAt_id η).const_mul (Real.sqrt (c / 2))).sub_const
        (s / Real.sqrt (2 * c))
    have hΦ2 := ((TauCeti.Real.hasDerivAt_erf _).comp η hz).const_mul
      ((s / c) * Real.sqrt (Real.pi / (2 * c)) * Real.exp (s ^ 2 / (2 * c)))
    refine (hΦ1.add hΦ2).congr_deriv ?_
    have hsq1 : Real.sqrt (c / 2) ^ 2 = c / 2 := Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt (2 * c) ^ 2 = 2 * c := Real.sq_sqrt (by positivity)
    have hmul_sqrt : Real.sqrt (c / 2) / Real.sqrt (2 * c) = 1 / 2 := by
      rw [← Real.sqrt_div (by positivity),
        show c / 2 / (2 * c) = (1 / 2 : ℝ) ^ 2 by field_simp [hc.ne'], Real.sqrt_sq (by positivity)]
    have hexp_eq : s ^ 2 / (2 * c) + -(Real.sqrt (c / 2) * η - s / Real.sqrt (2 * c)) ^ 2 =
        η * s - c * η ^ 2 / 2 := by
      have hmid : 2 * (Real.sqrt (c / 2) * η) * (s / Real.sqrt (2 * c)) = η * s := by
        calc 2 * (Real.sqrt (c / 2) * η) * (s / Real.sqrt (2 * c))
          _ = 2 * (Real.sqrt (c / 2) / Real.sqrt (2 * c)) * η * s := by ring
          _ = η * s := by rw [hmul_sqrt]; ring
      calc s ^ 2 / (2 * c) + -(Real.sqrt (c / 2) * η - s / Real.sqrt (2 * c)) ^ 2
        _ = s ^ 2 / (2 * c) - (Real.sqrt (c / 2) ^ 2 * η ^ 2 -
              2 * (Real.sqrt (c / 2) * η) * (s / Real.sqrt (2 * c)) +
              s ^ 2 / Real.sqrt (2 * c) ^ 2) := by ring
        _ = η * s - c * η ^ 2 / 2 := by rw [hsq1, hsq2, hmid]; ring
    have hconst_sqrt :
        Real.sqrt (Real.pi / (2 * c)) * (2 / Real.sqrt Real.pi) * Real.sqrt (c / 2) = 1 := by
      rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_div hc.le, Real.sqrt_mul zero_le_two]
      have hπ : Real.sqrt Real.pi ≠ 0 := by positivity
      have hc' : Real.sqrt c ≠ 0 := by positivity
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      have hsq2' : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [hπ, hc', h2]; linarith [hsq2']
    calc -(1 / c) * (Real.exp (η * s - c * η ^ 2 / 2) * (s - c * η)) +
          (s / c) * Real.sqrt (Real.pi / (2 * c)) * Real.exp (s ^ 2 / (2 * c)) *
            (2 / Real.sqrt Real.pi *
              Real.exp (-(Real.sqrt (c / 2) * η - s / Real.sqrt (2 * c)) ^ 2) *
              Real.sqrt (c / 2))
      _ = -(1 / c) * (Real.exp (η * s - c * η ^ 2 / 2) * (s - c * η)) +
            (s / c) * 1 * Real.exp (η * s - c * η ^ 2 / 2) := by
          rw [← hconst_sqrt, ← hexp_eq, Real.exp_add]; ring
      _ = η * Real.exp (η * s - c * η ^ 2 / 2) := by field_simp [hc.ne']; ring
  have htend : Tendsto Φ atTop
      (𝓝 ((s / c) * Real.sqrt (Real.pi / (2 * c)) * Real.exp (s ^ 2 / (2 * c)))) := by
    have hlin : Tendsto (fun η : ℝ ↦ s - c / 2 * η) atTop atBot := by
      have hneg : Tendsto (fun η : ℝ ↦ -(c / 2) * η) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith : -(c / 2) < 0)
      exact ((tendsto_const_nhds (x := s)).add_atBot hneg).congr fun η ↦ by ring
    have hquad : Tendsto (fun η : ℝ ↦ η * s - c * η ^ 2 / 2) atTop atBot :=
      (tendsto_id.atTop_mul_atBot₀ hlin).congr fun η ↦ by simp only [id_eq]; ring
    have hexp0 : Tendsto (fun η : ℝ ↦ -(1 / c) * Real.exp (η * s - c * η ^ 2 / 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hquad).const_mul (-(1 / c))
    have hz_top : Tendsto (fun η : ℝ ↦ Real.sqrt (c / 2) * η - s / Real.sqrt (2 * c))
        atTop atTop :=
      (Tendsto.const_mul_atTop (by positivity) tendsto_id).atTop_add tendsto_const_nhds
    have hΦ2_tend := (TauCeti.Real.tendsto_erf_atTop.comp hz_top).const_mul
      ((s / c) * Real.sqrt (Real.pi / (2 * c)) * Real.exp (s ^ 2 / (2 * c)))
    simpa [Φ] using hexp0.add hΦ2_tend
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun η hη ↦ mul_nonneg hη.out.le (Real.exp_nonneg _)) htend]
  simp only [Φ, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, sub_zero,
    Real.exp_zero, zero_sub, TauCeti.Real.erf_neg]
  ring

/-- Exact evaluation of `∫ η : ℝ, |η| * exp(η s - c η^2 / 2)` for `0 < c`. -/
private theorem integral_abs_mul_exp_linear_sub_sq {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∫ η : ℝ, |η| * Real.exp (η * s - c * η ^ 2 / 2) =
      2 / c + Real.sqrt (2 * Real.pi) * s * Real.exp (s ^ 2 / (2 * c)) *
        TauCeti.Real.erf (s / Real.sqrt (2 * c)) / c ^ ((3 : ℝ) / 2) := by
  let f : ℝ → ℝ := fun η ↦ |η| * Real.exp (η * s - c * η ^ 2 / 2)
  have hf_int : Integrable f := integrable_abs_mul_exp_linear_sub_sq hc s
  have hsplit : ∫ η : ℝ, f η = (∫ η in Set.Iic 0, f η) + ∫ η in Set.Ioi 0, f η := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hrefl : ∫ η in Set.Iic (0 : ℝ), f η =
      ∫ η in Set.Ioi (0 : ℝ), η * Real.exp (η * (-s) - c * η ^ 2 / 2) := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ) f
    rw [neg_zero] at hneg
    rw [← hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun η hη ↦ by
      simp only [f, abs_neg, abs_of_pos hη.out, neg_sq]; congr 2; ring
  have hpos : ∫ η in Set.Ioi (0 : ℝ), f η =
      ∫ η in Set.Ioi (0 : ℝ), η * Real.exp (η * s - c * η ^ 2 / 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun η hη ↦ by simp [f, abs_of_pos hη.out]
  rw [hsplit, hrefl, hpos, integral_Ioi_mul_exp_linear_sub_sq hc (-s),
    integral_Ioi_mul_exp_linear_sub_sq hc s]
  simp only [neg_sq, neg_div, TauCeti.Real.erf_neg]
  have hcombine :
      1 / c + -(s / c) * Real.sqrt (Real.pi / (2 * c)) * Real.exp (s ^ 2 / (2 * c)) *
        (1 + -TauCeti.Real.erf (s / Real.sqrt (2 * c))) +
      (1 / c + s / c * Real.sqrt (Real.pi / (2 * c)) * Real.exp (s ^ 2 / (2 * c)) *
        (1 + TauCeti.Real.erf (s / Real.sqrt (2 * c)))) =
      2 / c + (2 * (Real.sqrt (Real.pi / (2 * c)) / c)) * s * Real.exp (s ^ 2 / (2 * c)) *
        TauCeti.Real.erf (s / Real.sqrt (2 * c)) := by
    ring
  rw [hcombine]
  congr 1
  have hc32 : c ^ ((3 : ℝ) / 2) = c * Real.sqrt c := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hc, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hcoef : 2 * (Real.sqrt (Real.pi / (2 * c)) / c) =
      Real.sqrt (2 * Real.pi) / c ^ ((3 : ℝ) / 2) := by
    rw [hc32, Real.sqrt_div Real.pi_nonneg, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    have hc_ne : c ≠ 0 := hc.ne'
    have hsc_ne : Real.sqrt c ≠ 0 := by positivity
    have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [hc_ne, hsc_ne, h2_ne]; linarith [hsq2]
  rw [hcoef]; ring

/-- Parametric derivative of `gaussianMixtureAux s a` on `(0, ∞)` (`0 ≤ a`), establishing Feynman's
derivative identity. -/
theorem hasDerivAt_gaussianMixtureAux (s : ℝ) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    HasDerivAt (gaussianMixtureAux s a)
      (Real.sqrt (2 / Real.pi) * a / (a * x + x ^ 3) -
        s * x * Real.exp (s ^ 2 / (2 * (a + x ^ 2))) *
          TauCeti.Real.erf (s / Real.sqrt (2 * (a + x ^ 2))) / (a + x ^ 2) ^ ((3 : ℝ) / 2)) x := by
  let F : ℝ → ℝ → ℝ := fun y η ↦ gaussianMixtureIntegrand s a y η
  let F' : ℝ → ℝ → ℝ := fun y η ↦
    -y * |η| * (Real.exp (η * s - a * η ^ 2 / 2) - 1) * Real.exp (-η ^ 2 * y ^ 2 / 2)
  let c₀ : ℝ := (x / 2) ^ 2 / 2
  have hc₀ : 0 < c₀ := by positivity
  let bound : ℝ → ℝ := fun η ↦
    2 * x * (Real.exp ((s + 1) * η - c₀ * η ^ 2) + Real.exp ((s - 1) * η - c₀ * η ^ 2) +
      Real.exp (1 * η - c₀ * η ^ 2) + Real.exp (-1 * η - c₀ * η ^ 2))
  have hs_nhds : Set.Ioo (x / 2) (2 * x) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) volume :=
    Eventually.of_forall fun y ↦ (measurable_gaussianMixtureIntegrand s a y).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    ((((integrable_exp_linear_sub_sq hc₀ (s + 1)).add
      (integrable_exp_linear_sub_sq hc₀ (s - 1))).add
      (integrable_exp_linear_sub_sq hc₀ 1)).add
      (integrable_exp_linear_sub_sq hc₀ (-1))).const_mul (2 * x)
  have h_bound : ∀ᵐ η ∂volume, ∀ y ∈ Set.Ioo (x / 2) (2 * x), ‖F' y η‖ ≤ bound η := by
    refine ae_of_all _ fun η y hy ↦ ?_
    have hypos : 0 < y := by linarith [hy.1]
    rw [Real.norm_eq_abs]
    change |-y * |η| * (Real.exp (η * s - a * η ^ 2 / 2) - 1) *
      Real.exp (-η ^ 2 * y ^ 2 / 2)| ≤ bound η
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hypos, abs_abs,
      abs_of_pos (Real.exp_pos _)]
    have hsub : |Real.exp (η * s - a * η ^ 2 / 2) - 1| ≤ Real.exp (η * s) + 1 := by
      have hae : Real.exp (-a * η ^ 2 / 2) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have : 0 ≤ a * η ^ 2 / 2 := by positivity
        linarith
      exact (abs_exp_sub_sq_sub_one_le s a η).trans (by nlinarith [Real.exp_pos (η * s)])
    have hexpy : Real.exp (-η ^ 2 * y ^ 2 / 2) ≤ Real.exp (-c₀ * η ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hysq : (x / 2) ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.1.le
      change -η ^ 2 * y ^ 2 / 2 ≤ -((x / 2) ^ 2 / 2) * η ^ 2
      nlinarith [sq_nonneg η]
    have hη_exp := abs_le_exp_add_exp_neg η
    calc y * |η| * |Real.exp (η * s - a * η ^ 2 / 2) - 1| * Real.exp (-η ^ 2 * y ^ 2 / 2)
      _ ≤ (2 * x) * (Real.exp η + Real.exp (-η)) * (Real.exp (η * s) + 1) *
            Real.exp (-c₀ * η ^ 2) := by gcongr; exact hy.2.le
      _ = bound η := by
          simp only [bound]
          have e1 : Real.exp η * Real.exp (η * s) * Real.exp (-c₀ * η ^ 2) =
              Real.exp ((s + 1) * η - c₀ * η ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have e2 : Real.exp (-η) * Real.exp (η * s) * Real.exp (-c₀ * η ^ 2) =
              Real.exp ((s - 1) * η - c₀ * η ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have e3 : Real.exp η * Real.exp (-c₀ * η ^ 2) = Real.exp (1 * η - c₀ * η ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          have e4 : Real.exp (-η) * Real.exp (-c₀ * η ^ 2) = Real.exp (-1 * η - c₀ * η ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (2 * x) * (Real.exp η + Real.exp (-η)) * (Real.exp (η * s) + 1) *
                Real.exp (-c₀ * η ^ 2)
            _ = 2 * x * (Real.exp η * Real.exp (η * s) * Real.exp (-c₀ * η ^ 2) +
                  Real.exp (-η) * Real.exp (η * s) * Real.exp (-c₀ * η ^ 2) +
                  Real.exp η * Real.exp (-c₀ * η ^ 2) +
                  Real.exp (-η) * Real.exp (-c₀ * η ^ 2)) := by ring
            _ = _ := by rw [e1, e2, e3, e4]
  have h_diff : ∀ᵐ η ∂volume, ∀ y ∈ Set.Ioo (x / 2) (2 * x), HasDerivAt (F · η) (F' y η) y := by
    refine ae_of_all _ fun η y _ ↦ ?_
    by_cases hη0 : η = 0
    · subst hη0
      simp only [F, F', gaussianMixtureIntegrand_zero, abs_zero, mul_zero, zero_mul]
      exact hasDerivAt_const y 0
    · have hη_ne : |η| ≠ 0 := abs_ne_zero.mpr hη0
      have hq : HasDerivAt (fun z : ℝ ↦ -η ^ 2 * z ^ 2 / 2) (-η ^ 2 * y) y := by
        convert (((hasDerivAt_pow 2 y).const_mul (-η ^ 2)).div_const 2) using 1; ring
      refine (((hq.exp).const_mul (Real.exp (η * s - a * η ^ 2 / 2) - 1)).div_const |η|).congr_deriv
        ?_
      change (Real.exp (η * s - a * η ^ 2 / 2) - 1) *
          (Real.exp (-η ^ 2 * y ^ 2 / 2) * (-η ^ 2 * y)) / |η| =
        -y * |η| * (Real.exp (η * s - a * η ^ 2 / 2) - 1) * Real.exp (-η ^ 2 * y ^ 2 / 2)
      rw [← sq_abs η]; field_simp [hη_ne]
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas
    (integrable_gaussianMixtureIntegrand s ha hx) (by unfold F'; fun_prop) h_bound hbound_int
    h_diff
  have hderiv_aux : HasDerivAt (gaussianMixtureAux s a)
      ((1 / Real.sqrt (2 * Real.pi)) * ∫ η : ℝ, F' x η) x :=
    hderiv_int.const_mul (1 / Real.sqrt (2 * Real.pi))
  refine hderiv_aux.congr_deriv ?_
  have hc1 : 0 < a + x ^ 2 := by positivity
  have hc2 : 0 < x ^ 2 := by positivity
  have hF'_eq : (fun η : ℝ ↦ F' x η) = fun η ↦
      (-x) * (|η| * Real.exp (η * s - (a + x ^ 2) * η ^ 2 / 2) -
        |η| * Real.exp (η * 0 - x ^ 2 * η ^ 2 / 2)) := by
    ext η; dsimp only [F']
    have he1 : Real.exp (η * s - a * η ^ 2 / 2) * Real.exp (-η ^ 2 * x ^ 2 / 2) =
        Real.exp (η * s - (a + x ^ 2) * η ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-η ^ 2 * x ^ 2 / 2) = Real.exp (η * 0 - x ^ 2 * η ^ 2 / 2) := by
      congr 1; ring
    linear_combination -x * |η| * he1 + x * |η| * he2
  rw [hF'_eq, integral_const_mul,
    integral_sub (integrable_abs_mul_exp_linear_sub_sq hc1 s)
      (integrable_abs_mul_exp_linear_sub_sq hc2 0),
    integral_abs_mul_exp_linear_sub_sq hc1 s, integral_abs_mul_exp_linear_sub_sq hc2 0]
  simp only [zero_div, TauCeti.Real.erf_zero, mul_zero, add_zero]
  set E : ℝ := s * Real.exp (s ^ 2 / (2 * (a + x ^ 2))) *
    TauCeti.Real.erf (s / Real.sqrt (2 * (a + x ^ 2))) / (a + x ^ 2) ^ ((3 : ℝ) / 2)
  have hE_eq : x * E = s * x * Real.exp (s ^ 2 / (2 * (a + x ^ 2))) *
      TauCeti.Real.erf (s / Real.sqrt (2 * (a + x ^ 2))) / (a + x ^ 2) ^ ((3 : ℝ) / 2) := by
    simp only [E]; ring
  have hsplit : 1 / Real.sqrt (2 * Real.pi) * (-x * (2 / (a + x ^ 2) +
      Real.sqrt (2 * Real.pi) * E - 2 / x ^ 2)) =
      (1 / Real.sqrt (2 * Real.pi)) * (-x * (2 / (a + x ^ 2) - 2 / x ^ 2)) - x * E := by
    have h2π_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [h2π_ne]; ring
  have hRHS_eq : 1 / Real.sqrt (2 * Real.pi) * (-x * (2 / (a + x ^ 2) +
      Real.sqrt (2 * Real.pi) * s * Real.exp (s ^ 2 / (2 * (a + x ^ 2))) *
        TauCeti.Real.erf (s / Real.sqrt (2 * (a + x ^ 2))) / (a + x ^ 2) ^ ((3 : ℝ) / 2) -
      2 / x ^ 2)) =
      (1 / Real.sqrt (2 * Real.pi)) * (-x * (2 / (a + x ^ 2) - 2 / x ^ 2)) - x * E := by
    rw [← hsplit]; congr 3; simp only [E]; ring
  rw [hRHS_eq, hE_eq]
  congr 1
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  have hx_ne : x ≠ 0 := hx.ne'
  have hc1_ne : a + x ^ 2 ≠ 0 := hc1.ne'
  have hπ_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [show a * x + x ^ 3 = x * (a + x ^ 2) by ring]
  field_simp [hx_ne, hc1_ne, hπ_ne, h2_ne]
  rw [hsq2]; ring

/-- As `x → ∞`, `gaussianMixtureAux s a x` tends to `0` (`0 ≤ a`) by dominated convergence. -/
theorem tendsto_gaussianMixtureAux_atTop (s : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (gaussianMixtureAux s a) atTop (𝓝 0) := by
  let bound : ℝ → ℝ := fun η ↦
    (Set.Icc (-1 : ℝ) 1).indicator
      (fun _ ↦ (|s| + |a| / 2) * Real.exp (|s| + |a| / 2)) η +
    Real.exp (s * η - (1 ^ 2 / 2) * η ^ 2) + Real.exp (-(1 ^ 2 / 2) * η ^ 2)
  have hmeas : ∀ᶠ x in atTop, AEStronglyMeasurable (gaussianMixtureIntegrand s a x) volume :=
    Eventually.of_forall fun x ↦ (measurable_gaussianMixtureIntegrand s a x).aestronglyMeasurable
  have hdom : ∀ᶠ x in atTop, ∀ᵐ η ∂volume, ‖gaussianMixtureIntegrand s a x η‖ ≤ bound η := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact ae_of_all _ (norm_gaussianMixtureIntegrand_le_bound s ha zero_lt_one hx)
  have hpt : ∀ᵐ η ∂volume, Tendsto (fun x ↦ gaussianMixtureIntegrand s a x η) atTop (𝓝 0) := by
    refine ae_of_all _ fun η ↦ ?_
    by_cases hη0 : η = 0
    · simp [hη0]
    · have hηsq : -(η ^ 2 / 2) < 0 := by
        have hpos : 0 < η ^ 2 / 2 := by positivity
        linarith
      have hneg_bot : Tendsto (fun x : ℝ ↦ -(η ^ 2 / 2) * x ^ 2) atTop atBot :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop_of_neg hηsq
      have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-η ^ 2 * x ^ 2 / 2)) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp hneg_bot).congr fun x ↦ by
          simp only [Function.comp_apply]; congr 1; ring
      simpa [gaussianMixtureIntegrand_def] using
        (hexp0.const_mul (Real.exp (η * s - a * η ^ 2 / 2) - 1)).div_const |η|
  have hint := tendsto_integral_filter_of_dominated_convergence bound hmeas hdom
    (integrable_gaussianMixtureBound s a zero_lt_one) hpt
  simp only [integral_zero] at hint
  have haux := hint.const_mul (1 / Real.sqrt (2 * Real.pi))
  rw [mul_zero] at haux
  exact haux.congr fun x ↦ (gaussianMixtureAux_def s a x).symm

/-- Exact closed-form evaluation of `gaussianMixtureAux s a x` for all `0 ≤ a` and `0 < x` via
Feynman's trick and the limit at `+∞`. -/
theorem gaussianMixtureAux_eq (s : ℝ) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    gaussianMixtureAux s a x =
      erfPotential (s / Real.sqrt (a + x ^ 2)) -
        Real.log (1 + a / x ^ 2) / Real.sqrt (2 * Real.pi) := by
  let W : ℝ → ℝ := fun y ↦
    erfPotential (s / Real.sqrt (a + y ^ 2)) -
      Real.log (1 + a / y ^ 2) / Real.sqrt (2 * Real.pi)
  have hW_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt W
      (Real.sqrt (2 / Real.pi) * a / (a * y + y ^ 3) -
        s * y * Real.exp (s ^ 2 / (2 * (a + y ^ 2))) *
          TauCeti.Real.erf (s / Real.sqrt (2 * (a + y ^ 2))) / (a + y ^ 2) ^ ((3 : ℝ) / 2)) y := by
    intro y hy
    have hypos : 0 < y := hy.out
    have hc : 0 < a + y ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (a + y ^ 2) := Real.sqrt_pos.mpr hc
    have hq : HasDerivAt (fun z : ℝ ↦ a + z ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add a
    have hsqrt : HasDerivAt (fun z : ℝ ↦ Real.sqrt (a + z ^ 2))
        (y / Real.sqrt (a + y ^ 2)) y :=
      (HasDerivAt.sqrt hq hc.ne').congr_deriv (by ring)
    have hu : HasDerivAt (fun z : ℝ ↦ s / Real.sqrt (a + z ^ 2))
        (-s * y / (a + y ^ 2) ^ ((3 : ℝ) / 2)) y := by
      refine ((hasDerivAt_const y s).div hsqrt hsqrt_pos.ne').congr_deriv ?_
      have hc32 : (a + y ^ 2) ^ ((3 : ℝ) / 2) = (a + y ^ 2) * Real.sqrt (a + y ^ 2) := by
        rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hc, Real.rpow_one,
          Real.sqrt_eq_rpow]
      rw [hc32, Real.sq_sqrt hc.le]; field_simp [hc.ne', hsqrt_pos.ne']; ring
    have hI : HasDerivAt (fun z : ℝ ↦ erfPotential (s / Real.sqrt (a + z ^ 2)))
        (-(s * y * Real.exp (s ^ 2 / (2 * (a + y ^ 2))) *
          TauCeti.Real.erf (s / Real.sqrt (2 * (a + y ^ 2))) /
          (a + y ^ 2) ^ ((3 : ℝ) / 2))) y := by
      refine ((hasDerivAt_erfPotential (s / Real.sqrt (a + y ^ 2))).comp y hu).congr_deriv ?_
      have hsq : (s / Real.sqrt (a + y ^ 2)) ^ 2 / 2 = s ^ 2 / (2 * (a + y ^ 2)) := by
        rw [div_pow, Real.sq_sqrt hc.le, div_div, mul_comm (a + y ^ 2) 2]
      have harg : s / Real.sqrt (a + y ^ 2) / Real.sqrt 2 = s / Real.sqrt (2 * (a + y ^ 2)) := by
        rw [div_div, mul_comm (Real.sqrt (a + y ^ 2)) (Real.sqrt 2), ← Real.sqrt_mul zero_le_two]
      rw [hsq, harg]; ring
    have hrat : HasDerivAt (fun z : ℝ ↦ 1 + a / z ^ 2) (-2 * a / y ^ 3) y := by
      have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      refine (((hasDerivAt_const y a).div hpow (pow_ne_zero 2 hypos.ne')).const_add 1).congr_deriv
        ?_
      field_simp [hypos.ne']; ring
    have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (1 + a / z ^ 2) / Real.sqrt (2 * Real.pi))
        (-(Real.sqrt (2 / Real.pi) * a / (a * y + y ^ 3))) y := by
      have h1a : 0 < 1 + a / y ^ 2 := by positivity
      refine ((hrat.log h1a.ne').div_const (Real.sqrt (2 * Real.pi))).congr_deriv ?_
      rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
      have hy_ne : y ≠ 0 := hypos.ne'
      have hc_ne : a + y ^ 2 ≠ 0 := hc.ne'
      have hπ_ne : Real.sqrt Real.pi ≠ 0 := by positivity
      have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      rw [show a * y + y ^ 3 = y * (a + y ^ 2) by ring]
      field_simp [hy_ne, hc_ne, hπ_ne, h2_ne]
      rw [hsq2]; ring
    exact (hI.sub hlog).congr_deriv (by ring)
  have hdiff_v : DifferentiableOn ℝ (gaussianMixtureAux s a) (Set.Ioi 0) :=
    fun y hy ↦ (hasDerivAt_gaussianMixtureAux s ha hy.out).differentiableAt.differentiableWithinAt
  have hdiff_W : DifferentiableOn ℝ W (Set.Ioi 0) :=
    fun y hy ↦ (hW_deriv y hy).differentiableAt.differentiableWithinAt
  have hderiv_eq : (Set.Ioi (0 : ℝ)).EqOn (deriv (gaussianMixtureAux s a)) (deriv W) :=
    fun y hy ↦ by rw [(hasDerivAt_gaussianMixtureAux s ha hy.out).deriv, (hW_deriv y hy).deriv]
  obtain ⟨c, hc_eq⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq isPreconnected_Ioi
    hdiff_v hdiff_W hderiv_eq
  have hW_tend : Tendsto W atTop (𝓝 0) := by
    have hu0 : Tendsto (fun y : ℝ ↦ s / Real.sqrt (a + y ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp
          (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))))
    have hI0 : Tendsto (fun y : ℝ ↦ erfPotential (s / Real.sqrt (a + y ^ 2))) atTop (𝓝 0) := by
      have h := (continuous_erfPotential.tendsto 0).comp hu0; rwa [erfPotential_zero] at h
    have ha_div : Tendsto (fun y : ℝ ↦ 1 + a / y ^ 2) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := a)).div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))
      rwa [add_zero] at h
    have hlog0 : Tendsto (fun y : ℝ ↦ Real.log (1 + a / y ^ 2) / Real.sqrt (2 * Real.pi))
        atTop (𝓝 0) := by
      have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp ha_div).div_const
        (Real.sqrt (2 * Real.pi))
      rwa [Real.log_one, zero_div] at h
    simpa [W] using hI0.sub hlog0
  have hc0 : c = 0 := tendsto_nhds_unique (by simpa using hW_tend.add_const c)
    ((tendsto_gaussianMixtureAux_atTop s ha).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy using hc_eq hy))
  simpa [W, hc0] using hc_eq hx

/-- Closed-form rewrite of the improper Gaussian mixture kernel in terms of `erfPotential` and
`log(1 + n) / √(2π)`. -/
theorem gaussianMixtureKernel_eq (s : ℝ) (n : ℕ) :
    gaussianMixtureKernel s n =
      erfPotential (s / Real.sqrt ((n : ℝ) + 1)) -
        Real.log (1 + (n : ℝ)) / Real.sqrt (2 * Real.pi) := by
  rw [gaussianMixtureKernel_eq_aux, gaussianMixtureAux_eq s (Nat.cast_nonneg n) zero_lt_one]
  simp [add_comm]

/-- Lower bound on the improper Gaussian mixture kernel coming from `0 ≤ erfPotential`. -/
theorem gaussianMixtureKernel_ge (s : ℝ) (n : ℕ) :
    -(Real.log (1 + (n : ℝ)) / Real.sqrt (2 * Real.pi)) ≤ gaussianMixtureKernel s n := by
  rw [gaussianMixtureKernel_eq]; linarith [erfPotential_nonneg (s / Real.sqrt ((n : ℝ) + 1))]

/-- Process-level closed-form rewrite of `gaussianMixtureProcess`. -/
theorem gaussianMixtureProcess_eq {Ω : Type*} (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gaussianMixtureProcess S n ω =
      erfPotential (S n ω / Real.sqrt ((n : ℝ) + 1)) -
        Real.log (1 + (n : ℝ)) / Real.sqrt (2 * Real.pi) :=
  gaussianMixtureKernel_eq (S n ω) n

/-- Deterministic time-decreasing floor for `gaussianMixtureProcess`. -/
theorem gaussianMixtureProcess_ge {Ω : Type*} (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    -(Real.log (1 + (n : ℝ)) / Real.sqrt (2 * Real.pi)) ≤ gaussianMixtureProcess S n ω :=
  gaussianMixtureKernel_ge (S n ω) n

/-! ### Scaled improper Gaussian prior (`κ > 0`) -/

/-- Deterministic improper Gaussian mixture kernel with scaled prior `(exp(-η^2 κ^2 / 2) / |η|) dη`.
-/
def scaledGaussianMixtureKernel (κ s : ℝ) (n : ℕ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) *
    ∫ η : ℝ, (Real.exp (η * s - η ^ 2 * (n : ℝ) / 2) - 1) * Real.exp (-η ^ 2 * κ ^ 2 / 2) / |η|

/-- Defining formula for `scaledGaussianMixtureKernel`. -/
theorem scaledGaussianMixtureKernel_def (κ s : ℝ) (n : ℕ) :
    scaledGaussianMixtureKernel κ s n =
      (1 / Real.sqrt (2 * Real.pi)) *
        ∫ η : ℝ,
          (Real.exp (η * s - η ^ 2 * (n : ℝ) / 2) - 1) * Real.exp (-η ^ 2 * κ ^ 2 / 2) / |η| := by
  rfl

/-- `scaledGaussianMixtureKernel κ s n` coincides with `gaussianMixtureAux s n κ`. -/
theorem scaledGaussianMixtureKernel_eq_aux (κ s : ℝ) (n : ℕ) :
    scaledGaussianMixtureKernel κ s n = gaussianMixtureAux s (n : ℝ) κ := by
  rw [scaledGaussianMixtureKernel_def, gaussianMixtureAux_def]; congr 2; ext η; ring_nf

/-- At unit scale `κ = 1`, `scaledGaussianMixtureKernel` reduces to `gaussianMixtureKernel`. -/
@[simp, grind =]
theorem scaledGaussianMixtureKernel_one (s : ℝ) (n : ℕ) :
    scaledGaussianMixtureKernel 1 s n = gaussianMixtureKernel s n := by
  simp [scaledGaussianMixtureKernel_def, gaussianMixtureKernel_def]

/-- Stochastic process `M_n^κ(ω) = scaledGaussianMixtureKernel κ (S_n(ω)) n` associated with the
`κ`-scaled improper Gaussian prior. -/
def scaledGaussianMixtureProcess {Ω : Type*} (κ : ℝ) (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  scaledGaussianMixtureKernel κ (S n ω) n

/-- Defining formula for `scaledGaussianMixtureProcess`. -/
theorem scaledGaussianMixtureProcess_def {Ω : Type*} (κ : ℝ) (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    scaledGaussianMixtureProcess κ S n ω = scaledGaussianMixtureKernel κ (S n ω) n := by
  rfl

/-- At unit scale `κ = 1`, `scaledGaussianMixtureProcess` reduces to `gaussianMixtureProcess`. -/
@[simp, grind =]
theorem scaledGaussianMixtureProcess_one {Ω : Type*} (S : ℕ → Ω → ℝ) :
    scaledGaussianMixtureProcess 1 S = gaussianMixtureProcess S := by
  ext n ω; simp [scaledGaussianMixtureProcess_def, gaussianMixtureProcess_def]

/-- Exact closed-form evaluation of `scaledGaussianMixtureKernel κ s n` for `0 < κ`. -/
theorem scaledGaussianMixtureKernel_eq {κ : ℝ} (hκ : 0 < κ) (s : ℝ) (n : ℕ) :
    scaledGaussianMixtureKernel κ s n =
      erfPotential (s / Real.sqrt ((n : ℝ) + κ ^ 2)) -
        Real.log (1 + (n : ℝ) / κ ^ 2) / Real.sqrt (2 * Real.pi) := by
  rw [scaledGaussianMixtureKernel_eq_aux, gaussianMixtureAux_eq s (Nat.cast_nonneg n) hκ]

/-- Change-of-scale identity relating `scaledGaussianMixtureKernel κ s n` (`0 < κ`) to the unit-
prior auxiliary integral at `(s / κ, n / κ^2)`. -/
theorem scaledGaussianMixtureKernel_eq_unit_aux {κ : ℝ} (hκ : 0 < κ) (s : ℝ) (n : ℕ) :
    scaledGaussianMixtureKernel κ s n = gaussianMixtureAux (s / κ) ((n : ℝ) / κ ^ 2) 1 := by
  rw [scaledGaussianMixtureKernel_eq hκ, gaussianMixtureAux_eq (s / κ) (by positivity) zero_lt_one]
  congr 2
  · rw [one_pow, div_div]; congr 1
    have hEq : κ * Real.sqrt ((n : ℝ) / κ ^ 2 + 1) = Real.sqrt ((n : ℝ) + κ ^ 2) := by
      calc κ * Real.sqrt ((n : ℝ) / κ ^ 2 + 1)
        _ = Real.sqrt (κ ^ 2) * Real.sqrt ((n : ℝ) / κ ^ 2 + 1) := by rw [Real.sqrt_sq hκ.le]
        _ = Real.sqrt (κ ^ 2 * ((n : ℝ) / κ ^ 2 + 1)) := (Real.sqrt_mul (sq_nonneg κ) _).symm
        _ = Real.sqrt ((n : ℝ) + κ ^ 2) := by congr 1; field_simp [hκ.ne']
    exact hEq.symm
  · simp

/-- Lower bound on `scaledGaussianMixtureKernel κ s n` for `0 < κ`. -/
theorem scaledGaussianMixtureKernel_ge {κ : ℝ} (hκ : 0 < κ) (s : ℝ) (n : ℕ) :
    -(Real.log (1 + (n : ℝ) / κ ^ 2) / Real.sqrt (2 * Real.pi)) ≤
      scaledGaussianMixtureKernel κ s n := by
  rw [scaledGaussianMixtureKernel_eq hκ]
  linarith [erfPotential_nonneg (s / Real.sqrt ((n : ℝ) + κ ^ 2))]

/-- Process-level closed form for `scaledGaussianMixtureProcess` (`0 < κ`). -/
theorem scaledGaussianMixtureProcess_eq {Ω : Type*} {κ : ℝ} (hκ : 0 < κ)
    (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    scaledGaussianMixtureProcess κ S n ω =
      erfPotential (S n ω / Real.sqrt ((n : ℝ) + κ ^ 2)) -
        Real.log (1 + (n : ℝ) / κ ^ 2) / Real.sqrt (2 * Real.pi) :=
  scaledGaussianMixtureKernel_eq hκ (S n ω) n

/-- Deterministic lower bound on `scaledGaussianMixtureProcess` (`0 < κ`). -/
theorem scaledGaussianMixtureProcess_ge {Ω : Type*} {κ : ℝ} (hκ : 0 < κ)
    (S : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    -(Real.log (1 + (n : ℝ) / κ ^ 2) / Real.sqrt (2 * Real.pi)) ≤
      scaledGaussianMixtureProcess κ S n ω :=
  scaledGaussianMixtureKernel_ge hκ (S n ω) n

/-- Prior-scaling transfer principle: any deviation bound `|z| ≤ F t` deduced from an upper bound
`gaussianMixtureAux z t 1 ≤ θ t` at unit prior scale `κ = 1` transfers under `M_n^κ` (`0 < κ`) to
`|s| ≤ κ * F (n / κ^2)` whenever `scaledGaussianMixtureKernel κ s n ≤ θ (n / κ^2)`. -/
theorem scaledGaussianMixture_abs_bound_of_unit_bound {κ : ℝ} (hκ : 0 < κ) {θ F : ℝ → ℝ}
    (hunit : ∀ t : ℝ, 0 ≤ t → ∀ z : ℝ, gaussianMixtureAux z t 1 ≤ θ t → |z| ≤ F t)
    {s : ℝ} {n : ℕ} (hbound : scaledGaussianMixtureKernel κ s n ≤ θ ((n : ℝ) / κ ^ 2)) :
    |s| ≤ κ * F ((n : ℝ) / κ ^ 2) := by
  rw [scaledGaussianMixtureKernel_eq_unit_aux hκ] at hbound
  have hdiv : |s / κ| ≤ F ((n : ℝ) / κ ^ 2) :=
    hunit ((n : ℝ) / κ ^ 2) (by positivity) (s / κ) hbound
  rw [abs_div, abs_of_pos hκ, div_le_iff₀ hκ] at hdiv
  linarith

/-- One-sided consequence of `scaledGaussianMixture_abs_bound_of_unit_bound`: under the `κ`-scaled
prior (`0 < κ`), any time-uniform bound `S_n ≤ F(n)` from the unit-scale mixture scales to
`S_n ≤ κ * F(n / κ^2)`. -/
theorem scaledGaussianMixture_bound_of_unit_bound {κ : ℝ} (hκ : 0 < κ) {θ F : ℝ → ℝ}
    (hunit : ∀ t : ℝ, 0 ≤ t → ∀ z : ℝ, gaussianMixtureAux z t 1 ≤ θ t → |z| ≤ F t)
    {s : ℝ} {n : ℕ} (hbound : scaledGaussianMixtureKernel κ s n ≤ θ ((n : ℝ) / κ ^ 2)) :
    s ≤ κ * F ((n : ℝ) / κ ^ 2) :=
  (le_abs_self s).trans (scaledGaussianMixture_abs_bound_of_unit_bound hκ hunit hbound)

/-! ### Supermartingale and martingale properties of the Gaussian mixture process -/

/-- Canonical prefix filtration `ℱ_n = ⨆ j < n, σ(X_j)` associated with a `0`-indexed sequence `X`
of measurable real random variables, so that `centeredPartialSum X μ n` is `ℱ_n`-measurable and
`X n` is `ℱ_{n+1}`-measurable. -/
def prefixFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) : Filtration ℕ mΩ where
  seq n := ⨆ j < n, MeasurableSpace.comap (X j) inferInstance
  mono' _ _ hij := biSup_mono fun _ hj ↦ hj.trans_le hij
  le' _ := iSup₂_le fun j _ ↦ (hX j).comap_le

/-- Defining formula for `prefixFiltration` at time `n`. -/
theorem prefixFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    prefixFiltration X hX n = ⨆ j < n, MeasurableSpace.comap (X j) inferInstance := by rfl

/-- At `n = 0`, `prefixFiltration X hX 0` is the trivial σ-algebra `⊥`. -/
@[simp]
theorem prefixFiltration_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) : prefixFiltration X hX 0 = ⊥ := by simp [prefixFiltration_apply]

/-- Each coordinate `X j` with `j < n` is measurable with respect to `prefixFiltration X hX n`. -/
theorem measurable_prefixFiltration_of_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {j n : ℕ} (hjn : j < n) :
    Measurable[prefixFiltration X hX n] (X j) :=
  (comap_measurable (X j)).mono (le_iSup₂ (f := fun k (_ : k < n) ↦
    MeasurableSpace.comap (X k) inferInstance) j hjn) le_rfl

/-- `centeredPartialSum X μ n` is `ℱ n`-measurable whenever each `X i` is `ℱ (i + 1)`-measurable.
-/
theorem measurable_centeredPartialSum {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable[ℱ (i + 1)] (X i)) (μ : ℝ) (n : ℕ) :
    Measurable[ℱ n] (centeredPartialSum X μ n) := by
  have heq : centeredPartialSum X μ n = fun ω ↦ ∑ i ∈ Finset.range n, (X i ω - μ) :=
    funext (centeredPartialSum_def X μ n)
  rw [heq]
  refine Finset.measurable_fun_sum (Finset.range n) fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact ((hX i).mono (ℱ.mono (Nat.succ_le_of_lt hi)) le_rfl).sub_const μ

/-- `centeredPartialSum X μ` is strongly adapted to any filtration `ℱ` for which each `X i` is
`ℱ (i + 1)`-measurable. -/
theorem stronglyAdapted_centeredPartialSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable[ℱ (i + 1)] (X i)) (μ : ℝ) :
    StronglyAdapted ℱ (centeredPartialSum X μ) :=
  fun n ↦ (measurable_centeredPartialSum hX μ n).stronglyMeasurable

/-- `centeredPartialSum X μ` is strongly adapted to `prefixFiltration X hX`. -/
theorem stronglyAdapted_centeredPartialSum_prefixFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (μ : ℝ) :
    StronglyAdapted (prefixFiltration X hX) (centeredPartialSum X μ) :=
  stronglyAdapted_centeredPartialSum
    (fun i ↦ measurable_prefixFiltration_of_lt hX (Nat.lt_succ_self i)) μ

/-- Sub-Gaussian MGF propagation for `centeredPartialSum` on an arbitrary filtered probability
space: if each increment `X n - μ` has conditional MGF bounded by `exp(η^2 / 2)` given `ℱ n`, then
`centeredPartialSum X μ n` is `n`-sub-Gaussian. -/
theorem hasSubgaussianMGF_centeredPartialSum_of_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_int : ∀ i (η : ℝ), Integrable (fun ω ↦ Real.exp (η * (X i ω - μ))) P)
    (hX_cond : ∀ i (η : ℝ),
      P[fun ω ↦ Real.exp (η * (X i ω - μ)) | ℱ i] ≤ᵐ[P] fun _ ↦ Real.exp (η ^ 2 / 2))
    (n : ℕ) :
    HasSubgaussianMGF (centeredPartialSum X μ n) n P := by
  have hadp := stronglyAdapted_centeredPartialSum hX_meas μ
  induction n with
  | zero =>
    rw [show centeredPartialSum X μ 0 = fun _ ↦ 0 from funext (centeredPartialSum_zero X μ),
      Nat.cast_zero]
    exact HasSubgaussianMGF.fun_zero (μ := P)
  | succ n ih =>
    have hprod_int : ∀ η : ℝ,
        Integrable (fun ω ↦ Real.exp (η * centeredPartialSum X μ (n + 1) ω)) P := by
      intro η
      have hmeas : AEStronglyMeasurable
          (fun ω ↦ Real.exp (η * centeredPartialSum X μ (n + 1) ω)) P :=
        (Real.continuous_exp.comp_stronglyMeasurable
          (((hadp (n + 1)).mono (ℱ.le (n + 1))).const_mul η)).aestronglyMeasurable
      refine ((ih.integrable_exp_mul (2 * η)).add (hX_int n (2 * η))).mono' hmeas
        (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [centeredPartialSum_succ, mul_add, Real.exp_add, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have ha : 0 ≤ (Real.exp (η * centeredPartialSum X μ n ω) -
          Real.exp (η * (X n ω - μ))) ^ 2 := sq_nonneg _
      have he1 : Real.exp (η * centeredPartialSum X μ n ω) ^ 2 =
          Real.exp (2 * η * centeredPartialSum X μ n ω) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (η * (X n ω - μ)) ^ 2 = Real.exp (2 * η * (X n ω - μ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (2 * η * centeredPartialSum X μ n ω),
        Real.exp_pos (2 * η * (X n ω - μ))]
    refine ⟨hprod_int, fun η ↦ ?_⟩
    have hf_meas : StronglyMeasurable[ℱ n]
        (fun ω ↦ Real.exp (η * centeredPartialSum X μ n ω)) :=
      Real.continuous_exp.comp_stronglyMeasurable ((hadp n).const_mul η)
    have hfg_int : Integrable
        ((fun ω ↦ Real.exp (η * centeredPartialSum X μ n ω)) *
          (fun ω ↦ Real.exp (η * (X n ω - μ)))) P :=
      (hprod_int η).congr (ae_of_all _ fun ω ↦ by
        simp [centeredPartialSum_succ, mul_add, Real.exp_add])
    have hcond_le : P[(fun ω ↦ Real.exp (η * centeredPartialSum X μ n ω)) *
        (fun ω ↦ Real.exp (η * (X n ω - μ))) | ℱ n] ≤ᵐ[P]
        fun ω ↦ Real.exp (η * centeredPartialSum X μ n ω) * Real.exp (η ^ 2 / 2) := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hf_meas hfg_int (hX_int n η),
        hX_cond n η] with ω hω1 hω2
      simp only [Pi.mul_apply] at hω1
      rw [hω1]; exact mul_le_mul_of_nonneg_left hω2 (Real.exp_nonneg _)
    calc mgf (centeredPartialSum X μ (n + 1)) P η
      _ = ∫ ω, ((fun ω' ↦ Real.exp (η * centeredPartialSum X μ n ω')) *
            (fun ω' ↦ Real.exp (η * (X n ω' - μ)))) ω ∂P := by
          simp only [mgf, Pi.mul_apply, centeredPartialSum_succ, mul_add, Real.exp_add]
      _ = ∫ ω, P[(fun ω' ↦ Real.exp (η * centeredPartialSum X μ n ω')) *
            (fun ω' ↦ Real.exp (η * (X n ω' - μ))) | ℱ n] ω ∂P :=
          (integral_condExp (ℱ.le n)).symm
      _ ≤ ∫ ω, Real.exp (η * centeredPartialSum X μ n ω) * Real.exp (η ^ 2 / 2) ∂P :=
          integral_mono_ae integrable_condExp ((ih.integrable_exp_mul η).mul_const _) hcond_le
      _ = mgf (centeredPartialSum X μ n) P η * Real.exp (η ^ 2 / 2) := integral_mul_const _ _
      _ ≤ Real.exp ((n : ℝ≥0) * η ^ 2 / 2) * Real.exp (η ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (ih.mgf_le η) (Real.exp_nonneg _)
      _ = Real.exp (((n + 1 : ℕ) : ℝ≥0) * η ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Joint product integrability on `ℝ × Ω` of `gaussianMixtureIntegrand (S ω) n κ η` whenever `S`
is `n`-sub-Gaussian under `P` and `0 < κ`. -/
private theorem integrable_prod_gaussianMixtureIntegrand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ} {n : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hS : HasSubgaussianMGF S n P) :
    Integrable (fun p : ℝ × Ω ↦ gaussianMixtureIntegrand (S p.2) (n : ℝ) κ p.1)
      (volume.prod P) := by
  let f : ℝ × Ω → ℝ := fun p ↦ gaussianMixtureIntegrand (S p.2) (n : ℝ) κ p.1
  have hf_meas : AEStronglyMeasurable f (volume.prod P) :=
    ((measurable_pair_gaussianMixtureIntegrand (n : ℝ) κ).comp_aemeasurable
      ((hS.aemeasurable.comp_snd).prodMk measurable_fst.aemeasurable)).aestronglyMeasurable
  rw [integrable_prod_iff hf_meas]
  have hslice : ∀ η : ℝ, Integrable (fun ω ↦ f (η, ω)) P := by
    intro η
    have hsub : Integrable (fun ω ↦ Real.exp (-(n : ℝ) * η ^ 2 / 2) * Real.exp (η * S ω) - 1) P :=
      ((hS.integrable_exp_mul η).const_mul _).sub (integrable_const 1)
    refine ((hsub.mul_const (Real.exp (-η ^ 2 * κ ^ 2 / 2))).div_const |η|).congr
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only [f]; rw [gaussianMixtureIntegrand_def]
    congr 1; congr 1; congr 1; rw [← Real.exp_add]; congr 1; ring
  refine ⟨ae_of_all _ hslice, ?_⟩
  let C₁ : ℝ := Real.exp ((n : ℝ) / 2) * (1 + (n : ℝ) / 2) *
    ∫ ω, (Real.exp (2 * S ω) + Real.exp (-2 * S ω)) ∂P
  have hS2_int : Integrable (fun ω ↦ Real.exp (2 * S ω) + Real.exp (-2 * S ω)) P :=
    (hS.integrable_exp_mul 2).add (hS.integrable_exp_mul (-2))
  have hdom : Integrable (fun η : ℝ ↦
      (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ C₁) η +
        2 * Real.exp (-(κ ^ 2 / 2) * η ^ 2)) volume :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const measure_Icc_lt_top.ne)).add
      ((integrable_exp_neg_mul_sq (by positivity : 0 < κ ^ 2 / 2)).const_mul 2)
  refine hdom.mono' hf_meas.norm.integral_prod_right' (ae_of_all _ fun η ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  by_cases hmem : η ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hmem]
    have hpt : ∀ ω : Ω, ‖f (η, ω)‖ ≤
        Real.exp ((n : ℝ) / 2) * (1 + (n : ℝ) / 2) *
          (Real.exp (2 * S ω) + Real.exp (-2 * S ω)) := by
      intro ω
      have h1 := norm_gaussianMixtureIntegrand_le_of_abs_le_one (S ω) (n : ℝ) κ
        (abs_le.mpr hmem) (sq_nonneg κ)
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h1
      have hz : |S ω| + (n : ℝ) / 2 ≤ (1 + (n : ℝ) / 2) * Real.exp |S ω| := by
        have := Real.add_one_le_exp |S ω|
        have := Real.one_le_exp (abs_nonneg (S ω))
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hexp2 : Real.exp (2 * |S ω|) ≤ Real.exp (2 * S ω) + Real.exp (-2 * S ω) := by
        rcases le_or_gt 0 (S ω) with hs | hs
        · rw [abs_of_nonneg hs]; linarith [Real.exp_pos (-2 * S ω)]
        · rw [abs_of_neg hs, show 2 * -S ω = -2 * S ω by ring]; linarith [Real.exp_pos (2 * S ω)]
      calc ‖f (η, ω)‖
        _ ≤ (|S ω| + (n : ℝ) / 2) * Real.exp (|S ω| + (n : ℝ) / 2) := h1
        _ = Real.exp ((n : ℝ) / 2) * ((|S ω| + (n : ℝ) / 2) * Real.exp |S ω|) := by
            rw [Real.exp_add]; ring
        _ ≤ Real.exp ((n : ℝ) / 2) * (((1 + (n : ℝ) / 2) * Real.exp |S ω|) * Real.exp |S ω|) := by
            gcongr
        _ = Real.exp ((n : ℝ) / 2) * (1 + (n : ℝ) / 2) * Real.exp (2 * |S ω|) := by
            rw [mul_assoc (1 + (n : ℝ) / 2), ← Real.exp_add, ← two_mul]; ring
        _ ≤ _ := by gcongr
    have hint_le : ∫ ω, ‖f (η, ω)‖ ∂P ≤ C₁ := by
      have hle := integral_mono (hslice η).norm
        (hS2_int.const_mul (Real.exp ((n : ℝ) / 2) * (1 + (n : ℝ) / 2))) hpt
      rwa [integral_const_mul] at hle
    have hpos_tail : 0 ≤ 2 * Real.exp (-(κ ^ 2 / 2) * η ^ 2) := by positivity
    linarith
  · have hη : 1 < |η| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · exact h.trans_le (le_abs_self η)
    rw [Set.indicator_of_notMem hmem, zero_add]
    have hpt : ∀ ω : Ω, ‖f (η, ω)‖ ≤
        (Real.exp (-(n : ℝ) * η ^ 2 / 2) * Real.exp (η * S ω) + 1) *
          Real.exp (-(κ ^ 2 / 2) * η ^ 2) := by
      intro ω
      dsimp only [f]
      rw [gaussianMixtureIntegrand_def, Real.norm_eq_abs, abs_div, abs_mul, abs_abs,
        abs_of_pos (Real.exp_pos _),
        show Real.exp (-η ^ 2 * κ ^ 2 / 2) = Real.exp (-(κ ^ 2 / 2) * η ^ 2) by congr 1; ring]
      exact (div_le_self (by positivity) hη.le).trans
        (mul_le_mul_of_nonneg_right (abs_exp_sub_sq_sub_one_le (S ω) n η) (Real.exp_nonneg _))
    have hint_rhs : Integrable (fun ω ↦
        (Real.exp (-(n : ℝ) * η ^ 2 / 2) * Real.exp (η * S ω) + 1) *
          Real.exp (-(κ ^ 2 / 2) * η ^ 2)) P :=
      (((hS.integrable_exp_mul η).const_mul _).add (integrable_const 1)).mul_const _
    refine (integral_mono (hslice η).norm hint_rhs hpt).trans ?_
    rw [integral_mul_const, integral_add ((hS.integrable_exp_mul η).const_mul _)
      (integrable_const 1), integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
    have hmgf : Real.exp (-(n : ℝ) * η ^ 2 / 2) * ∫ ω, Real.exp (η * S ω) ∂P ≤ 1 := by
      have hm : ∫ ω, Real.exp (η * S ω) ∂P ≤ Real.exp ((n : ℝ) * η ^ 2 / 2) := by
        simpa [mgf] using hS.mgf_le η
      calc Real.exp (-(n : ℝ) * η ^ 2 / 2) * ∫ ω, Real.exp (η * S ω) ∂P
        _ ≤ Real.exp (-(n : ℝ) * η ^ 2 / 2) * Real.exp ((n : ℝ) * η ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)
        _ = 1 := by
            rw [← Real.exp_add, show -(n : ℝ) * η ^ 2 / 2 + (n : ℝ) * η ^ 2 / 2 = 0 by ring,
              Real.exp_zero]
    nlinarith [Real.exp_pos (-(κ ^ 2 / 2) * η ^ 2)]

/-- Set-integral Fubini identity for `scaledGaussianMixtureProcess` under sub-Gaussianity. -/
private theorem setIntegral_scaledGaussianMixtureProcess_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} {m : ℕ} {κ : ℝ} (hκ : 0 < κ) (hS : HasSubgaussianMGF S m P) (A : Set Ω) :
    ∫ ω in A, scaledGaussianMixtureKernel κ (S ω) m ∂P =
      (1 / Real.sqrt (2 * Real.pi)) *
        ∫ η : ℝ, ∫ ω in A, gaussianMixtureIntegrand (S ω) (m : ℝ) κ η ∂P := by
  have hprodA : Integrable
      (Function.uncurry fun η ω ↦ gaussianMixtureIntegrand (S ω) (m : ℝ) κ η)
      (volume.prod (P.restrict A)) :=
    (integrable_prod_gaussianMixtureIntegrand hκ hS).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have heq : (fun ω ↦ scaledGaussianMixtureKernel κ (S ω) m) = fun ω ↦
      (1 / Real.sqrt (2 * Real.pi)) *
        ∫ η : ℝ, gaussianMixtureIntegrand (S ω) (m : ℝ) κ η := by
    ext ω; rw [scaledGaussianMixtureKernel_def]
    congr 2; ext η; rw [gaussianMixtureIntegrand_def]; ring_nf
  rw [heq, integral_const_mul, ← integral_integral_swap hprodA]

/-- Shared one-step set-integral evaluation reducing `S (n + 1)` to a `condExp` integral at `ℱ n`
for both the supermartingale and martingale proofs. -/
private theorem setIntegral_gaussianMixtureIntegrand_succ_eq_condExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {μ κ : ℝ}
    (hsubG : ∀ m, HasSubgaussianMGF (centeredPartialSum X μ m) m P)
    {n : ℕ} {A : Set Ω} (hA : MeasurableSet[ℱ n] A) (η : ℝ) :
    ∫ ω in A, gaussianMixtureIntegrand (centeredPartialSum X μ (n + 1) ω)
        ((n + 1 : ℕ) : ℝ) κ η ∂P =
      ((Real.exp (-(((n + 1 : ℕ) : ℝ) * η ^ 2 / 2)) *
          ∫ ω in A, P[(fun ω' ↦ Real.exp (η * centeredPartialSum X μ n ω')) *
            (fun ω' ↦ Real.exp (η * (X n ω' - μ))) | ℱ n] ω ∂P) -
        ∫ _ in A, (1 : ℝ) ∂P) * (Real.exp (-η ^ 2 * κ ^ 2 / 2) / |η|) := by
  let S := centeredPartialSum X μ
  have hAm : MeasurableSet[mΩ] A := ℱ.le n A hA
  have hfactor : ∫ ω in A, gaussianMixtureIntegrand (S (n + 1) ω) ((n + 1 : ℕ) : ℝ) κ η ∂P =
      (∫ ω in A, (Real.exp (η * S (n + 1) ω - ((n + 1 : ℕ) : ℝ) * η ^ 2 / 2) - 1) ∂P) *
        (Real.exp (-η ^ 2 * κ ^ 2 / 2) / |η|) := by
    rw [← integral_mul_const]
    exact setIntegral_congr_fun hAm fun ω _ ↦ by simp [gaussianMixtureIntegrand_def, mul_div_assoc]
  have hint1 : Integrable (fun ω ↦ Real.exp (η * S (n + 1) ω -
      ((n + 1 : ℕ) : ℝ) * η ^ 2 / 2)) P :=
    (((hsubG (n + 1)).integrable_exp_mul η).const_mul
      (Real.exp (-(((n + 1 : ℕ) : ℝ) * η ^ 2 / 2)))).congr
      (ae_of_all _ fun ω ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have hfg_int : Integrable
      ((fun ω ↦ Real.exp (η * S n ω)) * (fun ω ↦ Real.exp (η * (X n ω - μ)))) P :=
    ((hsubG (n + 1)).integrable_exp_mul η).congr
      (ae_of_all _ fun ω ↦ by simp [S, centeredPartialSum_succ, mul_add, Real.exp_add])
  have hscale : ∫ ω in A, Real.exp (η * S (n + 1) ω - ((n + 1 : ℕ) : ℝ) * η ^ 2 / 2) ∂P =
      Real.exp (-(((n + 1 : ℕ) : ℝ) * η ^ 2 / 2)) *
        ∫ ω in A, P[(fun ω' ↦ Real.exp (η * S n ω')) *
          (fun ω' ↦ Real.exp (η * (X n ω' - μ))) | ℱ n] ω ∂P := by
    have heq1 : ∫ ω in A, Real.exp (η * S (n + 1) ω - ((n + 1 : ℕ) : ℝ) * η ^ 2 / 2) ∂P =
        Real.exp (-(((n + 1 : ℕ) : ℝ) * η ^ 2 / 2)) *
          ∫ ω in A, ((fun ω' ↦ Real.exp (η * S n ω')) *
            (fun ω' ↦ Real.exp (η * (X n ω' - μ)))) ω ∂P := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hAm fun ω _ ↦ ?_
      simp only [S, centeredPartialSum_succ, Pi.mul_apply, mul_add, ← Real.exp_add]
      congr 1; ring
    rw [heq1, ← setIntegral_condExp (ℱ.le n) hfg_int hA]
  rw [hfactor, integral_sub hint1.integrableOn (integrableOn_const (measure_ne_top P A)), hscale]

/-- Shared one-step set-integral factorization at time `n`. -/
private theorem setIntegral_gaussianMixtureIntegrand_eq_scaled
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℝ} {n : ℕ} {κ : ℝ} (hsubG : HasSubgaussianMGF (S n) n P)
    {A : Set Ω} (hAm : MeasurableSet[mΩ] A) (η : ℝ) :
    ∫ ω in A, gaussianMixtureIntegrand (S n ω) (n : ℝ) κ η ∂P =
      ((Real.exp (-(((n + 1 : ℕ) : ℝ) * η ^ 2 / 2)) *
          ∫ ω in A, Real.exp (η * S n ω) * Real.exp (η ^ 2 / 2) ∂P) -
        ∫ _ in A, (1 : ℝ) ∂P) * (Real.exp (-η ^ 2 * κ ^ 2 / 2) / |η|) := by
  have hint : Integrable (fun ω ↦ Real.exp (η * S n ω - (n : ℝ) * η ^ 2 / 2)) P :=
    ((hsubG.integrable_exp_mul η).const_mul (Real.exp (-(n : ℝ) * η ^ 2 / 2))).congr
      (ae_of_all _ fun ω ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have hfactor : ∫ ω in A, gaussianMixtureIntegrand (S n ω) (n : ℝ) κ η ∂P =
      (∫ ω in A, (Real.exp (η * S n ω - (n : ℝ) * η ^ 2 / 2) - 1) ∂P) *
        (Real.exp (-η ^ 2 * κ ^ 2 / 2) / |η|) := by
    rw [← integral_mul_const]
    exact setIntegral_congr_fun hAm fun ω _ ↦ by simp [gaussianMixtureIntegrand_def, mul_div_assoc]
  have hscale : Real.exp (-(((n + 1 : ℕ) : ℝ) * η ^ 2 / 2)) *
      ∫ ω in A, Real.exp (η * S n ω) * Real.exp (η ^ 2 / 2) ∂P =
      ∫ ω in A, Real.exp (η * S n ω - (n : ℝ) * η ^ 2 / 2) ∂P := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hAm fun ω _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hfactor, integral_sub hint.integrableOn (integrableOn_const (measure_ne_top P A)), hscale]

/-- Conditional-MGF supermartingale theorem for `scaledGaussianMixtureProcess κ` (`0 < κ`) on an
arbitrary filtered probability space. -/
theorem supermartingale_scaledGaussianMixtureProcess_of_condExp_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {μ κ : ℝ} (hκ : 0 < κ)
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_int : ∀ i (η : ℝ), Integrable (fun ω ↦ Real.exp (η * (X i ω - μ))) P)
    (hX_cond : ∀ i (η : ℝ),
      P[fun ω ↦ Real.exp (η * (X i ω - μ)) | ℱ i] ≤ᵐ[P] fun _ ↦ Real.exp (η ^ 2 / 2)) :
    Supermartingale (scaledGaussianMixtureProcess κ (centeredPartialSum X μ)) ℱ P := by
  let S := centeredPartialSum X μ
  have hadpS : StronglyAdapted ℱ S := stronglyAdapted_centeredPartialSum hX_meas μ
  have hsubG : ∀ n, HasSubgaussianMGF (S n) n P :=
    hasSubgaussianMGF_centeredPartialSum_of_condExp_le hX_meas hX_int hX_cond
  have hadp : StronglyAdapted ℱ (scaledGaussianMixtureProcess κ S) := by
    intro n; rw [funext (scaledGaussianMixtureProcess_eq hκ S n)]
    exact ((measurable_erfPotential.comp
      ((measurable_centeredPartialSum hX_meas μ n).div_const _)).sub_const _).stronglyMeasurable
  have hprod : ∀ n, Integrable
      (fun p : ℝ × Ω ↦ gaussianMixtureIntegrand (S n p.2) (n : ℝ) κ p.1) (volume.prod P) :=
    fun n ↦ integrable_prod_gaussianMixtureIntegrand hκ (hsubG n)
  have hint : ∀ n, Integrable (scaledGaussianMixtureProcess κ S n) P := by
    intro n
    refine (((hprod n).swap.integral_prod_left).const_mul (1 / Real.sqrt (2 * Real.pi))).congr
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Function.comp_apply, Prod.swap]
    rw [scaledGaussianMixtureProcess_def, scaledGaussianMixtureKernel_def]
    congr 2; ext η; rw [gaussianMixtureIntegrand_def]; ring_nf
  refine supermartingale_of_setIntegral_succ_le hadp hint fun n A hA ↦ ?_
  have hAm : MeasurableSet[mΩ] A := ℱ.le n A hA
  have hprodA : ∀ m, Integrable
      (Function.uncurry fun η ω ↦ gaussianMixtureIntegrand (S m ω) (m : ℝ) κ η)
      (volume.prod (P.restrict A)) :=
    fun m ↦ (hprod m).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  change ∫ ω in A, scaledGaussianMixtureKernel κ (S (n + 1) ω) (n + 1) ∂P ≤
    ∫ ω in A, scaledGaussianMixtureKernel κ (S n ω) n ∂P
  rw [setIntegral_scaledGaussianMixtureProcess_eq hκ (hsubG (n + 1)) A,
    setIntegral_scaledGaussianMixtureProcess_eq hκ (hsubG n) A]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (hprodA (n + 1)).integral_prod_left (hprodA n).integral_prod_left fun η ↦ ?_)
    (by positivity)
  rw [setIntegral_gaussianMixtureIntegrand_succ_eq_condExp hsubG hA η,
    setIntegral_gaussianMixtureIntegrand_eq_scaled (hsubG n) hAm η]
  refine mul_le_mul_of_nonneg_right (sub_le_sub_right
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)) _) (by positivity)
  have hf_meas : StronglyMeasurable[ℱ n] (fun ω ↦ Real.exp (η * S n ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable ((hadpS n).const_mul η)
  have hfg_int : Integrable
      ((fun ω ↦ Real.exp (η * S n ω)) * (fun ω ↦ Real.exp (η * (X n ω - μ)))) P :=
    ((hsubG (n + 1)).integrable_exp_mul η).congr
      (ae_of_all _ fun ω ↦ by simp [S, centeredPartialSum_succ, mul_add, Real.exp_add])
  have hcond_le : P[(fun ω ↦ Real.exp (η * S n ω)) * (fun ω ↦ Real.exp (η * (X n ω - μ))) | ℱ n]
      ≤ᵐ[P] fun ω ↦ Real.exp (η * S n ω) * Real.exp (η ^ 2 / 2) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hf_meas hfg_int (hX_int n η),
      hX_cond n η] with ω hω1 hω2
    simp only [Pi.mul_apply] at hω1; rw [hω1]
    exact mul_le_mul_of_nonneg_left hω2 (Real.exp_nonneg _)
  exact setIntegral_mono_ae integrable_condExp.integrableOn
    (((hsubG n).integrable_exp_mul η).mul_const _).integrableOn hcond_le

/-- Conditional-MGF supermartingale theorem for `gaussianMixtureProcess` on an arbitrary filtered
probability space. -/
theorem supermartingale_gaussianMixtureProcess_of_condExp_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_int : ∀ i (η : ℝ), Integrable (fun ω ↦ Real.exp (η * (X i ω - μ))) P)
    (hX_cond : ∀ i (η : ℝ),
      P[fun ω ↦ Real.exp (η * (X i ω - μ)) | ℱ i] ≤ᵐ[P] fun _ ↦ Real.exp (η ^ 2 / 2)) :
    Supermartingale (gaussianMixtureProcess (centeredPartialSum X μ)) ℱ P := by
  rw [← scaledGaussianMixtureProcess_one]
  exact supermartingale_scaledGaussianMixtureProcess_of_condExp_le zero_lt_one hX_meas hX_int
    hX_cond

/-- Specialization to Mathlib's `HasCondSubgaussianMGF` predicate on standard Borel spaces. -/
theorem supermartingale_gaussianMixtureProcess_of_hasCondSubgaussianMGF
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_subG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (fun ω ↦ X i ω - μ) 1 P) :
    Supermartingale (gaussianMixtureProcess (centeredPartialSum X μ)) ℱ P := by
  refine supermartingale_gaussianMixtureProcess_of_condExp_le hX_meas
    (fun i η ↦ (hX_subG i).integrable_exp_mul η) fun i η ↦ ?_
  filter_upwards [(hX_subG i).ae_condExp_le η] with ω hω; simpa using hω

/-- Conditional-MGF martingale theorem for `scaledGaussianMixtureProcess κ` (`0 < κ`) when each
increment has exact unit-Gaussian conditional MGF `exp(η^2 / 2)`. -/
theorem martingale_scaledGaussianMixtureProcess_of_condExp_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {μ κ : ℝ} (hκ : 0 < κ)
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_int : ∀ i (η : ℝ), Integrable (fun ω ↦ Real.exp (η * (X i ω - μ))) P)
    (hX_cond : ∀ i (η : ℝ),
      P[fun ω ↦ Real.exp (η * (X i ω - μ)) | ℱ i] =ᵐ[P] fun _ ↦ Real.exp (η ^ 2 / 2)) :
    Martingale (scaledGaussianMixtureProcess κ (centeredPartialSum X μ)) ℱ P := by
  let S := centeredPartialSum X μ
  have hsup := supermartingale_scaledGaussianMixtureProcess_of_condExp_le hκ hX_meas hX_int
    (fun i η ↦ (hX_cond i η).le)
  have hadpS : StronglyAdapted ℱ S := stronglyAdapted_centeredPartialSum hX_meas μ
  have hsubG : ∀ n, HasSubgaussianMGF (S n) n P :=
    hasSubgaussianMGF_centeredPartialSum_of_condExp_le hX_meas hX_int (fun i η ↦ (hX_cond i η).le)
  refine martingale_of_setIntegral_eq_succ hsup.stronglyAdapted hsup.integrable fun n A hA ↦ ?_
  have hAm : MeasurableSet[mΩ] A := ℱ.le n A hA
  change ∫ ω in A, scaledGaussianMixtureKernel κ (S n ω) n ∂P =
    ∫ ω in A, scaledGaussianMixtureKernel κ (S (n + 1) ω) (n + 1) ∂P
  rw [setIntegral_scaledGaussianMixtureProcess_eq hκ (hsubG n) A,
    setIntegral_scaledGaussianMixtureProcess_eq hκ (hsubG (n + 1)) A]
  congr 1; refine integral_congr_ae (ae_of_all _ fun η ↦ ?_); dsimp only
  rw [setIntegral_gaussianMixtureIntegrand_eq_scaled (hsubG n) hAm η,
    setIntegral_gaussianMixtureIntegrand_succ_eq_condExp hsubG hA η]
  congr 3
  have hf_meas : StronglyMeasurable[ℱ n] (fun ω ↦ Real.exp (η * S n ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable ((hadpS n).const_mul η)
  have hfg_int : Integrable
      ((fun ω ↦ Real.exp (η * S n ω)) * (fun ω ↦ Real.exp (η * (X n ω - μ)))) P :=
    ((hsubG (n + 1)).integrable_exp_mul η).congr
      (ae_of_all _ fun ω ↦ by simp [S, centeredPartialSum_succ, mul_add, Real.exp_add])
  have hcond_eq : P[(fun ω ↦ Real.exp (η * S n ω)) * (fun ω ↦ Real.exp (η * (X n ω - μ))) | ℱ n]
      =ᵐ[P] fun ω ↦ Real.exp (η * S n ω) * Real.exp (η ^ 2 / 2) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hf_meas hfg_int (hX_int n η),
      hX_cond n η] with ω hω1 hω2
    simp only [Pi.mul_apply] at hω1; rw [hω1, hω2]
  exact (setIntegral_congr_ae hAm (hcond_eq.mono fun ω hω _ ↦ hω)).symm

/-- Independence of `σ(X n)` from `prefixFiltration X hX n` for an independent sequence `X`. -/
private theorem indep_comap_prefixFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (n : ℕ) :
    Indep (MeasurableSpace.comap (X n) inferInstance) (prefixFiltration X hX n) P := by
  suffices Indep (⨆ k ∈ ({n} : Set ℕ), MeasurableSpace.comap (X k) inferInstance)
      (⨆ k ∈ {k | k < n}, MeasurableSpace.comap (X k) inferInstance) P by
    simpa [prefixFiltration_apply] using this
  exact indep_iSup_of_disjoint (fun k ↦ (hX k).comap_le) hindep (by simp)

/-- For an independent sequence `X` of `1`-sub-Gaussian random variables centered at `μ`,
`scaledGaussianMixtureProcess κ (centeredPartialSum X μ)` (`0 < κ`) is a supermartingale with
respect to `prefixFiltration X hX`. -/
theorem supermartingale_scaledGaussianMixtureProcess_of_iIndepFun
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ κ : ℝ} (hκ : 0 < κ) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) 1 P) :
    Supermartingale (scaledGaussianMixtureProcess κ (centeredPartialSum X μ))
      (prefixFiltration X hX) P := by
  refine supermartingale_scaledGaussianMixtureProcess_of_condExp_le hκ
    (fun i ↦ measurable_prefixFiltration_of_lt hX (Nat.lt_succ_self i))
    (fun i η ↦ (hsubG i).integrable_exp_mul η) fun i η ↦ ?_
  have hf_meas : StronglyMeasurable[MeasurableSpace.comap (X i) inferInstance]
      (fun ω ↦ Real.exp (η * (X i ω - μ))) :=
    ((((comap_measurable (X i)).sub_const μ).const_mul η).exp).stronglyMeasurable
  have hcond := condExp_indep_eq (hX i).comap_le ((prefixFiltration X hX).le i) hf_meas
    (indep_comap_prefixFiltration hX hindep i)
  filter_upwards [hcond] with ω hω
  rw [hω]; simpa [mgf] using (hsubG i).mgf_le η

/-- For an independent sequence `X` of `1`-sub-Gaussian random variables centered at `μ`,
`gaussianMixtureProcess (centeredPartialSum X μ)` is a supermartingale with respect to
`prefixFiltration X hX`. -/
theorem supermartingale_gaussianMixtureProcess_of_iIndepFun
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ : ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) 1 P) :
    Supermartingale (gaussianMixtureProcess (centeredPartialSum X μ))
      (prefixFiltration X hX) P := by
  rw [← scaledGaussianMixtureProcess_one]
  exact supermartingale_scaledGaussianMixtureProcess_of_iIndepFun zero_lt_one hX hindep hsubG

/-- Every standard normal random variable (`gaussianReal 0 1`) has a `1`-sub-Gaussian MGF. -/
theorem hasSubgaussianMGF_of_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) P) : HasSubgaussianMGF Y 1 P where
  integrable_exp_mul η := by rw [← mgf_pos_iff, mgf_gaussianReal hY η]; positivity
  mgf_le η := by rw [mgf_gaussianReal hY η]; simp

/-- For an i.i.d. sequence `X` of standard normal random variables (`gaussianReal 0 1`),
`gaussianMixtureProcess (centeredPartialSum X 0)` is an exact martingale with respect to
`prefixFiltration X hX`. -/
theorem martingale_gaussianMixtureProcess_of_gaussianReal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    Martingale (gaussianMixtureProcess (centeredPartialSum X 0)) (prefixFiltration X hX) P := by
  rw [← scaledGaussianMixtureProcess_one]
  refine martingale_scaledGaussianMixtureProcess_of_condExp_eq zero_lt_one
    (fun i ↦ measurable_prefixFiltration_of_lt hX (Nat.lt_succ_self i))
    (fun i η ↦ by simpa using (hasSubgaussianMGF_of_gaussianReal (hLaw i)).integrable_exp_mul η)
    fun i η ↦ ?_
  have hf_meas : StronglyMeasurable[MeasurableSpace.comap (X i) inferInstance]
      (fun ω ↦ Real.exp (η * (X i ω - 0))) :=
    ((((comap_measurable (X i)).sub_const 0).const_mul η).exp).stronglyMeasurable
  have hcond := condExp_indep_eq (hX i).comap_le ((prefixFiltration X hX).le i) hf_meas
    (indep_comap_prefixFiltration hX hindep i)
  filter_upwards [hcond] with ω hω
  rw [hω]; simpa [mgf] using mgf_gaussianReal (hLaw i) η

/-- Consequently, for an i.i.d. sequence `X` of standard normal random variables,
`gaussianMixtureProcess (centeredPartialSum X 0)` is also a supermartingale. -/
theorem supermartingale_gaussianMixtureProcess_of_gaussianReal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    Supermartingale (gaussianMixtureProcess (centeredPartialSum X 0)) (prefixFiltration X hX) P :=
  (martingale_gaussianMixtureProcess_of_gaussianReal hX hindep hLaw).supermartingale

/-- Almost-everywhere modification wrapper: if `X` is an independent sequence with
`HasSubgaussianMGF (fun ω ↦ X i ω - μ) 1 P` (requiring only `AEMeasurable`), there exists a
filtration `ℱ` and a `Supermartingale` `M` starting at `0` agreeing `P`-a.s. with
`gaussianMixtureProcess (centeredPartialSum X μ)`. -/
theorem exists_supermartingale_ae_eq_gaussianMixtureProcess_of_iIndepFun
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ : ℝ} (hindep : iIndepFun X P)
    (hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ X i ω - μ) 1 P) :
    ∃ (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ),
      Supermartingale M ℱ P ∧ (∀ ω, M 0 ω = 0) ∧
      (∀ (n : ℕ) ω, -(Real.log (1 + (n : ℝ)) / Real.sqrt (2 * Real.pi)) ≤ M n ω) ∧
      (∀ᵐ ω ∂P, ∀ n, M n ω = gaussianMixtureProcess (centeredPartialSum X μ) n ω) := by
  have hX_ae : ∀ i, AEMeasurable (X i) P := fun i ↦ by
    simpa using (hsubG i).aemeasurable.add_const μ
  let X' : ℕ → Ω → ℝ := fun i ↦ (hX_ae i).mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ (hX_ae i).measurable_mk
  have hX_eq : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hX_ae i).ae_eq_mk
  have hindep' : iIndepFun X' P := hindep.congr hX_eq
  have hsubG' : ∀ i, HasSubgaussianMGF (fun ω ↦ X' i ω - μ) 1 P := fun i ↦
    (hsubG i).congr ((hX_eq i).mono fun ω hω ↦ by dsimp only; rw [hω])
  refine ⟨prefixFiltration X' hX'_meas, gaussianMixtureProcess (centeredPartialSum X' μ),
    supermartingale_gaussianMixtureProcess_of_iIndepFun hX'_meas hindep' hsubG',
    gaussianMixtureProcess_centeredPartialSum_zero X' μ,
    gaussianMixtureProcess_ge (centeredPartialSum X' μ), ?_⟩
  have hX_all : ∀ᵐ ω ∂P, ∀ i, X i ω = X' i ω := ae_all_iff.mpr hX_eq
  filter_upwards [hX_all] with ω hω n
  have hsum : centeredPartialSum X' μ n ω = centeredPartialSum X μ n ω := by
    rw [centeredPartialSum_def, centeredPartialSum_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
  simp [gaussianMixtureProcess_def, hsum]

/-- At time `0`, the expectation of `gaussianMixtureProcess (centeredPartialSum X μ) 0` is `0`. -/
theorem integral_gaussianMixtureProcess_centeredPartialSum_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (X : ℕ → Ω → ℝ) (μ : ℝ) :
    ∫ ω, gaussianMixtureProcess (centeredPartialSum X μ) 0 ω ∂P = 0 := by simp

end Papers.arxiv_2502_16019
