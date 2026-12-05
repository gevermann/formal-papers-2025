module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.WeylFourier
public import PaperLib.Probability.Distributions.MittagLeffler
public import Mathlib.Analysis.Convolution
public import TauCeti.Probability.Distributions.Stable.PDF

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# CTRW Jump-Count Renewal Series and Space-Fractional Green Functions

Formalizes Sections 3.0, 3.1, and 3.2 of Cypres Verbeeck and Nikolaos Sfakianakis,
*"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems"*
(`arXiv:2503.13096v1`):

1. **Continuous-time random walk (CTRW) jump-count series and renewal laws (Sections 3.0–3.1)**:
   iterated measure and density convolutions, the CTRW series law and its characteristic-function
   power series, exponential waiting-time survival and Poisson jump-count probabilities (mean
   $\mu t$ and compound Poisson characteristic function), and Mittag-Leffler waiting-time survival
   and fractional Poisson jump-count probabilities (Prabhakar representation, Taylor-series
   normalization, reduction to the Poisson law at $\beta = 1$, and renewal Laplace transform).
2. **Space-time and space-fractional Green functions (Section 3.2)**:
   Fourier-inversion representations of the reduced and space-time fractional Green functions with
   exact Hurst scaling $G_{\alpha, \beta}^\theta(x, t) = t^{-\beta / \alpha}
   K_{\alpha, \beta}^\theta(x / t^{\beta / \alpha})$, specialization at $\beta = 1$, $\theta = 0$
   to symmetric $\alpha$-stable densities and measures, Gaussian recovery at $\alpha = 2$ with
   variance $2 t$, and angular Fourier transform of $G_{\alpha, 1}^0 * \varphi_0$ for integrable
   initial data $\varphi_0 \in L^1(\mathbb{R})$.

## Main declarations

* `Papers.«arxiv-2503.13096».iteratedMeasureConv`, `Papers.«arxiv-2503.13096».ctrwSeriesMeasure`,
  `Papers.«arxiv-2503.13096».iteratedDensityConv`, `Papers.«arxiv-2503.13096».ctrwSeriesDensity`:
  iterated jump convolutions and CTRW jump-count series laws
  (`isProbabilityMeasure_ctrwSeriesMeasure`, `charFun_ctrwSeriesMeasure`).
* `Papers.«arxiv-2503.13096».poissonJumpProb`: Poisson jump-count probabilities
  (`hasSum_poissonJumpProb`, `tsum_mul_poissonJumpProb`,
  `charFun_ctrwSeriesMeasure_poissonJumpProb`).
* `Papers.«arxiv-2503.13096».mittagLefflerJumpProb`: Mittag-Leffler fractional jump-count
  probabilities (`mittagLefflerMeasure_one_Ioi`, `mittagLefflerJumpProb_eq_prabhakar`,
  `hasSum_mittagLefflerJumpProb`, `mittagLefflerJumpProb_one`,
  `mittagLefflerJumpProb_one_eq_poissonJumpProb`, `realLaplaceTransform_mittagLefflerJumpProb`).
* `Papers.«arxiv-2503.13096».reducedGreenFourier`,
  `Papers.«arxiv-2503.13096».spaceTimeGreenFourier`, `Papers.«arxiv-2503.13096».symmetricLevyPDF`,
  `Papers.«arxiv-2503.13096».spaceFracGreenPDF`, `Papers.«arxiv-2503.13096».spaceFracSolution`:
  fractional Green functions, Hurst scaling (`spaceTimeGreenFourier_eq_scaling`,
  `spaceFracGreenPDF_eq_scaling`), Gaussian specialization (`spaceFracGreenPDF_two`,
  `integral_sq_mul_spaceFracGreenPDF_two`), and Cauchy-problem Fourier multiplier
  (`angularFourier_spaceFracSolution`).

## Source correspondence

* `\label{sec:fractSDE}`, `\label{seriesp}` (`ex_article.tex`, lines 835–901):
  `iteratedMeasureConv`, `ctrwSeriesMeasure`, `iteratedDensityConv`, `ctrwSeriesDensity`,
  `isProbabilityMeasure_ctrwSeriesMeasure`, `charFun_ctrwSeriesMeasure`,
  `integral_Ioi_exp_waiting`, `poissonJumpProb`, `hasSum_poissonJumpProb`,
  `tsum_mul_poissonJumpProb`, `charFun_ctrwSeriesMeasure_poissonJumpProb`,
  `mittagLefflerMeasure_one_Ioi`, `mittagLefflerJumpProb`, `mittagLefflerJumpProb_eq_prabhakar`,
  `hasSum_mittagLefflerJumpProb`, `hasSum_mittagLefflerJumpProb_mul_pow`,
  `mittagLefflerOne_one_neg`, `mittagLefflerJumpProb_one`,
  `mittagLefflerJumpProb_one_eq_poissonJumpProb`, `realLaplaceTransform_mittagLefflerJumpProb`.
* `\label{distrXti}`, `\label{fraccauchy}`–`\label{LevyPdf}` (`ex_article.tex`, lines 908–982):
  `reducedGreenFourier`, `spaceTimeGreenFourier`, `spaceTimeGreenFourier_eq_scaling`,
  `symmetricLevyPDF`, `spaceFracGreenPDF`, `spaceFracGreenPDF_eq_scaling`,
  `charFun_spaceFracGreenMeasure`, `spaceFracGreenPDF_two`,
  `integral_sq_mul_spaceFracGreenPDF_two`, `spaceFracSolution`,
  `angularFourier_spaceFracSolution`.

## Formalization notes

* Line 961 (`\label{Gausspdf}`) writes the subscript $G_{2, 0}^0$ in place of $G_{2, 1}^0$ within
  the $\beta = 1$, $\alpha = 2$, $\theta = 0$ space-fractional paragraph (`spaceFracGreenPDF_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Filter MeasureTheory ProbabilityTheory Set
open scoped Convolution ContDiff ENNReal InnerProductSpace NNReal Nat Real Topology

/-! ### Section 3.0 & 3.1: CTRW Jump-Count Series, Poisson and Mittag-Leffler Renewal Laws -/

section CTRWSeries

/-- Iterated additive convolution $\mu^{*n}$ of a jump measure $\mu$ on $\mathbb{R}$
($\mu^{*0} = \delta_0$, $\mu^{*(n + 1)} = \mu^{*n} * \mu$). -/
def iteratedMeasureConv (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => iteratedMeasureConv μ n ∗ μ

lemma iteratedMeasureConv_def (μ : Measure ℝ) (n : ℕ) :
    iteratedMeasureConv μ n = Nat.rec (Measure.dirac 0) (fun _ ν ↦ ν ∗ μ) n := by
  induction n with | zero => rfl | succ _ ih => exact congrArg (· ∗ μ) ih

@[simp, grind =]
theorem iteratedMeasureConv_zero (μ : Measure ℝ) : iteratedMeasureConv μ 0 = Measure.dirac 0 := by
  rfl

@[simp, grind =]
theorem iteratedMeasureConv_succ (μ : Measure ℝ) (n : ℕ) :
    iteratedMeasureConv μ (n + 1) = iteratedMeasureConv μ n ∗ μ := by rfl

/-- Identification of `iteratedMeasureConv` with `MeasureTheory.Measure.convolutionPower`. -/
theorem iteratedMeasureConv_eq_convolutionPower (μ : Measure ℝ) (n : ℕ) :
    iteratedMeasureConv μ n = μ.convolutionPower n := by
  induction n with
  | zero => rw [iteratedMeasureConv_zero, Measure.convolutionPower_zero]
  | succ n ih => rw [iteratedMeasureConv_succ, Measure.convolutionPower_succ, ih]

/-- CTRW spatial position law $\sum_{n=0}^\infty P(n)\,\mu^{*n}$ mixing $n$-fold jump convolutions
against jump-count probabilities $P : \mathbb{N} \to \mathbb{R}$. -/
def ctrwSeriesMeasure (P : ℕ → ℝ) (μ : Measure ℝ) : Measure ℝ :=
  Measure.sum fun n ↦ ENNReal.ofReal (P n) • iteratedMeasureConv μ n

lemma ctrwSeriesMeasure_def (P : ℕ → ℝ) (μ : Measure ℝ) :
    ctrwSeriesMeasure P μ =
      Measure.sum fun n ↦ ENNReal.ofReal (P n) • iteratedMeasureConv μ n := by rfl

@[simp, grind =]
theorem ctrwSeriesMeasure_apply (P : ℕ → ℝ) (μ : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ctrwSeriesMeasure P μ s = ∑' n : ℕ, ENNReal.ofReal (P n) * iteratedMeasureConv μ n s := by
  rw [ctrwSeriesMeasure_def, Measure.sum_apply _ hs]; simp_rw [_root_.smul_apply, smul_eq_mul]

/-- Iterated $L^1$ function convolution starting from initial density $p_0$ and convolving $n$ times
on the right with single-jump density $w$. -/
def iteratedDensityConv (p₀ w : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => p₀
  | n + 1 => iteratedDensityConv p₀ w n ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] w

lemma iteratedDensityConv_def (p₀ w : ℝ → ℝ) (n : ℕ) :
    iteratedDensityConv p₀ w n =
      Nat.rec p₀ (fun _ f ↦ f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] w) n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (· ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] w) ih

@[simp, grind =]
theorem iteratedDensityConv_zero (p₀ w : ℝ → ℝ) : iteratedDensityConv p₀ w 0 = p₀ := by rfl

@[simp, grind =]
theorem iteratedDensityConv_succ (p₀ w : ℝ → ℝ) (n : ℕ) :
    iteratedDensityConv p₀ w (n + 1) =
      iteratedDensityConv p₀ w n ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] w := by rfl

/-- CTRW spatial density series $p(x) = \sum_{n=0}^\infty P(n)\,(p_0 * w^{*n})(x)$. -/
def ctrwSeriesDensity (P : ℕ → ℝ) (p₀ w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, P n * iteratedDensityConv p₀ w n x

lemma ctrwSeriesDensity_def (P : ℕ → ℝ) (p₀ w : ℝ → ℝ) (x : ℝ) :
    ctrwSeriesDensity P p₀ w x = ∑' n : ℕ, P n * iteratedDensityConv p₀ w n x := by rfl

@[simp, grind =]
theorem ctrwSeriesDensity_apply (P : ℕ → ℝ) (p₀ w : ℝ → ℝ) (x : ℝ) :
    ctrwSeriesDensity P p₀ w x = ∑' n : ℕ, P n * iteratedDensityConv p₀ w n x := by rfl

/-- Every iterated convolution of $L^1(\mathbb{R})$ functions $p_0, w$ remains integrable. -/
theorem integrable_iteratedDensityConv {p₀ w : ℝ → ℝ} (hp₀ : Integrable p₀ volume)
    (hw : Integrable w volume) (n : ℕ) : Integrable (iteratedDensityConv p₀ w n) volume := by
  induction n with
  | zero => exact hp₀
  | succ _ ih => exact ih.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hw

/-- If $P(n) \ge 0$ with $\sum_{n=0}^\infty P(n) = 1$ and $\mu$ is a probability measure on
$\mathbb{R}$, then `ctrwSeriesMeasure P μ` is a probability measure. -/
theorem isProbabilityMeasure_ctrwSeriesMeasure {P : ℕ → ℝ} {μ : Measure ℝ}
    (hP_nn : ∀ n, 0 ≤ P n) (hP_sum : HasSum P 1) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (ctrwSeriesMeasure P μ) where
  measure_univ := by
    have hprob (n : ℕ) : iteratedMeasureConv μ n univ = 1 := by
      rw [iteratedMeasureConv_eq_convolutionPower]; exact measure_univ
    rw [ctrwSeriesMeasure_apply P μ MeasurableSet.univ]; simp_rw [hprob, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hP_nn hP_sum.summable, hP_sum.tsum_eq, ENNReal.ofReal_one]

/-- Characteristic function of the CTRW series law: when $P(n) \ge 0$, $\sum_{n=0}^\infty P(n) = 1$,
and $\mu$ is a probability measure, $\widehat{\mu_{\mathrm{CTRW}}}(k) =
\sum_{n=0}^\infty P(n)\,\widehat{\mu}(k)^n$. -/
theorem charFun_ctrwSeriesMeasure {P : ℕ → ℝ} {μ : Measure ℝ}
    (hP_nn : ∀ n, 0 ≤ P n) (hP_sum : HasSum P 1) [IsProbabilityMeasure μ] (k : ℝ) :
    charFun (ctrwSeriesMeasure P μ) k = ∑' n : ℕ, (P n : ℂ) * charFun μ k ^ n := by
  let _ := isProbabilityMeasure_ctrwSeriesMeasure hP_nn hP_sum (μ := μ)
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (⟪x, k⟫_ℝ * Complex.I))
      (ctrwSeriesMeasure P μ) := Integrable.of_bound
    (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun _ ↦ by
      rw [Complex.norm_exp]; simp)
  rw [charFun_apply]; rw [ctrwSeriesMeasure_def] at hint ⊢; rw [integral_sum_measure hint]
  exact tsum_congr fun n ↦ by rw [integral_smul_measure, ← charFun_apply,
    iteratedMeasureConv_eq_convolutionPower, Measure.charFun_convolutionPower,
    ENNReal.toReal_ofReal (hP_nn n), Complex.real_smul]

/-- Survival probability of the exponential waiting-time density $\eta(\tau) = \mu \mathrm{e}^{-\mu
\tau}$ ($\mu > 0$): $\int_t^\infty \mu \mathrm{e}^{-\mu \tau}\,\mathrm{d}\tau =
\mathrm{e}^{-\mu t}$. -/
theorem integral_Ioi_exp_waiting {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    ∫ τ in Ioi t, μ * Real.exp (-μ * τ) = Real.exp (-μ * t) := by
  have hderiv : ∀ τ ∈ Ici t,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-μ * x)) (μ * Real.exp (-μ * τ)) τ := fun τ _ ↦
    ((((hasDerivAt_id τ).const_mul (-μ)).exp).neg).congr_deriv (by dsimp only [id_eq]; ring)
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-μ * x)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -0 by ring]
    refine Filter.Tendsto.neg (Real.tendsto_exp_atBot.comp ?_)
    exact (tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop hμ tendsto_id)).congr fun _ ↦ by
        dsimp only [Function.comp_apply, id_eq]; ring
  linarith [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun _ _ ↦ mul_nonneg hμ.le (Real.exp_pos _).le) htend]

/-- Poisson jump-count probability $P(n, t) = \mathrm{Po}(\max(\mu t, 0))(\{n\})$. -/
def poissonJumpProb (μ t : ℝ) (n : ℕ) : ℝ := (poissonMeasure (Real.toNNReal (μ * t))).real {n}

lemma poissonJumpProb_def (μ t : ℝ) (n : ℕ) :
    poissonJumpProb μ t n = (poissonMeasure (Real.toNNReal (μ * t))).real {n} := by rfl

@[simp, grind =]
theorem poissonJumpProb_apply (μ t : ℝ) (n : ℕ) :
    poissonJumpProb μ t n =
      Real.exp (-(Real.toNNReal (μ * t) : ℝ)) * (Real.toNNReal (μ * t) : ℝ) ^ n / n ! := by
  rw [poissonJumpProb_def, poissonMeasure_real_singleton]

/-- Closed form $P(n, t) = \frac{(\mu t)^n}{n!}\mathrm{e}^{-\mu t}$ when $\mu, t \ge 0$. -/
theorem poissonJumpProb_of_nonneg {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) (n : ℕ) :
    poissonJumpProb μ t n = (μ * t) ^ n / (n ! : ℝ) * Real.exp (-μ * t) := by
  rw [poissonJumpProb_apply, Real.coe_toNNReal _ (mul_nonneg hμ ht)]; ring_nf

/-- Nonnegativity of `poissonJumpProb`. -/
theorem poissonJumpProb_nonneg (μ t : ℝ) (n : ℕ) : 0 ≤ poissonJumpProb μ t n := by
  rw [poissonJumpProb_apply]; positivity

/-- Normalization $\sum_{n=0}^\infty P(n, t) = 1$ of `poissonJumpProb`. -/
theorem hasSum_poissonJumpProb (μ t : ℝ) : HasSum (poissonJumpProb μ t) 1 := by
  rw [show poissonJumpProb μ t = _ from funext (poissonJumpProb_apply μ t)]
  exact hasSum_one_poissonMeasure (Real.toNNReal (μ * t))

/-- Summability of the first-moment series $\sum_{n=0}^\infty n\,P(n, t)$. -/
theorem summable_mul_poissonJumpProb (μ t : ℝ) :
    Summable fun n : ℕ ↦ (n : ℝ) * poissonJumpProb μ t n := by
  let r : ℝ≥0 := Real.toNNReal (μ * t)
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) :=
    (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one).congr
      (ae_of_all _ fun n ↦ Real.rpow_one (n : ℝ))
  rw [integrable_poissonMeasure_iff] at hint
  exact hint.congr fun n ↦ by
    rw [poissonJumpProb_apply, Real.norm_of_nonneg n.cast_nonneg, mul_comm]

/-- Expected number of jumps $\sum_{n=0}^\infty n\,P(n, t) = \mu t$ for $\mu, t \ge 0$. -/
theorem tsum_mul_poissonJumpProb {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    (∑' n : ℕ, (n : ℝ) * poissonJumpProb μ t n) = μ * t := by
  let r : ℝ≥0 := Real.toNNReal (μ * t)
  have hmean := TauCeti.Probability.integral_natCast_poissonMeasure r
  rw [integral_poissonMeasure r (fun n : ℕ ↦ (n : ℝ))] at hmean
  simp only [smul_eq_mul] at hmean
  calc (∑' n : ℕ, (n : ℝ) * poissonJumpProb μ t n)
      = ∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ)) * (n : ℝ) :=
        tsum_congr fun n ↦ by rw [poissonJumpProb_apply, mul_comm]
    _ = (r : ℝ) := hmean
    _ = μ * t := Real.coe_toNNReal _ (mul_nonneg hμ ht)

/-- The CTRW series measure with Poisson jump counts coincides with `compoundPoissonMeasure`. -/
theorem ctrwSeriesMeasure_poissonJumpProb_eq_compoundPoissonMeasure (μ t : ℝ) (μ_w : Measure ℝ) :
    ctrwSeriesMeasure (poissonJumpProb μ t) μ_w =
      TauCeti.Probability.compoundPoissonMeasure (Real.toNNReal (μ * t)) μ_w := by
  rw [ctrwSeriesMeasure_def, TauCeti.Probability.compoundPoissonMeasure_eq_sum]
  congr 1; ext n; rw [poissonJumpProb_apply, iteratedMeasureConv_eq_convolutionPower]

/-- Characteristic function of the Poisson CTRW series law: for $\mu, t \ge 0$ and jump probability
measure $\mu_w$, $\widehat{\mu_{\mathrm{CTRW}}}(k) = \exp(\mu t (\widehat{\mu_w}(k) - 1))$. -/
theorem charFun_ctrwSeriesMeasure_poissonJumpProb {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (μ_w : Measure ℝ) [IsProbabilityMeasure μ_w] (k : ℝ) :
    charFun (ctrwSeriesMeasure (poissonJumpProb μ t) μ_w) k =
      Complex.exp ((μ * t : ℝ) * (charFun μ_w k - 1)) := by
  rw [ctrwSeriesMeasure_poissonJumpProb_eq_compoundPoissonMeasure,
    TauCeti.Probability.charFun_compoundPoissonMeasure, Real.coe_toNNReal _ (mul_nonneg hμ ht)]

/-- Survival probability $\Psi(\tau) = E_\beta(-\tau^\beta)$ of the unit-rate Mittag-Leffler
waiting-time measure `mittagLefflerMeasure β 1` for $\beta \in (0, 1]$ and $\tau \ge 0$. -/
theorem mittagLefflerMeasure_one_Ioi {β τ : ℝ} (hβ : β ∈ Ioc 0 1) (hτ : 0 ≤ τ) :
    mittagLefflerMeasure β 1 (Ioi τ) = ENNReal.ofReal (Real.mittagLefflerOne β (-τ ^ β)) := by
  simpa only [neg_one_mul] using mittagLefflerMeasure_Ioi hβ zero_lt_one hτ

/-- Fractional Poisson (Mittag-Leffler renewal) jump-count expression
$P_\beta(n, t) = \frac{t^{\beta n}}{n!} \left.\frac{\mathrm{d}^n}{\mathrm{d}z^n} E_\beta(z)
\right|_{z = -t^\beta}$. -/
def mittagLefflerJumpProb (β t : ℝ) (n : ℕ) : ℝ :=
  t ^ (β * n) / (n ! : ℝ) * iteratedDeriv n (Real.mittagLefflerOne β) (-t ^ β)

lemma mittagLefflerJumpProb_def (β t : ℝ) (n : ℕ) :
    mittagLefflerJumpProb β t n =
      t ^ (β * n) / (n ! : ℝ) * iteratedDeriv n (Real.mittagLefflerOne β) (-t ^ β) := by rfl

@[simp, grind =]
theorem mittagLefflerJumpProb_zero (β t : ℝ) :
    mittagLefflerJumpProb β t 0 = Real.mittagLefflerOne β (-t ^ β) := by
  rw [mittagLefflerJumpProb_def]; simp [Real.rpow_zero]

private lemma iteratedDeriv_complex_prabhakar {β : ℂ} (hβ : 0 < β.re) (δ γ : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (Complex.prabhakar β δ γ) z =
      (ascPochhammer ℂ n).eval γ * Complex.prabhakar β (β * n + δ) (γ + n) z := by
  induction n generalizing δ γ with
  | zero => simp
  | succ n ih =>
    have hd : deriv (Complex.prabhakar β δ γ) =
        fun w ↦ γ * Complex.prabhakar β (β + δ) (γ + 1) w :=
      funext fun w ↦ (Complex.hasDerivAt_prabhakar hβ δ γ w).deriv
    have hcd : ContDiff ℂ ∞ (Complex.prabhakar β (β + δ) (γ + 1)) :=
      contDiff_iff_contDiffAt.mpr fun w ↦
        (Complex.analyticOnNhd_prabhakar hβ (β + δ) (γ + 1) w (mem_univ w)).contDiffAt
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul γ (hcd.contDiffAt.of_le (by simp)),
      ih (β + δ) (γ + 1), ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rw [show β * (n : ℂ) + (β + δ) = β * ((n + 1 : ℕ) : ℂ) + δ by push_cast; ring,
      show γ + 1 + (n : ℂ) = γ + ((n + 1 : ℕ) : ℂ) by push_cast; ring]; ring

private lemma iteratedDeriv_real_prabhakar {β : ℝ} (hβ : 0 < β) (δ γ : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (Real.prabhakar β δ γ) x =
      (ascPochhammer ℝ n).eval γ * Real.prabhakar β (β * n + δ) (γ + n) x := by
  induction n generalizing δ γ with
  | zero => simp
  | succ n ih =>
    have hd : deriv (Real.prabhakar β δ γ) =
        fun y ↦ γ * Real.prabhakar β (β + δ) (γ + 1) y :=
      funext fun y ↦ (Real.hasDerivAt_prabhakar hβ δ γ y).deriv
    have hcd := (Real.contDiff_prabhakar hβ (β + δ) (γ + 1)).contDiffAt (x := x)
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul γ (hcd.of_le (by simp)),
      ih (β + δ) (γ + 1), ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rw [show β * (n : ℝ) + (β + δ) = β * ((n + 1 : ℕ) : ℝ) + δ by push_cast; ring,
      show γ + 1 + (n : ℝ) = γ + ((n + 1 : ℕ) : ℝ) by push_cast; ring]; ring

/-- The $n$-th derivative of `Real.mittagLefflerOne β` ($\beta > 0$) equals
$n!\,E_{\beta, \beta n + 1}^{n + 1}(x)$. -/
theorem iteratedDeriv_mittagLefflerOne {β : ℝ} (hβ : 0 < β) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (Real.mittagLefflerOne β) x =
      (n ! : ℝ) * Real.prabhakar β (β * n + 1) (n + 1) x := by
  have heq : Real.mittagLefflerOne β = Real.prabhakar β 1 1 :=
    funext fun _ ↦ by rw [Real.mittagLefflerOne_def, Real.prabhakar_one_gamma]
  rw [heq, iteratedDeriv_real_prabhakar hβ 1 1 n x, ascPochhammer_eval_one, add_comm (1 : ℝ)]

/-- Prabhakar representation $P_\beta(n, t) = t^{\beta n} E_{\beta, \beta n + 1}^{n + 1}(-t^\beta)$
for $\beta > 0$. -/
theorem mittagLefflerJumpProb_eq_prabhakar {β : ℝ} (hβ : 0 < β) (t : ℝ) (n : ℕ) :
    mittagLefflerJumpProb β t n =
      t ^ (β * n) * Real.prabhakar β (β * n + 1) (n + 1) (-t ^ β) := by
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [mittagLefflerJumpProb_def, iteratedDeriv_mittagLefflerOne hβ n (-t ^ β)]; field_simp [hfac]

/-- Entire-function generating series $\sum_{n=0}^\infty P_\beta(n, t)\,w^n =
E_\beta(-t^\beta (1 - w))$ for $\beta > 0$, $t \ge 0$, and $w \in \mathbb{C}$. -/
theorem hasSum_mittagLefflerJumpProb_mul_pow {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) (w : ℂ) :
    HasSum (fun n : ℕ ↦ (mittagLefflerJumpProb β t n : ℂ) * w ^ n)
      (Complex.mittagLefflerOne β (-((t ^ β : ℝ) : ℂ) * (1 - w))) := by
  set c : ℂ := ((-t ^ β : ℝ) : ℂ)
  set z : ℂ := c + ((t ^ β : ℝ) : ℂ) * w
  have hent := Complex.differentiable_mittagLefflerOne (α := (β : ℂ)) (by simpa using hβ)
  have htaylor := Complex.hasSum_taylorSeries_of_entire hent c z
  have hz : z = -((t ^ β : ℝ) : ℂ) * (1 - w) := by dsimp only [z, c]; push_cast; ring
  rw [hz] at htaylor
  refine htaylor.congr_fun fun n ↦ ?_
  have hsub : -((t ^ β : ℝ) : ℂ) * (1 - w) - c = ((t ^ β : ℝ) : ℂ) * w := by
    dsimp only [c]; push_cast; ring
  have hpow : (t ^ β) ^ n = t ^ (β * (n : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  have hcd : iteratedDeriv n (Complex.mittagLefflerOne (β : ℂ)) c =
      Complex.ofReal (iteratedDeriv n (Real.mittagLefflerOne β) (-t ^ β)) := by
    have heqC : Complex.mittagLefflerOne (β : ℂ) = Complex.prabhakar (β : ℂ) 1 1 :=
      funext fun _ ↦ by rw [Complex.mittagLefflerOne_def, Complex.prabhakar_one_gamma]
    rw [heqC, iteratedDeriv_complex_prabhakar (by simpa using hβ) 1 1 n c,
      ascPochhammer_eval_one, add_comm (1 : ℂ), iteratedDeriv_mittagLefflerOne hβ n (-t ^ β)]
    dsimp only [c]; push_cast; rfl
  rw [hsub, hcd, mittagLefflerJumpProb_def, smul_eq_mul, smul_eq_mul, mul_pow,
    ← Complex.ofReal_pow, hpow]; push_cast; ring

/-- Normalization $\sum_{n=0}^\infty P_\beta(n, t) = 1$ of `mittagLefflerJumpProb` for $\beta > 0$
and $t \ge 0$. -/
theorem hasSum_mittagLefflerJumpProb {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    HasSum (mittagLefflerJumpProb β t) 1 := by
  refine Complex.hasSum_ofReal.mp ?_
  simpa only [one_pow, mul_one, sub_self, mul_zero, Complex.mittagLefflerOne_zero,
    Complex.ofReal_one] using hasSum_mittagLefflerJumpProb_mul_pow hβ ht 1

/-- At $\beta = 1$, the Mittag-Leffler survival function coincides with $\mathrm{e}^{-t}$. -/
theorem mittagLefflerOne_one_neg (t : ℝ) : Real.mittagLefflerOne 1 (-t) = Real.exp (-t) :=
  Real.mittagLefflerOne_one (-t)

/-- Reduction of `mittagLefflerJumpProb` at $\beta = 1$ to $t^n / n! \cdot \mathrm{e}^{-t}$. -/
theorem mittagLefflerJumpProb_one (t : ℝ) (n : ℕ) :
    mittagLefflerJumpProb 1 t n = t ^ n / (n ! : ℝ) * Real.exp (-t) := by
  have heq : Real.mittagLefflerOne 1 = Real.exp := funext Real.mittagLefflerOne_one
  have hexp : ∀ k x, iteratedDeriv k Real.exp x = Real.exp x := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ _ ih => intro x; rw [iteratedDeriv_succ', Real.deriv_exp, ih]
  rw [mittagLefflerJumpProb_def, one_mul, Real.rpow_natCast, Real.rpow_one, heq, hexp]

/-- For $t \ge 0$, `mittagLefflerJumpProb 1 t` coincides with the unit-rate Poisson law. -/
theorem mittagLefflerJumpProb_one_eq_poissonJumpProb {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    mittagLefflerJumpProb 1 t n = poissonJumpProb 1 t n := by
  rw [mittagLefflerJumpProb_one, poissonJumpProb_of_nonneg zero_le_one ht, one_mul, neg_one_mul]

/-- Renewal Laplace transform $\mathcal{L}[t \mapsto P_\beta(n, t)](s) =
\frac{s^{\beta - 1}}{(s^\beta + 1)^{n + 1}}$ for $\beta > 0$ and $s > 1$. -/
theorem realLaplaceTransform_mittagLefflerJumpProb {β s : ℝ} (hβ : 0 < β) (hs : 1 < s) (n : ℕ) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ mittagLefflerJumpProb β t n) s =
      s ^ (β - 1) / (s ^ β + 1) ^ (n + 1) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hw : |(-1 : ℝ)| < s ^ β := by rw [abs_neg, abs_one]; exact Real.one_lt_rpow hs hβ
  have hlap := LaplaceTransform.realLaplaceTransform_rpow_mul_prabhakar
    (α := β) (β := β * n + 1) (γ := (n : ℝ) + 1) (w := -1)
    hβ (by positivity) (by positivity) hs0 hw
  have hfun : (fun t : ℝ ↦ mittagLefflerJumpProb β t n) =
      fun t : ℝ ↦ t ^ ((β * n + 1) - 1) * Real.prabhakar β (β * n + 1) ((n : ℝ) + 1)
        ((-1 : ℝ) * t ^ β) := by
    ext t; rw [mittagLefflerJumpProb_eq_prabhakar hβ t n]; congr 2 <;> ring
  rw [hfun, hlap, show β * ((n : ℝ) + 1) - (β * (n : ℝ) + 1) = β - 1 by ring,
    show s ^ β - (-1 : ℝ) = s ^ β + 1 by ring, ← Nat.cast_add_one, Real.rpow_natCast]

end CTRWSeries

/-! ### Section 3.2: Space-Time and Space-Fractional Green Functions -/

section GreenFunctions

/-- Reduced space-time fractional Green function $K_{\alpha, \beta}^\theta(u)$ defined by Fourier
inversion of $k \mapsto E_\beta(-|k|^\alpha \mathrm{e}^{\mathrm{i}\,\mathrm{sign}(k)\theta\pi/2})$.
-/
def reducedGreenFourier (α β θ u : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫ k : ℝ, Complex.exp (-Complex.I * k * u) * Complex.mittagLefflerOne β
    (-((|k| ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.sign k * θ * Real.pi / 2)))).re

lemma reducedGreenFourier_def (α β θ u : ℝ) :
    reducedGreenFourier α β θ u = (2 * Real.pi)⁻¹ *
      (∫ k : ℝ, Complex.exp (-Complex.I * k * u) * Complex.mittagLefflerOne β
        (-((|k| ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.sign k * θ * Real.pi / 2)))).re := by
  rfl

/-- Space-time fractional Green function $G_{\alpha, \beta}^\theta(x, t)$ defined by Fourier
inversion of $k \mapsto E_\beta(-|k|^\alpha \mathrm{e}^{\mathrm{i}\,\mathrm{sign}(k)\theta\pi/2}
t^\beta)$. -/
def spaceTimeGreenFourier (α β θ x t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫ k : ℝ, Complex.exp (-Complex.I * k * x) * Complex.mittagLefflerOne β
    (-((|k| ^ α : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.sign k * θ * Real.pi / 2)) * (t ^ β : ℝ))).re

lemma spaceTimeGreenFourier_def (α β θ x t : ℝ) :
    spaceTimeGreenFourier α β θ x t = (2 * Real.pi)⁻¹ *
      (∫ k : ℝ, Complex.exp (-Complex.I * k * x) * Complex.mittagLefflerOne β
        (-((|k| ^ α : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.sign k * θ * Real.pi / 2)) * (t ^ β : ℝ))).re := by rfl

/-- Exact Hurst self-similarity scaling: for $\alpha > 0$, $t > 0$, and $H = \beta / \alpha$,
$G_{\alpha, \beta}^\theta(x, t) = t^{-H} K_{\alpha, \beta}^\theta(x / t^H)$. -/
theorem spaceTimeGreenFourier_eq_scaling {α : ℝ} (hα : 0 < α) (β θ x : ℝ) {t : ℝ} (ht : 0 < t) :
    spaceTimeGreenFourier α β θ x t =
      t ^ (-(β / α)) * reducedGreenFourier α β θ (x / t ^ (β / α)) := by
  set c : ℝ := t ^ (β / α)
  have hc : 0 < c := Real.rpow_pos_of_pos ht (β / α)
  have hc_inv : t ^ (-(β / α)) = c⁻¹ := Real.rpow_neg ht.le (β / α)
  have hc_pow : c ^ α = t ^ β := by
    dsimp only [c]; rw [← Real.rpow_mul ht.le, div_mul_cancel₀ β hα.ne']
  let g : ℝ → ℂ := fun q ↦ Complex.exp (-Complex.I * q * (x / c : ℝ)) *
    Complex.mittagLefflerOne β
      (-((|q| ^ α : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.sign q * θ * Real.pi / 2)))
  have hchg := Measure.integral_comp_mul_left g c
  rw [abs_inv, abs_of_pos hc] at hchg
  have hcongr : (∫ k : ℝ, Complex.exp (-Complex.I * k * x) * Complex.mittagLefflerOne β
      (-((|k| ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.sign k * θ * Real.pi / 2)) * (t ^ β : ℝ))) =
      ∫ k : ℝ, g (c * k) := by
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only [g]
    have hphase : -Complex.I * (c * k : ℝ) * (x / c : ℝ) = -Complex.I * k * x := by
      push_cast; field_simp [hc.ne']
    have hsign : Real.sign (c * k) = Real.sign k := by
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hk), Real.sign_of_neg hk]
      · simp
      · rw [Real.sign_of_pos (mul_pos hc hk), Real.sign_of_pos hk]
    have habs : |c * k| ^ α = |k| ^ α * t ^ β := by
      rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg k), hc_pow, mul_comm]
    rw [Complex.ofReal_mul, Complex.ofReal_div] at *
    rw [hphase, hsign, habs]; push_cast; ring_nf
  rw [spaceTimeGreenFourier_def, reducedGreenFourier_def, hc_inv, hcongr, hchg,
    Complex.smul_re, smul_eq_mul]; ring

/-- Standard symmetric $\alpha$-stable Lévy probability density $L_\alpha^0(x)$. -/
def symmetricLevyPDF (α x : ℝ) : ℝ := TauCeti.Probability.stablePDFReal α 0 1 0 x

lemma symmetricLevyPDF_def (α x : ℝ) :
    symmetricLevyPDF α x = TauCeti.Probability.stablePDFReal α 0 1 0 x := by rfl

/-- Space-fractional Green density $G_{\alpha, 1}^0(x, t)$ as the centered symmetric
$\alpha$-stable density of scale $t^{1 / \alpha}$. -/
def spaceFracGreenPDF (α x t : ℝ) : ℝ :=
  TauCeti.Probability.stablePDFReal α 0 (Real.toNNReal (t ^ (1 / α))) 0 x

lemma spaceFracGreenPDF_def (α x t : ℝ) :
    spaceFracGreenPDF α x t =
      TauCeti.Probability.stablePDFReal α 0 (Real.toNNReal (t ^ (1 / α))) 0 x := by rfl

private lemma stableCharacteristicExponent_zero_skew {α : ℝ} (hα : α ≠ 0) (u : ℝ) :
    TauCeti.Probability.stableCharacteristicExponent α 0 u = ((-|u| ^ α : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [TauCeti.Probability.stableCharacteristicExponent_re hα]
  · rw [TauCeti.Probability.stableCharacteristicExponent_im_eq_mul]; simp

/-- Characteristic function $\mathrm{e}^{-t |k|^\alpha}$ of the space-fractional Green measure
for $\alpha \in (0, 2]$ and $t \ge 0$. -/
theorem charFun_spaceFracGreenMeasure {α t : ℝ} (hα : α ∈ Ioc 0 2) (ht : 0 ≤ t) (k : ℝ) :
    charFun (TauCeti.Probability.stableMeasure α 0 (Real.toNNReal (t ^ (1 / α))) 0) k =
      Complex.exp (-((t * |k| ^ α : ℝ) : ℂ)) := by
  have htpow : 0 ≤ t ^ (1 / α) := Real.rpow_nonneg ht (1 / α)
  rw [TauCeti.Probability.charFun_stableMeasure hα (by simp),
    stableCharacteristicExponent_zero_skew hα.1.ne']
  simp only [zero_mul, Complex.ofReal_zero, zero_add, Complex.ofReal_neg]; congr 2
  rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal _ htpow,
    Real.mul_rpow htpow (abs_nonneg k), ← Real.rpow_mul ht, one_div_mul_cancel hα.1.ne',
    Real.rpow_one]

/-- Identification of `symmetricLevyPDF α` with `reducedGreenFourier α 1 0` for
$\alpha \in (0, 2]$. -/
theorem symmetricLevyPDF_eq_reducedGreenFourier {α : ℝ} (hα : α ∈ Ioc 0 2) (u : ℝ) :
    symmetricLevyPDF α u = reducedGreenFourier α 1 0 u := by
  rw [symmetricLevyPDF_def, TauCeti.Probability.stablePDFReal_eq hα (by simp),
    reducedGreenFourier_def]
  congr 2; refine integral_congr_ae (ae_of_all _ fun k ↦ ?_); dsimp only
  rw [stableCharacteristicExponent_zero_skew hα.1.ne']
  simp only [NNReal.coe_one, one_mul, zero_mul, Complex.ofReal_zero, zero_add, zero_div, mul_zero,
    Complex.exp_zero, mul_one, Complex.ofReal_one, Complex.ofReal_neg, Complex.mittagLefflerOne_one]
  congr 2; ring

/-- Identification of `spaceFracGreenPDF α x t` with `spaceTimeGreenFourier α 1 0 x t` for
$\alpha \in (0, 2]$ and $t > 0$. -/
theorem spaceFracGreenPDF_eq_spaceTimeGreenFourier {α t : ℝ} (hα : α ∈ Ioc 0 2) (ht : 0 < t)
    (x : ℝ) : spaceFracGreenPDF α x t = spaceTimeGreenFourier α 1 0 x t := by
  have htpow : 0 ≤ t ^ (1 / α) := Real.rpow_nonneg ht.le (1 / α)
  rw [spaceFracGreenPDF_def, TauCeti.Probability.stablePDFReal_eq hα (by simp),
    spaceTimeGreenFourier_def]
  congr 2; refine integral_congr_ae (ae_of_all _ fun k ↦ ?_); dsimp only
  rw [stableCharacteristicExponent_zero_skew hα.1.ne']
  have habs : |(Real.toNNReal (t ^ (1 / α)) : ℝ) * k| ^ α = |k| ^ α * t := by
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal _ htpow,
      Real.mul_rpow htpow (abs_nonneg k), ← Real.rpow_mul ht.le, one_div_mul_cancel hα.1.ne',
      Real.rpow_one, mul_comm]
  simp only [zero_mul, Complex.ofReal_zero, zero_add, zero_div, mul_zero, Complex.exp_zero,
    mul_one, Complex.ofReal_one, Complex.mittagLefflerOne_one, Real.rpow_one, habs]
  congr 2 <;> push_cast <;> ring

/-- Self-similar scaling $G_{\alpha, 1}^0(x, t) = t^{-1 / \alpha} L_\alpha^0(x / t^{1 / \alpha})$
for $\alpha \in (0, 2]$ and $t > 0$. -/
theorem spaceFracGreenPDF_eq_scaling {α t : ℝ} (hα : α ∈ Ioc 0 2) (ht : 0 < t) (x : ℝ) :
    spaceFracGreenPDF α x t = t ^ (-(1 / α)) * symmetricLevyPDF α (x / t ^ (1 / α)) := by
  rw [spaceFracGreenPDF_eq_spaceTimeGreenFourier hα ht x,
    symmetricLevyPDF_eq_reducedGreenFourier hα, spaceTimeGreenFourier_eq_scaling hα.1 1 0 x ht]

private lemma spaceFracGreenPDF_two_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) :
    (fun x ↦ spaceFracGreenPDF 2 x t) =
      gaussianPDFReal 0 (2 * Real.toNNReal (t ^ (1 / (2 : ℝ))) ^ 2) := by
  set s : ℝ≥0 := Real.toNNReal (t ^ (1 / (2 : ℝ)))
  have hs_pos : 0 < s := by
    rw [← NNReal.coe_pos, Real.coe_toNNReal _ (Real.rpow_nonneg ht.le _)]
    exact Real.rpow_pos_of_pos ht _
  have hv_ne : (2 * s ^ 2 : ℝ≥0) ≠ 0 := by positivity
  have hmeas_eq : volume.withDensity (fun x ↦ ENNReal.ofReal (spaceFracGreenPDF 2 x t)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 (2 * s ^ 2) x)) := by
    simp_rw [spaceFracGreenPDF_def]
    rw [← TauCeti.Probability.stableMeasure_eq_withDensity_ofReal 2 0 hs_pos 0,
      TauCeti.Probability.stableMeasure_two (by simp) s 0,
      gaussianReal_of_var_ne_zero 0 hv_ne, gaussianPDF_def]
  have hcont_gauss : Continuous (gaussianPDFReal 0 (2 * s ^ 2)) := by
    rw [gaussianPDFReal_def]; fun_prop
  exact continuous_eq_of_withDensity_ofReal_eq
    (TauCeti.Probability.continuous_stablePDFReal 2 0 s 0) hcont_gauss
    (TauCeti.Probability.stablePDFReal_nonneg 2 0 s 0)
    (gaussianPDFReal_nonneg 0 (2 * s ^ 2)) hmeas_eq

/-- Classical heat-kernel recovery at $\alpha = 2$: for $t > 0$,
$G_{2, 1}^0(x, t) = \frac{1}{2\sqrt{\pi t}} \mathrm{e}^{-x^2 / (4 t)}$. -/
theorem spaceFracGreenPDF_two {t : ℝ} (ht : 0 < t) (x : ℝ) :
    spaceFracGreenPDF 2 x t = (2 * Real.sqrt (Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (4 * t)) := by
  rw [congrFun (spaceFracGreenPDF_two_eq_gaussianPDFReal ht) x, gaussianPDFReal_def]; dsimp only
  have hsq : ((Real.toNNReal (t ^ (1 / (2 : ℝ))) : ℝ)) ^ 2 = t := by
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg ht.le _), ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hrad : 2 * Real.pi * ((2 * Real.toNNReal (t ^ (1 / (2 : ℝ))) ^ 2 : ℝ≥0) : ℝ) =
      (2 : ℝ) ^ 2 * (Real.pi * t) := by push_cast; rw [hsq]; ring
  have hden : 2 * ((2 * Real.toNNReal (t ^ (1 / (2 : ℝ))) ^ 2 : ℝ≥0) : ℝ) = 4 * t := by
    push_cast; rw [hsq]; ring
  rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hden, sub_zero]

/-- Einstein variance law at $\alpha = 2$: for $t > 0$,
$\int_{\mathbb{R}} x^2\,G_{2, 1}^0(x, t)\,\mathrm{d}x = 2 t$. -/
theorem integral_sq_mul_spaceFracGreenPDF_two {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, x ^ 2 * spaceFracGreenPDF 2 x t) = 2 * t := by
  set v : ℝ≥0 := 2 * Real.toNNReal (t ^ (1 / (2 : ℝ))) ^ 2
  have hv_ne : v ≠ 0 := by
    have hs : 0 < Real.toNNReal (t ^ (1 / (2 : ℝ))) := by
      rw [← NNReal.coe_pos, Real.coe_toNNReal _ (Real.rpow_nonneg ht.le _)]
      exact Real.rpow_pos_of_pos ht _
    dsimp only [v]; positivity
  have hmom := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 v 2
  rw [gaussianReal_of_var_ne_zero 0 hv_ne,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 v)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hmom
  have hlhs : (∫ x : ℝ, x ^ 2 * spaceFracGreenPDF 2 x t) =
      ∫ x : ℝ, (gaussianPDF 0 v x).toReal • |x - 0| ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [congrFun (spaceFracGreenPDF_two_eq_gaussianPDFReal ht) x, toReal_gaussianPDF,
        sub_zero, sq_abs, smul_eq_mul, mul_comm])
  have hsq : ((Real.toNNReal (t ^ (1 / (2 : ℝ))) : ℝ)) ^ 2 = t := by
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg ht.le _), ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hv_coe : (v : ℝ) = 2 * t := by dsimp only [v]; push_cast; rw [hsq]
  have hgamma : Real.Gamma (((2 : ℝ) + 1) / 2) = 2⁻¹ * Real.sqrt Real.pi := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [hlhs, hmom, hv_coe]; push_cast
  rw [show (2 : ℝ) / 2 = 1 by ring, Real.rpow_one, hgamma]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Cauchy-problem convolution solution $u(x, t) = \int_{\mathbb{R}} G_{\alpha, 1}^0(\xi, t)\,
\varphi_0(x - \xi)\,\mathrm{d}\xi$. -/
def spaceFracSolution (α : ℝ) (φ₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ ξ : ℝ, spaceFracGreenPDF α ξ t * φ₀ (x - ξ)

lemma spaceFracSolution_def (α : ℝ) (φ₀ : ℝ → ℝ) (x t : ℝ) :
    spaceFracSolution α φ₀ x t = ∫ ξ : ℝ, spaceFracGreenPDF α ξ t * φ₀ (x - ξ) := by rfl

/-- Angular-frequency Fourier transform of `spaceFracGreenPDF`: for $\alpha \in (0, 2]$ and $t > 0$,
$\mathcal{F}[G_{\alpha, 1}^0(\cdot, t)](k) = \mathrm{e}^{-t |k|^\alpha}$. -/
theorem angularFourier_spaceFracGreenPDF {α t : ℝ} (hα : α ∈ Ioc 0 2) (ht : 0 < t) (k : ℝ) :
    angularFourier (fun ξ ↦ (spaceFracGreenPDF α ξ t : ℂ)) k =
      Complex.exp (-((t * |k| ^ α : ℝ) : ℂ)) := by
  set s : ℝ≥0 := Real.toNNReal (t ^ (1 / α))
  have hs : 0 < s := by
    rw [← NNReal.coe_pos, Real.coe_toNNReal _ (Real.rpow_nonneg ht.le _)]
    exact Real.rpow_pos_of_pos ht _
  have hcf := charFun_spaceFracGreenMeasure hα ht.le (-k)
  rw [abs_neg, charFun_apply, TauCeti.Probability.stableMeasure_eq_withDensity α 0 hs 0,
    integral_withDensity_eq_integral_toReal_smul (TauCeti.Probability.measurable_stablePDF α 0 s 0)
      (ae_of_all _ fun _ ↦ by
        rw [TauCeti.Probability.stablePDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)] at hcf
  rw [← hcf, angularFourier_def]
  refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
  dsimp only; rw [TauCeti.Probability.toReal_stablePDF, ← spaceFracGreenPDF_def, Complex.real_smul,
    mul_comm]
  congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring_nf

/-- Fourier-multiplier law for the space-fractional Cauchy problem: for $\alpha \in (0, 2]$,
$t > 0$, and $\varphi_0 \in L^1(\mathbb{R})$,
$\mathcal{F}[u(\cdot, t)](k) = \mathrm{e}^{-t |k|^\alpha}\,\mathcal{F}[\varphi_0](k)$. -/
theorem angularFourier_spaceFracSolution {α t : ℝ} {φ₀ : ℝ → ℝ}
    (hα : α ∈ Ioc 0 2) (ht : 0 < t) (hφ₀ : Integrable φ₀ volume) (k : ℝ) :
    angularFourier (fun x ↦ (spaceFracSolution α φ₀ x t : ℂ)) k =
      Complex.exp (-((t * |k| ^ α : ℝ) : ℂ)) * angularFourier (fun x ↦ (φ₀ x : ℂ)) k := by
  set G : ℝ → ℝ := fun ξ ↦ spaceFracGreenPDF α ξ t
  have hG_int : Integrable G volume :=
    TauCeti.Probability.integrable_stablePDFReal α 0 (Real.toNNReal (t ^ (1 / α))) 0
  have hprod_real : Integrable (fun p : ℝ × ℝ ↦ G p.2 * φ₀ (p.1 - p.2)) (volume.prod volume) :=
    hG_int.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hφ₀
  let H : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (-(Complex.I * (k : ℂ) * (p.1 : ℂ))) * ((G p.2 * φ₀ (p.1 - p.2) : ℝ) : ℂ)
  have hH_int : Integrable H (volume.prod volume) := by
    refine hprod_real.norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hprod_real.aestronglyMeasurable))
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [H]
    have hnorm1 : ‖Complex.exp (-(Complex.I * (k : ℂ) * (p.1 : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (k : ℂ) * (p.1 : ℂ)) = -Complex.I * ((k * p.1 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_exp]; simp
    rw [norm_mul, hnorm1, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hlhs : angularFourier (fun x ↦ (spaceFracSolution α φ₀ x t : ℂ)) k =
      ∫ x : ℝ, ∫ ξ : ℝ, H (x, ξ) := by
    rw [angularFourier_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [spaceFracSolution_def]
    change Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
      ((∫ ξ : ℝ, G ξ * φ₀ (x - ξ) : ℝ) : ℂ) = _
    rw [← integral_complex_ofReal, ← integral_const_mul]
  rw [hlhs, integral_integral_swap hH_int]
  have hinner : ∀ ξ : ℝ, (∫ x : ℝ, H (x, ξ)) =
      (Complex.exp (-(Complex.I * (k : ℂ) * (ξ : ℂ))) * (G ξ : ℂ)) *
        angularFourier (fun y ↦ (φ₀ y : ℂ)) k := fun ξ ↦ by
    have hsplit : ∀ x : ℝ, H (x, ξ) =
        (Complex.exp (-(Complex.I * (k : ℂ) * (ξ : ℂ))) * (G ξ : ℂ)) *
        (Complex.exp (-(Complex.I * (k : ℂ) * ((x - ξ : ℝ) : ℂ))) * (φ₀ (x - ξ) : ℂ)) := fun x ↦ by
      dsimp only [H]; rw [Complex.ofReal_mul]
      have hexp : Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) =
          Complex.exp (-(Complex.I * (k : ℂ) * (ξ : ℂ))) *
            Complex.exp (-(Complex.I * (k : ℂ) * ((x - ξ : ℝ) : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    simp_rw [hsplit, integral_const_mul]; congr 1
    exact integral_sub_right_eq_self
      (fun y : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (y : ℂ))) * (φ₀ y : ℂ)) ξ
  simp_rw [hinner]
  rw [integral_mul_const, ← angularFourier_def, angularFourier_spaceFracGreenPDF hα ht k]

end GreenFunctions

end Papers.arxiv_2503_13096
