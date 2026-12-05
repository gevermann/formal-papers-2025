module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Ndoye, Aba Diop, "Regularized
   zero-inflated Bernoulli regression model", arXiv:2502.16574 (v1),
   https://arxiv.org/abs/2502.16574v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Zero-Inflated Bernoulli Regression Model (`ZIBerRM`) and Log-Likelihood

This module formalizes Section 2.1 (*Zero-inflated Bernoulli regression model*) of
Mouhamed Ndoye and Aba Diop, *"Regularized zero-inflated Bernoulli regression model"*
(`arXiv:2502.16574v1`), under standard Lean axioms:

1. **Logistic and logit links**: connects Mathlib's canonical `Real.sigmoid` to the paper's
   exponential-ratio formula $\sigma(u) = e^u / (1 + e^u)$ and defines the inverse logit link
   $\mathrm{logit}(p) = \log(p / (1 - p))$ on $(0, 1)$, proving mutual inverse identities via
   `TauCeti.Analysis.SpecialFunctions.Sigmoid`.
2. **Zero-inflated Bernoulli distribution (`ZIBerRM`)**: defines the point probability
   `ziberPmfVal` and two-component mixture `ziberMixtureVal` corresponding to
   $\pi \mathcal{B}(0) + (1 - \pi)\mathcal{B}(1, p)$, proves their equivalence, constructs the
   canonical `PMF Bool` carrier `ziberPMF`, establishes exact first and second central moments
   both algebraically and as `MeasureTheory.integral` and `ProbabilityTheory.variance` on
   `ziberPMF.toMeasure`, and proves the excess-zero inequality $\mathbb{P}(Y = 0) \ge 1 - p$.
3. **Regression parametrization, Euclidean parameter space, and log-likelihood**: defines
   `Observation p q`, `ParamSpace p q`, `probSusceptible`, `probZeroInflation`,
   `obsLogLikelihood`, and `logLikelihood`, proves the exact log-probability identity
   $l_i(\theta) = \log \mathbb{P}_\theta(Y_i)$, establishes non-positivity for binary responses,
   and proves continuity on $(\beta, \gamma)$ and `ParamSpace p q`.

## Main declarations

* `Papers.arxiv_2502_16574.logit`, `Papers.arxiv_2502_16574.sigmoid_eq_exp_div`,
  `Papers.arxiv_2502_16574.logit_sigmoid`, `Papers.arxiv_2502_16574.sigmoid_logit`
* `Papers.arxiv_2502_16574.ziberPmfVal`, `Papers.arxiv_2502_16574.ziberMixtureVal`,
  `Papers.arxiv_2502_16574.ziberPMF`, `Papers.arxiv_2502_16574.ziberMean`,
  `Papers.arxiv_2502_16574.ziberVariance`
* `Papers.arxiv_2502_16574.Observation`, `Papers.arxiv_2502_16574.ParamSpace`,
  `Papers.arxiv_2502_16574.mkParam`, `Papers.arxiv_2502_16574.paramBeta`,
  `Papers.arxiv_2502_16574.paramGamma`
* `Papers.arxiv_2502_16574.probSusceptible`, `Papers.arxiv_2502_16574.probZeroInflation`,
  `Papers.arxiv_2502_16574.obsLogLikelihood`, `Papers.arxiv_2502_16574.logLikelihood`

## Source correspondence

* Mixture model `\label{m1}` (`main.tex:93`) and hierarchical form (`main.tex:97-101`):
  `ziberMixtureVal`, `ziberPmfVal_eq_ziberMixtureVal`.
* Point probability specification `\label{m2}` (`main.tex:104-108`): `ziberPmfVal`, `ziberPMF`,
  `ziberMean`, `ziberVariance`, `integral_boolToReal_ziberPMF`, `variance_boolToReal_ziberPMF`.
* Logit link regression parametrization `\label{m3}` (`main.tex:112-115`): `sigmoid_eq_exp_div`,
  `logit`, `probSusceptible`, `probZeroInflation`.
* Joint parameter vector $\theta = (\beta', \gamma')'$ and sample log-likelihood `\label{key3}`
  (`main.tex:116-122`): `ParamSpace`, `mkParam`, `obsLogLikelihood`, `logLikelihood`,
  `obsLogLikelihood_eq_log_ziberObsProb`, `logLikelihood_eq_log_prod_ziberObsProb`.

## Formalization Notes

None in Section 2.1.
-/

public section

namespace Papers.arxiv_2502_16574

open scoped BigOperators Matrix ENNReal

/-! ## Logistic and Logit Link Functions -/

private lemma one_add_exp_pos (u : ℝ) : 0 < 1 + Real.exp u := by
  linarith [Real.exp_pos u]

/-- Bridge between Mathlib's `Real.sigmoid` and the paper's exponential fraction
$\sigma(u) = \frac{e^u}{1 + e^u}$. -/
theorem sigmoid_eq_exp_div (u : ℝ) :
    Real.sigmoid u = Real.exp u / (1 + Real.exp u) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have hexp : Real.exp u ≠ 0 := Real.exp_ne_zero u
  have h1 : 1 + Real.exp u ≠ 0 := (one_add_exp_pos u).ne'
  field_simp [hexp, h1]
  ring

/-- The logit link function $\mathrm{logit}(p) = \log\frac{p}{1 - p}$ for $p \in (0, 1)$. -/
noncomputable def logit (p : ℝ) : ℝ :=
  Real.log (p / (1 - p))

/-- Definitional unfolding of `logit`. -/
theorem logit_def (p : ℝ) : logit p = Real.log (p / (1 - p)) := by
  rfl

/-- The logit function is a left inverse to `Real.sigmoid` on $\mathbb{R}$. -/
@[simp]
theorem logit_sigmoid (u : ℝ) : logit (Real.sigmoid u) = u := by
  rw [logit_def, Real.log_sigmoid_div_one_sub]

/-- `Real.sigmoid` is a right inverse to `logit` on $(0, 1)$. -/
theorem sigmoid_logit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.sigmoid (logit p) = p := by
  rw [logit_def, Real.sigmoid_log_div_one_sub hp0 hp1]

/-! ## Zero-Inflated Bernoulli Distribution (`ZIBerRM`) -/

/-- Point probability function of the zero-inflated Bernoulli distribution
$\mathrm{ZIBerRM}(1, p, \pi)$: $\mathbb{P}(Y = 0) = \pi + (1 - \pi)(1 - p)$,
$\mathbb{P}(Y = 1) = (1 - \pi)p$, and $0$ otherwise. -/
noncomputable def ziberPmfVal (p π y : ℝ) : ℝ :=
  if y = 0 then π + (1 - π) * (1 - p)
  else if y = 1 then (1 - π) * p
  else 0

/-- Two-component mixture representation $\pi \mathcal{B}(0) + (1 - \pi)\mathcal{B}(1, p)$ of
the zero-inflated Bernoulli distribution. -/
noncomputable def ziberMixtureVal (p π y : ℝ) : ℝ :=
  π * (if y = 0 then 1 else 0) +
    (1 - π) * (if y = 0 then 1 - p else if y = 1 then p else 0)

/-- Definitional unfolding of `ziberPmfVal`. -/
theorem ziberPmfVal_def (p π y : ℝ) :
    ziberPmfVal p π y =
      if y = 0 then π + (1 - π) * (1 - p)
      else if y = 1 then (1 - π) * p
      else 0 := by
  rfl

/-- Definitional unfolding of `ziberMixtureVal`. -/
theorem ziberMixtureVal_def (p π y : ℝ) :
    ziberMixtureVal p π y =
      π * (if y = 0 then 1 else 0) +
        (1 - π) * (if y = 0 then 1 - p else if y = 1 then p else 0) := by
  rfl

@[simp]
theorem ziberPmfVal_zero (p π : ℝ) :
    ziberPmfVal p π 0 = π + (1 - π) * (1 - p) := by
  simp [ziberPmfVal_def]

@[simp]
theorem ziberPmfVal_one (p π : ℝ) :
    ziberPmfVal p π 1 = (1 - π) * p := by
  simp [ziberPmfVal_def]

/-- Outside $\{0, 1\}$, `ziberPmfVal` vanishes. -/
theorem ziberPmfVal_of_ne_zero_of_ne_one (p π y : ℝ) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ziberPmfVal p π y = 0 := by
  simp [ziberPmfVal_def, hy0, hy1]

/-- Equivalence between the piecewise point-probability formula and the two-component mixture
specification $\pi \mathcal{B}(0) + (1 - \pi)\mathcal{B}(1, p)$. -/
theorem ziberPmfVal_eq_ziberMixtureVal (p π y : ℝ) :
    ziberPmfVal p π y = ziberMixtureVal p π y := by
  rw [ziberPmfVal_def, ziberMixtureVal_def]
  split_ifs <;> ring

/-- Normalization identity $\mathbb{P}(Y = 0) + \mathbb{P}(Y = 1) = 1$. -/
theorem ziberPmfVal_zero_add_one (p π : ℝ) :
    ziberPmfVal p π 0 + ziberPmfVal p π 1 = 1 := by
  simp only [ziberPmfVal_zero, ziberPmfVal_one]
  ring

/-- Non-negativity of $\mathbb{P}(Y = 0)$ when $p \le 1$ and $\pi \in [0, 1]$. -/
theorem ziberPmfVal_zero_nonneg {p π : ℝ} (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    0 ≤ ziberPmfVal p π 0 := by
  rw [ziberPmfVal_zero]
  have h1 : 0 ≤ 1 - π := sub_nonneg.mpr hπ1
  have h2 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- Non-negativity of $\mathbb{P}(Y = 1)$ when $p \ge 0$ and $\pi \le 1$. -/
theorem ziberPmfVal_one_nonneg {p π : ℝ} (hp0 : 0 ≤ p) (hπ1 : π ≤ 1) :
    0 ≤ ziberPmfVal p π 1 := by
  rw [ziberPmfVal_one]
  exact mul_nonneg (sub_nonneg.mpr hπ1) hp0

/-- Strict positivity of $\mathbb{P}(Y = 0)$ when $p < 1$ and $\pi \in [0, 1]$. -/
theorem ziberPmfVal_zero_pos {p π : ℝ} (hp1 : p < 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    0 < ziberPmfVal p π 0 := by
  rw [ziberPmfVal_zero]
  rcases eq_or_lt_of_le hπ1 with rfl | hπlt
  · norm_num
  · have h1 : 0 < 1 - π := sub_pos.mpr hπlt
    have h2 : 0 < 1 - p := sub_pos.mpr hp1
    linarith [mul_pos h1 h2]

/-- Strict positivity of $\mathbb{P}(Y = 1)$ when $p > 0$ and $\pi < 1$. -/
theorem ziberPmfVal_one_pos {p π : ℝ} (hp0 : 0 < p) (hπ1 : π < 1) :
    0 < ziberPmfVal p π 1 := by
  rw [ziberPmfVal_one]
  exact mul_pos (sub_pos.mpr hπ1) hp0

/-- Upper bound $\mathbb{P}(Y = 0) \le 1$ when $p \in [0, 1]$ and $\pi \in [0, 1]$. -/
theorem ziberPmfVal_zero_le_one {p π : ℝ} (hp0 : 0 ≤ p) (hπ1 : π ≤ 1) :
    ziberPmfVal p π 0 ≤ 1 := by
  have h1 := ziberPmfVal_one_nonneg hp0 hπ1
  linarith [ziberPmfVal_zero_add_one p π]

/-- Upper bound $\mathbb{P}(Y = 1) \le 1$ when $p \le 1$ and $\pi \in [0, 1]$. -/
theorem ziberPmfVal_one_le_one {p π : ℝ} (hp1 : p ≤ 1) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ziberPmfVal p π 1 ≤ 1 := by
  have h0 := ziberPmfVal_zero_nonneg hp1 hπ0 hπ1
  linarith [ziberPmfVal_zero_add_one p π]

/-- Canonical `PMF Bool` probability mass function carrier for the zero-inflated Bernoulli
distribution (`false` represents $Y = 0$ and `true` represents $Y = 1$). -/
noncomputable def ziberPMF (p π : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun b =>
      if b then ENNReal.ofReal (ziberPmfVal p π 1) else ENNReal.ofReal (ziberPmfVal p π 0))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (ziberPmfVal_one_nonneg hp0 hπ1)
        (ziberPmfVal_zero_nonneg hp1 hπ0 hπ1)]
      rw [add_comm, ziberPmfVal_zero_add_one, ENNReal.ofReal_one])

@[simp]
theorem ziberPMF_apply_false (p π : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ziberPMF p π hp0 hp1 hπ0 hπ1 false = ENNReal.ofReal (ziberPmfVal p π 0) := by
  simp [ziberPMF]

@[simp]
theorem ziberPMF_apply_true (p π : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ziberPMF p π hp0 hp1 hπ0 hπ1 true = ENNReal.ofReal (ziberPmfVal p π 1) := by
  simp [ziberPMF]

/-- Real-valued binary indicator `false ↦ 0`, `true ↦ 1` used to evaluate moments on
`ziberPMF.toMeasure`. -/
def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Definitional unfolding of `boolToReal`. -/
theorem boolToReal_def (b : Bool) : boolToReal b = if b then 1 else 0 := by
  rfl

@[simp]
theorem boolToReal_false : boolToReal false = 0 := by
  rfl

@[simp]
theorem boolToReal_true : boolToReal true = 1 := by
  rfl

/-- Mean $\mathbb{E}[Y] = (1 - \pi)p$ of the zero-inflated Bernoulli distribution. -/
def ziberMean (p π : ℝ) : ℝ :=
  (1 - π) * p

/-- Variance $\mathrm{Var}(Y) = (1 - \pi)p(1 - (1 - \pi)p)$ of the zero-inflated Bernoulli
distribution. -/
def ziberVariance (p π : ℝ) : ℝ :=
  (1 - π) * p * (1 - (1 - π) * p)

/-- Definitional unfolding of `ziberMean`. -/
theorem ziberMean_def (p π : ℝ) : ziberMean p π = (1 - π) * p := by
  rfl

/-- Definitional unfolding of `ziberVariance`. -/
theorem ziberVariance_def (p π : ℝ) :
    ziberVariance p π = (1 - π) * p * (1 - (1 - π) * p) := by
  rfl

/-- First moment identity $\sum_{y \in \{0, 1\}} y \mathbb{P}(Y = y) = (1 - \pi)p$. -/
theorem ziberMean_eq_first_moment (p π : ℝ) :
    0 * ziberPmfVal p π 0 + 1 * ziberPmfVal p π 1 = ziberMean p π := by
  simp [ziberMean_def]

/-- Second central moment identity
$\sum_{y \in \{0, 1\}} (y - \mathbb{E}[Y])^2 \mathbb{P}(Y = y) = (1 - \pi)p(1 - (1 - \pi)p)$. -/
theorem ziberVariance_eq_second_central_moment (p π : ℝ) :
    (0 - ziberMean p π) ^ 2 * ziberPmfVal p π 0 +
      (1 - ziberMean p π) ^ 2 * ziberPmfVal p π 1 = ziberVariance p π := by
  simp only [ziberMean_def, ziberVariance_def, ziberPmfVal_zero, ziberPmfVal_one]
  ring

/-- The Bochner expectation of `boolToReal` under `ziberPMF.toMeasure` equals `ziberMean p π`. -/
theorem integral_boolToReal_ziberPMF (p π : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ∫ b, boolToReal b ∂(ziberPMF p π hp0 hp1 hπ0 hπ1).toMeasure = ziberMean p π := by
  rw [PMF.integral_eq_sum, Fintype.sum_bool]
  simp only [ziberPMF_apply_true, ziberPMF_apply_false, boolToReal_true, boolToReal_false,
    smul_eq_mul, mul_one, mul_zero, add_zero]
  rw [ENNReal.toReal_ofReal (ziberPmfVal_one_nonneg hp0 hπ1), ziberPmfVal_one, ziberMean_def]

/-- The `ProbabilityTheory.variance` of `boolToReal` under `ziberPMF.toMeasure` equals
`ziberVariance p π`. -/
theorem variance_boolToReal_ziberPMF (p π : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ProbabilityTheory.variance boolToReal (ziberPMF p π hp0 hp1 hπ0 hπ1).toMeasure =
      ziberVariance p π := by
  let μ := (ziberPMF p π hp0 hp1 hπ0 hπ1).toMeasure
  have hm : AEMeasurable boolToReal μ :=
    (measurable_of_finite boolToReal).aemeasurable
  rw [ProbabilityTheory.variance_eq_integral hm]
  rw [integral_boolToReal_ziberPMF p π hp0 hp1 hπ0 hπ1]
  rw [PMF.integral_eq_sum, Fintype.sum_bool]
  simp only [ziberPMF_apply_true, ziberPMF_apply_false, boolToReal_true, boolToReal_false,
    smul_eq_mul]
  rw [ENNReal.toReal_ofReal (ziberPmfVal_one_nonneg hp0 hπ1),
    ENNReal.toReal_ofReal (ziberPmfVal_zero_nonneg hp1 hπ0 hπ1)]
  rw [mul_comm _ ((1 - ziberMean p π) ^ 2), mul_comm _ ((0 - ziberMean p π) ^ 2), add_comm]
  exact ziberVariance_eq_second_central_moment p π

/-- Decomposition of the zero probability into the standard Bernoulli zero probability $1 - p$
plus the structural zero-inflation excess $\pi p$. -/
theorem ziberPmfVal_zero_eq_bernoulli_add_inflation (p π : ℝ) :
    ziberPmfVal p π 0 = (1 - p) + π * p := by
  rw [ziberPmfVal_zero]
  ring

/-- Zero-inflation inequality: $\mathbb{P}(Y = 0) \ge 1 - p$ whenever $p, \pi \ge 0$. -/
theorem ziberPmfVal_zero_ge_one_sub_p {p π : ℝ} (hp0 : 0 ≤ p) (hπ0 : 0 ≤ π) :
    1 - p ≤ ziberPmfVal p π 0 := by
  rw [ziberPmfVal_zero_eq_bernoulli_add_inflation]
  linarith [mul_nonneg hπ0 hp0]

/-- Strict excess-zero property: $\mathbb{P}(Y = 0) > 1 - p$ whenever $p > 0$ and $\pi > 0$. -/
theorem ziberPmfVal_zero_gt_one_sub_p {p π : ℝ} (hp0 : 0 < p) (hπ0 : 0 < π) :
    1 - p < ziberPmfVal p π 0 := by
  rw [ziberPmfVal_zero_eq_bernoulli_add_inflation]
  linarith [mul_pos hπ0 hp0]

/-! ## Regression Link Parametrization and Sample Log-Likelihood -/

/-- Event probability $p_i = \sigma(\beta' X_i)$ for a susceptible individual with covariate
vector $x \in \mathbb{R}^p$. -/
noncomputable def probSusceptible {p : ℕ} (β x : Fin p → ℝ) : ℝ :=
  Real.sigmoid (β ⬝ᵥ x)

/-- Zero-inflation probability $\pi_i = \sigma(\gamma' Z_i)$ for an individual with covariate
vector $z \in \mathbb{R}^q$. -/
noncomputable def probZeroInflation {q : ℕ} (γ z : Fin q → ℝ) : ℝ :=
  Real.sigmoid (γ ⬝ᵥ z)

/-- Definitional unfolding of `probSusceptible`. -/
theorem probSusceptible_def {p : ℕ} (β x : Fin p → ℝ) :
    probSusceptible β x = Real.sigmoid (β ⬝ᵥ x) := by
  rfl

/-- Definitional unfolding of `probZeroInflation`. -/
theorem probZeroInflation_def {q : ℕ} (γ z : Fin q → ℝ) :
    probZeroInflation γ z = Real.sigmoid (γ ⬝ᵥ z) := by
  rfl

@[simp]
theorem logit_probSusceptible {p : ℕ} (β x : Fin p → ℝ) :
    logit (probSusceptible β x) = β ⬝ᵥ x := by
  rw [probSusceptible_def, logit_sigmoid]

@[simp]
theorem logit_probZeroInflation {q : ℕ} (γ z : Fin q → ℝ) :
    logit (probZeroInflation γ z) = γ ⬝ᵥ z := by
  rw [probZeroInflation_def, logit_sigmoid]

/-- Strict positivity $0 < \sigma(\beta' X_i)$ of the susceptible-state event probability. -/
theorem probSusceptible_pos {p : ℕ} (β x : Fin p → ℝ) :
    0 < probSusceptible β x := by
  rw [probSusceptible_def]
  exact Real.sigmoid_pos _

/-- Strict upper bound $\sigma(\beta' X_i) < 1$ on the susceptible-state event probability. -/
theorem probSusceptible_lt_one {p : ℕ} (β x : Fin p → ℝ) :
    probSusceptible β x < 1 := by
  rw [probSusceptible_def]
  exact Real.sigmoid_lt_one _

/-- Strict positivity $0 < \sigma(\gamma' Z_i)$ of the zero-inflation probability. -/
theorem probZeroInflation_pos {q : ℕ} (γ z : Fin q → ℝ) :
    0 < probZeroInflation γ z := by
  rw [probZeroInflation_def]
  exact Real.sigmoid_pos _

/-- Strict upper bound $\sigma(\gamma' Z_i) < 1$ on the zero-inflation probability. -/
theorem probZeroInflation_lt_one {q : ℕ} (γ z : Fin q → ℝ) :
    probZeroInflation γ z < 1 := by
  rw [probZeroInflation_def]
  exact Real.sigmoid_lt_one _

/-- A single regression observation $\mathcal{O}_i = (Y_i, \mathbf{X}_i, \mathbf{Z}_i)$
consisting of a response $y \in \mathbb{R}$, susceptible-state covariate vector
$x \in \mathbb{R}^p$, and zero-inflation covariate vector $z \in \mathbb{R}^q$. -/
@[ext]
structure Observation (p q : ℕ) where
  /-- Binary response variable $Y_i$. -/
  y : ℝ
  /-- Covariate vector $\mathbf{X}_i \in \mathbb{R}^p$ for the event of interest. -/
  x : Fin p → ℝ
  /-- Covariate vector $\mathbf{Z}_i \in \mathbb{R}^q$ for the zero-inflation component. -/
  z : Fin q → ℝ

/-- Indicator $J_i := \mathbf{1}_{\{Y_i = 0\}}$ of a zero response. -/
noncomputable def zeroInd (y : ℝ) : ℝ :=
  if y = 0 then 1 else 0

/-- Definitional unfolding of `zeroInd`. -/
theorem zeroInd_def (y : ℝ) : zeroInd y = if y = 0 then 1 else 0 := by
  rfl

@[simp]
theorem zeroInd_zero : zeroInd 0 = 1 := by
  simp [zeroInd_def]

/-- Outside $0$, `zeroInd` equals $0$. -/
theorem zeroInd_of_ne_zero {y : ℝ} (hy : y ≠ 0) : zeroInd y = 0 := by
  simp [zeroInd_def, hy]

@[simp]
theorem zeroInd_one : zeroInd 1 = 0 := by
  simp [zeroInd_def]

/-- Model probability $\mathbb{P}_{\beta, \gamma}(Y_i = y_i \mid X_i, Z_i)$ of observation
`obs`. -/
noncomputable def ziberObsProb {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) : ℝ :=
  ziberPmfVal (probSusceptible β obs.x) (probZeroInflation γ obs.z) obs.y

/-- Definitional unfolding of `ziberObsProb`. -/
theorem ziberObsProb_def {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) :
    ziberObsProb β γ obs =
      ziberPmfVal (probSusceptible β obs.x) (probZeroInflation γ obs.z) obs.y := by
  rfl

/-- Strict positivity of `ziberObsProb` for any binary observation $Y_i \in \{0, 1\}$. -/
theorem ziberObsProb_pos {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) (hy : obs.y = 0 ∨ obs.y = 1) :
    0 < ziberObsProb β γ obs := by
  rw [ziberObsProb_def]
  rcases hy with hy0 | hy1
  · rw [hy0]
    exact ziberPmfVal_zero_pos (probSusceptible_lt_one β obs.x)
      (le_of_lt (probZeroInflation_pos γ obs.z))
      (le_of_lt (probZeroInflation_lt_one γ obs.z))
  · rw [hy1]
    exact ziberPmfVal_one_pos (probSusceptible_pos β obs.x)
      (probZeroInflation_lt_one γ obs.z)

/-- Upper bound `ziberObsProb ≤ 1` for any binary observation $Y_i \in \{0, 1\}$. -/
theorem ziberObsProb_le_one {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) (hy : obs.y = 0 ∨ obs.y = 1) :
    ziberObsProb β γ obs ≤ 1 := by
  rw [ziberObsProb_def]
  rcases hy with hy0 | hy1
  · rw [hy0]
    exact ziberPmfVal_zero_le_one (le_of_lt (probSusceptible_pos β obs.x))
      (le_of_lt (probZeroInflation_lt_one γ obs.z))
  · rw [hy1]
    exact ziberPmfVal_one_le_one (le_of_lt (probSusceptible_lt_one β obs.x))
      (le_of_lt (probZeroInflation_pos γ obs.z))
      (le_of_lt (probZeroInflation_lt_one γ obs.z))

/-- Single-observation log-likelihood contribution
$$l_i(\theta) = J_i \log\left(e^{\gamma' Z_i} + (1 + e^{\beta' X_i})^{-1}\right)
  - \log\left(1 + e^{\gamma' Z_i}\right)
  + (1 - J_i)\left(Y_i \beta' X_i - \log\left(1 + e^{\beta' X_i}\right)\right).$$ -/
noncomputable def obsLogLikelihood {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) : ℝ :=
  zeroInd obs.y * Real.log (Real.exp (γ ⬝ᵥ obs.z) + (1 + Real.exp (β ⬝ᵥ obs.x))⁻¹) -
    Real.log (1 + Real.exp (γ ⬝ᵥ obs.z)) +
    (1 - zeroInd obs.y) * (obs.y * (β ⬝ᵥ obs.x) - Real.log (1 + Real.exp (β ⬝ᵥ obs.x)))

/-- Sample log-likelihood $l_n(\theta) = \sum_{i=1}^n l_i(\theta)$ over a finite sample of $n$
observations. -/
noncomputable def logLikelihood {p q n : ℕ} (sample : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : ℝ :=
  ∑ i : Fin n, obsLogLikelihood β γ (sample i)

/-- Definitional unfolding of `obsLogLikelihood`. -/
theorem obsLogLikelihood_def {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) :
    obsLogLikelihood β γ obs =
      zeroInd obs.y * Real.log (Real.exp (γ ⬝ᵥ obs.z) + (1 + Real.exp (β ⬝ᵥ obs.x))⁻¹) -
        Real.log (1 + Real.exp (γ ⬝ᵥ obs.z)) +
        (1 - zeroInd obs.y) * (obs.y * (β ⬝ᵥ obs.x) - Real.log (1 + Real.exp (β ⬝ᵥ obs.x))) := by
  rfl

/-- Definitional unfolding of `logLikelihood`. -/
theorem logLikelihood_def {p q n : ℕ} (sample : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    logLikelihood sample β γ = ∑ i : Fin n, obsLogLikelihood β γ (sample i) := by
  rfl

/-- The argument $e^v + (1 + e^u)^{-1}$ inside the zero-response logarithm is strictly
positive. -/
theorem exp_add_inv_one_add_exp_pos (u v : ℝ) :
    0 < Real.exp v + (1 + Real.exp u)⁻¹ :=
  add_pos (Real.exp_pos v) (inv_pos.mpr (one_add_exp_pos u))

/-- Specialization of $l_i(\theta)$ when $Y_i = 0$ ($J_i = 1$). -/
theorem obsLogLikelihood_zero_response {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) (hy : obs.y = 0) :
    obsLogLikelihood β γ obs =
      Real.log (Real.exp (γ ⬝ᵥ obs.z) + (1 + Real.exp (β ⬝ᵥ obs.x))⁻¹) -
        Real.log (1 + Real.exp (γ ⬝ᵥ obs.z)) := by
  simp [obsLogLikelihood_def, hy]

/-- Specialization of $l_i(\theta)$ when $Y_i = 1$ ($J_i = 0$). -/
theorem obsLogLikelihood_one_response {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) (hy : obs.y = 1) :
    obsLogLikelihood β γ obs =
      -Real.log (1 + Real.exp (γ ⬝ᵥ obs.z)) +
        ((β ⬝ᵥ obs.x) - Real.log (1 + Real.exp (β ⬝ᵥ obs.x))) := by
  simp [obsLogLikelihood_def, hy]

/-- For a binary response $Y_i \in \{0, 1\}$, the closed-form expression $l_i(\theta)$ equals the
logarithm of the ZIBerRM observation probability $\log \mathbb{P}_{\beta, \gamma}(Y_i)$. -/
theorem obsLogLikelihood_eq_log_ziberObsProb {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) (hy : obs.y = 0 ∨ obs.y = 1) :
    obsLogLikelihood β γ obs = Real.log (ziberObsProb β γ obs) := by
  have h1x : 0 < 1 + Real.exp (β ⬝ᵥ obs.x) := one_add_exp_pos (β ⬝ᵥ obs.x)
  have h1z : 0 < 1 + Real.exp (γ ⬝ᵥ obs.z) := one_add_exp_pos (γ ⬝ᵥ obs.z)
  rcases hy with hy0 | hy1
  · rw [obsLogLikelihood_zero_response β γ obs hy0, ziberObsProb_def, hy0, ziberPmfVal_zero,
      probSusceptible_def, probZeroInflation_def, sigmoid_eq_exp_div, sigmoid_eq_exp_div]
    have hsum :
        Real.exp (γ ⬝ᵥ obs.z) / (1 + Real.exp (γ ⬝ᵥ obs.z)) +
          (1 - Real.exp (γ ⬝ᵥ obs.z) / (1 + Real.exp (γ ⬝ᵥ obs.z))) *
            (1 - Real.exp (β ⬝ᵥ obs.x) / (1 + Real.exp (β ⬝ᵥ obs.x))) =
        (Real.exp (γ ⬝ᵥ obs.z) + (1 + Real.exp (β ⬝ᵥ obs.x))⁻¹) /
          (1 + Real.exp (γ ⬝ᵥ obs.z)) := by
      have hxne : 1 + Real.exp (β ⬝ᵥ obs.x) ≠ 0 := h1x.ne'
      have hzne : 1 + Real.exp (γ ⬝ᵥ obs.z) ≠ 0 := h1z.ne'
      field_simp [hxne, hzne]
      ring
    rw [hsum, Real.log_div
      (exp_add_inv_one_add_exp_pos (β ⬝ᵥ obs.x) (γ ⬝ᵥ obs.z)).ne' h1z.ne']
  · rw [obsLogLikelihood_one_response β γ obs hy1, ziberObsProb_def, hy1, ziberPmfVal_one,
      probSusceptible_def, probZeroInflation_def, sigmoid_eq_exp_div, sigmoid_eq_exp_div]
    have hprod :
        (1 - Real.exp (γ ⬝ᵥ obs.z) / (1 + Real.exp (γ ⬝ᵥ obs.z))) *
          (Real.exp (β ⬝ᵥ obs.x) / (1 + Real.exp (β ⬝ᵥ obs.x))) =
        (1 / (1 + Real.exp (γ ⬝ᵥ obs.z))) *
          (Real.exp (β ⬝ᵥ obs.x) / (1 + Real.exp (β ⬝ᵥ obs.x))) := by
      congr 1
      have hzne : 1 + Real.exp (γ ⬝ᵥ obs.z) ≠ 0 := h1z.ne'
      field_simp [hzne]
      ring
    rw [hprod, Real.log_mul (div_pos one_pos h1z).ne'
      (div_pos (Real.exp_pos _) h1x).ne',
      Real.log_div one_ne_zero h1z.ne', Real.log_one, zero_sub,
      Real.log_div (Real.exp_pos _).ne' h1x.ne', Real.log_exp]

/-- For a binary observation $Y_i \in \{0, 1\}$, `obsLogLikelihood β γ obs ≤ 0`. -/
theorem obsLogLikelihood_nonpos {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) (hy : obs.y = 0 ∨ obs.y = 1) :
    obsLogLikelihood β γ obs ≤ 0 := by
  rw [obsLogLikelihood_eq_log_ziberObsProb β γ obs hy]
  exact Real.log_nonpos (ziberObsProb_pos β γ obs hy).le (ziberObsProb_le_one β γ obs hy)

/-- For a binary sample with $Y_i \in \{0, 1\}$, the sample log-likelihood $l_n(\theta)$ equals
the sum of log-probabilities $\sum_{i=1}^n \log \mathbb{P}_{\beta, \gamma}(Y_i)$. -/
theorem logLikelihood_eq_sum_log_ziberObsProb {p q n : ℕ}
    (sample : Fin n → Observation p q) (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (hbin : ∀ i : Fin n, (sample i).y = 0 ∨ (sample i).y = 1) :
    logLikelihood sample β γ = ∑ i : Fin n, Real.log (ziberObsProb β γ (sample i)) := by
  rw [logLikelihood_def]
  exact Finset.sum_congr rfl fun i _ =>
    obsLogLikelihood_eq_log_ziberObsProb β γ (sample i) (hbin i)

/-- Factorized sample likelihood identity
$l_n(\theta) = \log \prod_{i=1}^n \mathbb{P}_{\beta, \gamma}(Y_i)$ for binary observations. -/
theorem logLikelihood_eq_log_prod_ziberObsProb {p q n : ℕ}
    (sample : Fin n → Observation p q) (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (hbin : ∀ i : Fin n, (sample i).y = 0 ∨ (sample i).y = 1) :
    logLikelihood sample β γ = Real.log (∏ i : Fin n, ziberObsProb β γ (sample i)) := by
  rw [logLikelihood_eq_sum_log_ziberObsProb sample β γ hbin]
  exact (Real.log_prod fun i _ => (ziberObsProb_pos β γ (sample i) (hbin i)).ne').symm

/-- For a binary sample with $Y_i \in \{0, 1\}$, `logLikelihood sample β γ ≤ 0`. -/
theorem logLikelihood_nonpos {p q n : ℕ}
    (sample : Fin n → Observation p q) (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (hbin : ∀ i : Fin n, (sample i).y = 0 ∨ (sample i).y = 1) :
    logLikelihood sample β γ ≤ 0 := by
  rw [logLikelihood_def]
  exact Finset.sum_nonpos fun i _ => obsLogLikelihood_nonpos β γ (sample i) (hbin i)

private theorem continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert i t hi ih =>
    have hsub : ∀ j ∈ t, Continuous (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsplit : (fun a => ∑ j ∈ insert i t, f j a) =
        fun a => f i a + ∑ j ∈ t, f j a := by
      ext a; simp [Finset.sum_insert hi]
    rw [hsplit]
    exact (hf i (Finset.mem_insert_self i t)).add (ih hsub)

private theorem continuous_dotProduct_fst {p q : ℕ} (x : Fin p → ℝ) :
    Continuous (fun θ : (Fin p → ℝ) × (Fin q → ℝ) => θ.1 ⬝ᵥ x) := by
  simp only [dotProduct]
  refine continuous_finset_sum_real Finset.univ fun i _ => ?_
  exact ((continuous_apply i).comp continuous_fst).mul continuous_const

private theorem continuous_dotProduct_snd {p q : ℕ} (z : Fin q → ℝ) :
    Continuous (fun θ : (Fin p → ℝ) × (Fin q → ℝ) => θ.2 ⬝ᵥ z) := by
  simp only [dotProduct]
  refine continuous_finset_sum_real Finset.univ fun j _ => ?_
  exact ((continuous_apply j).comp continuous_snd).mul continuous_const

/-- The single-observation log-likelihood $l_i(\beta, \gamma)$ is continuous on
$\mathbb{R}^p \times \mathbb{R}^q$. -/
theorem continuous_obsLogLikelihood {p q : ℕ} (obs : Observation p q) :
    Continuous (fun θ : (Fin p → ℝ) × (Fin q → ℝ) => obsLogLikelihood θ.1 θ.2 obs) := by
  simp only [obsLogLikelihood_def]
  have hbx : Continuous (fun θ : (Fin p → ℝ) × (Fin q → ℝ) => θ.1 ⬝ᵥ obs.x) :=
    continuous_dotProduct_fst obs.x
  have hgz : Continuous (fun θ : (Fin p → ℝ) × (Fin q → ℝ) => θ.2 ⬝ᵥ obs.z) :=
    continuous_dotProduct_snd obs.z
  have hexp_bx : Continuous
      (fun θ : (Fin p → ℝ) × (Fin q → ℝ) => 1 + Real.exp (θ.1 ⬝ᵥ obs.x)) :=
    continuous_const.add (Real.continuous_exp.comp hbx)
  have hexp_gz : Continuous
      (fun θ : (Fin p → ℝ) × (Fin q → ℝ) => 1 + Real.exp (θ.2 ⬝ᵥ obs.z)) :=
    continuous_const.add (Real.continuous_exp.comp hgz)
  have hinv_bx : Continuous
      (fun θ : (Fin p → ℝ) × (Fin q → ℝ) => (1 + Real.exp (θ.1 ⬝ᵥ obs.x))⁻¹) :=
    hexp_bx.inv₀ fun θ => (one_add_exp_pos (θ.1 ⬝ᵥ obs.x)).ne'
  have hlog1 : Continuous (fun θ : (Fin p → ℝ) × (Fin q → ℝ) =>
      Real.log (Real.exp (θ.2 ⬝ᵥ obs.z) + (1 + Real.exp (θ.1 ⬝ᵥ obs.x))⁻¹)) :=
    ((Real.continuous_exp.comp hgz).add hinv_bx).log
      fun θ => (exp_add_inv_one_add_exp_pos (θ.1 ⬝ᵥ obs.x) (θ.2 ⬝ᵥ obs.z)).ne'
  have hlog2 : Continuous (fun θ : (Fin p → ℝ) × (Fin q → ℝ) =>
      Real.log (1 + Real.exp (θ.2 ⬝ᵥ obs.z))) :=
    hexp_gz.log fun θ => (one_add_exp_pos (θ.2 ⬝ᵥ obs.z)).ne'
  have hlog3 : Continuous (fun θ : (Fin p → ℝ) × (Fin q → ℝ) =>
      Real.log (1 + Real.exp (θ.1 ⬝ᵥ obs.x))) :=
    hexp_bx.log fun θ => (one_add_exp_pos (θ.1 ⬝ᵥ obs.x)).ne'
  exact ((continuous_const.mul hlog1).sub hlog2).add
    (continuous_const.mul ((continuous_const.mul hbx).sub hlog3))

/-- The sample log-likelihood $l_n(\beta, \gamma)$ is continuous on
$\mathbb{R}^p \times \mathbb{R}^q$. -/
theorem continuous_logLikelihood {p q n : ℕ} (sample : Fin n → Observation p q) :
    Continuous (fun θ : (Fin p → ℝ) × (Fin q → ℝ) => logLikelihood sample θ.1 θ.2) := by
  simp only [logLikelihood_def]
  exact continuous_finset_sum_real Finset.univ fun i _ => continuous_obsLogLikelihood (sample i)

/-! ## Joint Euclidean Parameter Space $\theta = (\beta', \gamma')'$ -/

/-- Canonical Euclidean joint parameter space $\mathbb{R}^{p + q}$ realized as
`EuclideanSpace ℝ (Fin p ⊕ Fin q)` for $\theta = (\beta', \gamma')'$. -/
abbrev ParamSpace (p q : ℕ) : Type :=
  EuclideanSpace ℝ (Fin p ⊕ Fin q)

/-- Constructs a joint parameter vector $\theta = (\beta', \gamma')' \in \mathrm{ParamSpace}\ p\ q$
from regression vectors $\beta \in \mathbb{R}^p$ and $\gamma \in \mathbb{R}^q$. -/
noncomputable def mkParam {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ) : ParamSpace p q :=
  (EuclideanSpace.equiv (Fin p ⊕ Fin q) ℝ).symm (Sum.elim β γ)

/-- Extracts the susceptible-state parameter $\beta \in \mathbb{R}^p$ from
$\theta \in \mathrm{ParamSpace}\ p\ q$. -/
def paramBeta {p q : ℕ} (θ : ParamSpace p q) : Fin p → ℝ :=
  fun i => θ (Sum.inl i)

/-- Extracts the zero-inflation parameter $\gamma \in \mathbb{R}^q$ from
$\theta \in \mathrm{ParamSpace}\ p\ q$. -/
def paramGamma {p q : ℕ} (θ : ParamSpace p q) : Fin q → ℝ :=
  fun j => θ (Sum.inr j)

/-- Definitional unfolding of `mkParam`. -/
theorem mkParam_def {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    mkParam β γ = (EuclideanSpace.equiv (Fin p ⊕ Fin q) ℝ).symm (Sum.elim β γ) := by
  rfl

/-- Definitional unfolding of `paramBeta`. -/
theorem paramBeta_def {p q : ℕ} (θ : ParamSpace p q) :
    paramBeta θ = fun i => θ (Sum.inl i) := by
  rfl

/-- Definitional unfolding of `paramGamma`. -/
theorem paramGamma_def {p q : ℕ} (θ : ParamSpace p q) :
    paramGamma θ = fun j => θ (Sum.inr j) := by
  rfl

@[simp]
theorem mkParam_apply_inl {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ) (i : Fin p) :
    mkParam β γ (Sum.inl i) = β i := by
  rfl

@[simp]
theorem mkParam_apply_inr {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ) (j : Fin q) :
    mkParam β γ (Sum.inr j) = γ j := by
  rfl

@[simp]
theorem paramBeta_mkParam {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    paramBeta (mkParam β γ) = β := by
  ext i; rfl

@[simp]
theorem paramGamma_mkParam {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    paramGamma (mkParam β γ) = γ := by
  ext j; rfl

@[simp]
theorem mkParam_paramBeta_paramGamma {p q : ℕ} (θ : ParamSpace p q) :
    mkParam (paramBeta θ) (paramGamma θ) = θ := by
  ext idx
  rcases idx with i | j <;> rfl

@[simp]
theorem paramBeta_zero {p q : ℕ} : paramBeta (0 : ParamSpace p q) = 0 := by
  ext i; rfl

@[simp]
theorem paramGamma_zero {p q : ℕ} : paramGamma (0 : ParamSpace p q) = 0 := by
  ext j; rfl

/-- Two vectors in `ParamSpace p q` are equal iff their `paramBeta` and `paramGamma` components
coincide. -/
theorem paramSpace_ext_iff {p q : ℕ} {θ₁ θ₂ : ParamSpace p q} :
    θ₁ = θ₂ ↔ paramBeta θ₁ = paramBeta θ₂ ∧ paramGamma θ₁ = paramGamma θ₂ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hβ, hγ⟩
    rw [← mkParam_paramBeta_paramGamma θ₁, ← mkParam_paramBeta_paramGamma θ₂, hβ, hγ]

/-- Coordinate bound $|(\beta(\theta_1) - \beta(\theta_2))_i| \le \|\theta_1 - \theta_2\|_2$. -/
theorem abs_paramBeta_sub_le_dist {p q : ℕ} (θ₁ θ₂ : ParamSpace p q) (i : Fin p) :
    |paramBeta θ₁ i - paramBeta θ₂ i| ≤ dist θ₁ θ₂ := by
  rw [dist_eq_norm]
  simpa [paramBeta_def, Real.norm_eq_abs] using PiLp.norm_apply_le (θ₁ - θ₂) (Sum.inl i)

/-- Coordinate bound $|(\gamma(\theta_1) - \gamma(\theta_2))_j| \le \|\theta_1 - \theta_2\|_2$. -/
theorem abs_paramGamma_sub_le_dist {p q : ℕ} (θ₁ θ₂ : ParamSpace p q) (j : Fin q) :
    |paramGamma θ₁ j - paramGamma θ₂ j| ≤ dist θ₁ θ₂ := by
  rw [dist_eq_norm]
  simpa [paramGamma_def, Real.norm_eq_abs] using PiLp.norm_apply_le (θ₁ - θ₂) (Sum.inr j)

/-- Continuity of `paramBeta` on `ParamSpace p q`. -/
theorem continuous_paramBeta {p q : ℕ} :
    Continuous (paramBeta : ParamSpace p q → Fin p → ℝ) := by
  rw [continuous_pi_iff]
  intro i
  exact (continuous_apply (Sum.inl i)).comp
    (EuclideanSpace.equiv (Fin p ⊕ Fin q) ℝ).continuous

/-- Continuity of `paramGamma` on `ParamSpace p q`. -/
theorem continuous_paramGamma {p q : ℕ} :
    Continuous (paramGamma : ParamSpace p q → Fin q → ℝ) := by
  rw [continuous_pi_iff]
  intro j
  exact (continuous_apply (Sum.inr j)).comp
    (EuclideanSpace.equiv (Fin p ⊕ Fin q) ℝ).continuous

/-- Continuity of `mkParam` from `(Fin p → ℝ) × (Fin q → ℝ)` into `ParamSpace p q`. -/
theorem continuous_mkParam {p q : ℕ} :
    Continuous (fun pair : (Fin p → ℝ) × (Fin q → ℝ) => mkParam pair.1 pair.2) := by
  refine (EuclideanSpace.equiv (Fin p ⊕ Fin q) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  rintro (i | j)
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply j).comp continuous_snd

/-- Continuity of `obsLogLikelihood` on `ParamSpace p q`. -/
theorem continuous_obsLogLikelihood_paramSpace {p q : ℕ} (obs : Observation p q) :
    Continuous (fun θ : ParamSpace p q => obsLogLikelihood (paramBeta θ) (paramGamma θ) obs) := by
  have hpair : Continuous (fun θ : ParamSpace p q => (paramBeta θ, paramGamma θ)) :=
    Continuous.prodMk continuous_paramBeta continuous_paramGamma
  exact Continuous.comp (continuous_obsLogLikelihood obs) hpair

/-- Continuity of `logLikelihood` on `ParamSpace p q`. -/
theorem continuous_logLikelihood_paramSpace {p q n : ℕ} (sample : Fin n → Observation p q) :
    Continuous (fun θ : ParamSpace p q => logLikelihood sample (paramBeta θ) (paramGamma θ)) := by
  simp only [logLikelihood_def]
  exact continuous_finset_sum_real Finset.univ fun i _ =>
    continuous_obsLogLikelihood_paramSpace (sample i)

end Papers.arxiv_2502_16574
