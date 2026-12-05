module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Garcia Rasines, G. Alastair Young,
   "Sampling models for selective inference", arXiv:2502.02213,
   https://arxiv.org/abs/2502.02213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02213.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Group.Integral

/-!
# Section 3: Sampling Models for Selective Inference

This module formalizes Section 3 (*Sampling models*,
`sn-article.tex:188-280`) of Daniel García Rasines and G. Alastair Young,
*Sampling models for selective inference* (`arXiv:2502.02213`).

## Main declarations

- `Papers.arxiv_2502_02213.condSelectionProb` / `jointSelectionProb` / `condSelectiveDensity` /
  `uncondSelectiveDensity`: conditional vs. unconditional selective sampling models for a minimal
  sufficient statistic $(T, A)$ with ancillary $A$ (`sn-article.tex:210-218`), together with
  marginal preservation (`integral_condSelectiveDensity_marginal_A`) and marginal distortion
  (`integral_uncondSelectiveDensity_marginal_A`).
- `Papers.arxiv_2502_02213.stdNormalCDF` / `randomSampleSizeUncondSelectiveDensity` /
  `randomSampleSizeSelectiveMarginalPMF` / `randomSampleSizeCondSelectiveDensity`: Example 3
  (*Random sample size*, `sn-article.tex:192-206`).
- `Papers.arxiv_2502_02213.locationLikelihoodProd` / `locationNormConst` /
  `locationNormConst_eq_zero` / `locationCondDensity` / `locationPValue` /
  `locationSelectiveDensity`: Example 4 (*Location model*, `sn-article.tex:220-234`).
- `Papers.arxiv_2502_02213.nuisanceCondSelectiveDensity` / `nuisanceUncondSelectiveDensity` /
  `expFamilyJointDensity` / `expFamilyCondDensity_eq_free_of_nuisance`: selection models with
  nuisance parameters $\theta = (\psi, \chi)$ and nuisance parameter elimination in full
  exponential families (`sn-article.tex:236-251`).
- `Papers.arxiv_2502_02213.winnerFirstSelection` / `winnerJointSelectiveDensity` /
  `winnerCondSelectiveDensity` / `winnerJointSelectiveDensity_cond_eq`: Example 5
  (*Inference on winners*, Equations `\label{EQ: selmean1}` and
  `\label{EQ: selmean2}`, `sn-article.tex:254-271`).
-/

public section

namespace Papers.arxiv_2502_02213

open MeasureTheory ProbabilityTheory
open scoped BigOperators

universe u v w

/-! ### Conditional vs. Unconditional Selective Models (`sn-article.tex:210-218`) -/

/-- The conditional selection probability
$\varphi(\theta; a) = \mathbb{E}_\theta[p(T, A) \mid A = a] =
\int_{\mathcal{T}} f_{T \mid A}(t \mid a; \theta) p(t, a) \, d\mu_T(t)$
given observed ancillary statistic $A = a$ (`sn-article.tex:218`). -/
noncomputable def condSelectionProb {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] (μT : Measure 𝒯) (fTA : Θ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (θ : Θ) (a : 𝒜) : ℝ :=
  ∫ t, fTA θ a t * p t a ∂μT

lemma condSelectionProb_def {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] (μT : Measure 𝒯) (fTA : Θ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ) :
    condSelectionProb μT fTA p = fun θ a ↦ ∫ t, fTA θ a t * p t a ∂μT := by rfl

@[simp]
lemma condSelectionProb_apply {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] (μT : Measure 𝒯) (fTA : Θ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (θ : Θ) (a : 𝒜) :
    condSelectionProb μT fTA p θ a = ∫ t, fTA θ a t * p t a ∂μT := by rfl

/-- The unconditional selection probability
$\varphi(\theta) = \int_{\mathcal{A}} f_A(a) \varphi(\theta; a) \, d\mu_A(a)$
averaged over the distribution of $A$ (`sn-article.tex:216-218`). -/
noncomputable def jointSelectionProb {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : 𝒜 → ℝ) (fTA : Θ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ) (θ : Θ) : ℝ :=
  ∫ a, fA a * condSelectionProb μT fTA p θ a ∂μA

lemma jointSelectionProb_def {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : 𝒜 → ℝ) (fTA : Θ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ) :
    jointSelectionProb μA μT fA fTA p =
      fun θ ↦ ∫ a, fA a * condSelectionProb μT fTA p θ a ∂μA := by rfl

@[simp]
lemma jointSelectionProb_apply {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : 𝒜 → ℝ) (fTA : Θ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ) (θ : Θ) :
    jointSelectionProb μA μT fA fTA p θ =
      ∫ a, fA a * condSelectionProb μT fTA p θ a ∂μA := by rfl

/-- The conditional selective density
$f_S(t, a; \theta) = \frac{f_A(a) f_{T \mid A}(t \mid a; \theta) p(t, a)}{\varphi(\theta; a)}$
when selection complies with the Conditionality Principle (`sn-article.tex:212`). -/
noncomputable def condSelectiveDensity {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] (μT : Measure 𝒯) (fA : 𝒜 → ℝ) (fTA : Θ → 𝒜 → 𝒯 → ℝ)
    (p : 𝒯 → 𝒜 → ℝ) (θ : Θ) (t : 𝒯) (a : 𝒜) : ℝ :=
  fA a * fTA θ a t * p t a / condSelectionProb μT fTA p θ a

lemma condSelectiveDensity_def {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] (μT : Measure 𝒯) (fA : 𝒜 → ℝ) (fTA : Θ → 𝒜 → 𝒯 → ℝ)
    (p : 𝒯 → 𝒜 → ℝ) :
    condSelectiveDensity μT fA fTA p =
      fun θ t a ↦ fA a * fTA θ a t * p t a / condSelectionProb μT fTA p θ a := by rfl

@[simp]
lemma condSelectiveDensity_apply {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] (μT : Measure 𝒯) (fA : 𝒜 → ℝ) (fTA : Θ → 𝒜 → 𝒯 → ℝ)
    (p : 𝒯 → 𝒜 → ℝ) (θ : Θ) (t : 𝒯) (a : 𝒜) :
    condSelectiveDensity μT fA fTA p θ t a =
      fA a * fTA θ a t * p t a / condSelectionProb μT fTA p θ a := by rfl

/-- The unconditional selective density
$f_S(t, a; \theta) = \frac{f_A(a) f_{T \mid A}(t \mid a; \theta) p(t, a)}{\varphi(\theta)}$
(`sn-article.tex:216`). -/
noncomputable def uncondSelectiveDensity {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : 𝒜 → ℝ) (fTA : Θ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (θ : Θ) (t : 𝒯) (a : 𝒜) : ℝ :=
  fA a * fTA θ a t * p t a / jointSelectionProb μA μT fA fTA p θ

lemma uncondSelectiveDensity_def {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : 𝒜 → ℝ) (fTA : Θ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ) :
    uncondSelectiveDensity μA μT fA fTA p =
      fun θ t a ↦ fA a * fTA θ a t * p t a / jointSelectionProb μA μT fA fTA p θ := by rfl

@[simp]
lemma uncondSelectiveDensity_apply {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : 𝒜 → ℝ) (fTA : Θ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (θ : Θ) (t : 𝒯) (a : 𝒜) :
    uncondSelectiveDensity μA μT fA fTA p θ t a =
      fA a * fTA θ a t * p t a / jointSelectionProb μA μT fA fTA p θ := by rfl

/-- In the conditional selective model (`sn-article.tex:212`), the marginal density of $A$ after
conditioning on selection remains equal to the parameter-free unconditional density $f_A(a)$
whenever $\varphi(\theta; a) \neq 0$. -/
theorem integral_condSelectiveDensity_marginal_A {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] (μT : Measure 𝒯) (fA : 𝒜 → ℝ) (fTA : Θ → 𝒜 → 𝒯 → ℝ)
    (p : 𝒯 → 𝒜 → ℝ) (θ : Θ) (a : 𝒜) (hφ : condSelectionProb μT fTA p θ a ≠ 0) :
    ∫ t, condSelectiveDensity μT fA fTA p θ t a ∂μT = fA a := by
  simp only [condSelectiveDensity_apply]
  have hrew :
      (fun t : 𝒯 ↦ fA a * fTA θ a t * p t a / condSelectionProb μT fTA p θ a) =
        fun t : 𝒯 ↦ fA a * (fTA θ a t * p t a) / condSelectionProb μT fTA p θ a := by
    ext t; ring
  rw [hrew, integral_div, integral_const_mul, ← condSelectionProb_apply,
    mul_div_cancel_right₀ _ hφ]

/-- In the unconditional selective model (`sn-article.tex:216`), the marginal density of $A$ after
conditioning on selection becomes $\frac{\varphi(\theta; a)}{\varphi(\theta)} f_A(a)$, which
depends on $\theta$ whenever $\varphi(\theta; a)$ varies with $a$ (`sn-article.tex:208-218`). -/
theorem integral_uncondSelectiveDensity_marginal_A {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : 𝒜 → ℝ) (fTA : Θ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ) (θ : Θ) (a : 𝒜) :
    ∫ t, uncondSelectiveDensity μA μT fA fTA p θ t a ∂μT =
      fA a * condSelectionProb μT fTA p θ a / jointSelectionProb μA μT fA fTA p θ := by
  simp only [uncondSelectiveDensity_apply]
  have hrew :
      (fun t : 𝒯 ↦ fA a * fTA θ a t * p t a / jointSelectionProb μA μT fA fTA p θ) =
        fun t : 𝒯 ↦ fA a * (fTA θ a t * p t a) / jointSelectionProb μA μT fA fTA p θ := by
    ext t; ring
  rw [hrew, integral_div, integral_const_mul, ← condSelectionProb_apply]

/-- Both the conditional selective model (`sn-article.tex:212`) and the unconditional selective
model (`sn-article.tex:216`) induce the exact same conditional density
$\frac{f_{T \mid A}(t \mid a; \theta) p(t, a)}{\varphi(\theta; a)}$ for $T$ given $A = a$ whenever
$f_A(a) \neq 0$ and $\varphi(\theta) \neq 0$. -/
theorem uncondSelectiveDensity_div_marginal_eq {𝒯 : Type u} {𝒜 : Type v} {Θ : Type w}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : 𝒜 → ℝ) (fTA : Θ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ) (θ : Θ) (t : 𝒯) (a : 𝒜)
    (hfA : fA a ≠ 0) (hφ : jointSelectionProb μA μT fA fTA p θ ≠ 0) :
    uncondSelectiveDensity μA μT fA fTA p θ t a /
      (∫ t', uncondSelectiveDensity μA μT fA fTA p θ t' a ∂μT) =
      fTA θ a t * p t a / condSelectionProb μT fTA p θ a := by
  rw [integral_uncondSelectiveDensity_marginal_A, uncondSelectiveDensity_apply,
    div_div_div_cancel_right₀ hφ, mul_assoc, mul_div_mul_left _ _ hfA]

/-! ### Example 3: Random Sample Size (`\label{EX: random_N}`, `sn-article.tex:192-206`) -/

/-- The standard normal cumulative distribution function
$\Phi(z) = \int_{-\infty}^z \frac{1}{\sqrt{2\pi}} e^{-u^2/2} \, du$ (`sn-article.tex:195-204`). -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  ∫ u in Set.Iic z, gaussianPDFReal 0 1 u

lemma stdNormalCDF_def (z : ℝ) :
    stdNormalCDF z = ∫ u in Set.Iic z, gaussianPDFReal 0 1 u := by rfl

@[simp]
lemma stdNormalCDF_apply (z : ℝ) :
    stdNormalCDF z = ∫ u in Set.Iic z, gaussianPDFReal 0 1 u := by rfl

/-- The conditional selection probability $\Phi(\theta n_1^{1/2} - c)$ given sample size $N_1 = n_1$
in Example 3 (`\label{EX: random_N}`, `sn-article.tex:195-204`, with $c = 1.96$). -/
noncomputable def randomSampleSizeCondProb (c : ℝ) (θ : ℝ) (n₁ : ℕ) : ℝ :=
  stdNormalCDF (θ * Real.sqrt (n₁ : ℝ) - c)

lemma randomSampleSizeCondProb_def (c : ℝ) :
    randomSampleSizeCondProb c =
      fun (θ : ℝ) (n₁ : ℕ) ↦ stdNormalCDF (θ * Real.sqrt (n₁ : ℝ) - c) := by rfl

@[simp]
lemma randomSampleSizeCondProb_apply (c : ℝ) (θ : ℝ) (n₁ : ℕ) :
    randomSampleSizeCondProb c θ n₁ = stdNormalCDF (θ * Real.sqrt (n₁ : ℝ) - c) := by rfl

/-- The unconditional selection probability
$\sum_{\tilde n_1} f_{N_1}(\tilde n_1) \Phi(\theta \tilde n_1^{1/2} - c)$ in Example 3
(`\label{EX: random_N}`, `sn-article.tex:195`). -/
noncomputable def randomSampleSizeTotalProb (fN1 : ℕ → ℝ) (c : ℝ) (θ : ℝ) : ℝ :=
  ∑' n₁ : ℕ, fN1 n₁ * randomSampleSizeCondProb c θ n₁

lemma randomSampleSizeTotalProb_def (fN1 : ℕ → ℝ) (c : ℝ) :
    randomSampleSizeTotalProb fN1 c =
      fun θ ↦ ∑' n₁ : ℕ, fN1 n₁ * randomSampleSizeCondProb c θ n₁ := by rfl

@[simp]
lemma randomSampleSizeTotalProb_apply (fN1 : ℕ → ℝ) (c : ℝ) (θ : ℝ) :
    randomSampleSizeTotalProb fN1 c θ =
      ∑' n₁ : ℕ, fN1 n₁ * randomSampleSizeCondProb c θ n₁ := by rfl

/-- The unconditional selective density of $(N_1, Y_1, \ldots, Y_n)$ in Example 3
(`\label{EX: random_N}`, `sn-article.tex:195`):
$f_S(n_1, y; \theta) =
\frac{f_{N_1}(n_1) f(y \mid n_1; \theta) p(n_1, y)}
     {\sum_{\tilde n_1} f_{N_1}(\tilde n_1) \Phi(\theta \tilde n_1^{1/2} - c)}$. -/
noncomputable def randomSampleSizeUncondSelectiveDensity {𝒴 : Type u}
    (fN1 : ℕ → ℝ) (fY : ℝ → ℕ → 𝒴 → ℝ) (p : ℕ → 𝒴 → ℝ) (c : ℝ)
    (θ : ℝ) (n₁ : ℕ) (y : 𝒴) : ℝ :=
  fN1 n₁ * fY θ n₁ y * p n₁ y / randomSampleSizeTotalProb fN1 c θ

lemma randomSampleSizeUncondSelectiveDensity_def {𝒴 : Type u}
    (fN1 : ℕ → ℝ) (fY : ℝ → ℕ → 𝒴 → ℝ) (p : ℕ → 𝒴 → ℝ) (c : ℝ) :
    randomSampleSizeUncondSelectiveDensity fN1 fY p c =
      fun θ n₁ y ↦ fN1 n₁ * fY θ n₁ y * p n₁ y / randomSampleSizeTotalProb fN1 c θ := by rfl

@[simp]
lemma randomSampleSizeUncondSelectiveDensity_apply {𝒴 : Type u}
    (fN1 : ℕ → ℝ) (fY : ℝ → ℕ → 𝒴 → ℝ) (p : ℕ → 𝒴 → ℝ) (c : ℝ)
    (θ : ℝ) (n₁ : ℕ) (y : 𝒴) :
    randomSampleSizeUncondSelectiveDensity fN1 fY p c θ n₁ y =
      fN1 n₁ * fY θ n₁ y * p n₁ y / randomSampleSizeTotalProb fN1 c θ := by rfl

/-- The selective marginal probability mass function of the sample size $N_1$ in the unconditional
selective model of Example 3 (`\label{EX: random_N}`, `sn-article.tex:199`):
$f_S(n_1; \theta) =
\frac{f_{N_1}(n_1) \Phi(\theta n_1^{1/2} - c)}
     {\sum_{\tilde n_1} f_{N_1}(\tilde n_1) \Phi(\theta \tilde n_1^{1/2} - c)}$. -/
noncomputable def randomSampleSizeSelectiveMarginalPMF (fN1 : ℕ → ℝ) (c : ℝ)
    (θ : ℝ) (n₁ : ℕ) : ℝ :=
  fN1 n₁ * randomSampleSizeCondProb c θ n₁ / randomSampleSizeTotalProb fN1 c θ

lemma randomSampleSizeSelectiveMarginalPMF_def (fN1 : ℕ → ℝ) (c : ℝ) :
    randomSampleSizeSelectiveMarginalPMF fN1 c =
      fun θ n₁ ↦ fN1 n₁ * randomSampleSizeCondProb c θ n₁ /
        randomSampleSizeTotalProb fN1 c θ := by rfl

@[simp]
lemma randomSampleSizeSelectiveMarginalPMF_apply (fN1 : ℕ → ℝ) (c : ℝ) (θ : ℝ) (n₁ : ℕ) :
    randomSampleSizeSelectiveMarginalPMF fN1 c θ n₁ =
      fN1 n₁ * randomSampleSizeCondProb c θ n₁ / randomSampleSizeTotalProb fN1 c θ := by rfl

/-- The conditional selective density of $(N_1, Y_1, \ldots, Y_n)$ in Example 3
(`\label{EQ: sample size}`, `sn-article.tex:203`):
$f_S(n_1, y; \theta) =
\frac{f_{N_1}(n_1) f(y \mid n_1; \theta) p(n_1, y)}{\Phi(\theta n_1^{1/2} - c)}$. -/
noncomputable def randomSampleSizeCondSelectiveDensity {𝒴 : Type u}
    (fN1 : ℕ → ℝ) (fY : ℝ → ℕ → 𝒴 → ℝ) (p : ℕ → 𝒴 → ℝ) (c : ℝ)
    (θ : ℝ) (n₁ : ℕ) (y : 𝒴) : ℝ :=
  fN1 n₁ * fY θ n₁ y * p n₁ y / randomSampleSizeCondProb c θ n₁

lemma randomSampleSizeCondSelectiveDensity_def {𝒴 : Type u}
    (fN1 : ℕ → ℝ) (fY : ℝ → ℕ → 𝒴 → ℝ) (p : ℕ → 𝒴 → ℝ) (c : ℝ) :
    randomSampleSizeCondSelectiveDensity fN1 fY p c =
      fun θ n₁ y ↦ fN1 n₁ * fY θ n₁ y * p n₁ y / randomSampleSizeCondProb c θ n₁ := by rfl

@[simp]
lemma randomSampleSizeCondSelectiveDensity_apply {𝒴 : Type u}
    (fN1 : ℕ → ℝ) (fY : ℝ → ℕ → 𝒴 → ℝ) (p : ℕ → 𝒴 → ℝ) (c : ℝ)
    (θ : ℝ) (n₁ : ℕ) (y : 𝒴) :
    randomSampleSizeCondSelectiveDensity fN1 fY p c θ n₁ y =
      fN1 n₁ * fY θ n₁ y * p n₁ y / randomSampleSizeCondProb c θ n₁ := by rfl

/-- Integrating `randomSampleSizeUncondSelectiveDensity` over $y$ yields the parameter-dependent
marginal PMF `randomSampleSizeSelectiveMarginalPMF` (`sn-article.tex:195-199`). -/
theorem integral_randomSampleSizeUncondSelectiveDensity {𝒴 : Type u} [MeasurableSpace 𝒴]
    (μY : Measure 𝒴) (fN1 : ℕ → ℝ) (fY : ℝ → ℕ → 𝒴 → ℝ) (p : ℕ → 𝒴 → ℝ)
    (c θ : ℝ) (n₁ : ℕ)
    (hcond : ∫ y, fY θ n₁ y * p n₁ y ∂μY = randomSampleSizeCondProb c θ n₁) :
    ∫ y, randomSampleSizeUncondSelectiveDensity fN1 fY p c θ n₁ y ∂μY =
      randomSampleSizeSelectiveMarginalPMF fN1 c θ n₁ := by
  simp only [randomSampleSizeUncondSelectiveDensity_apply,
    randomSampleSizeSelectiveMarginalPMF_apply]
  have hrew :
      (fun y : 𝒴 ↦ fN1 n₁ * fY θ n₁ y * p n₁ y / randomSampleSizeTotalProb fN1 c θ) =
        fun y : 𝒴 ↦ fN1 n₁ * (fY θ n₁ y * p n₁ y) / randomSampleSizeTotalProb fN1 c θ := by
    ext y; ring
  rw [hrew, integral_div, integral_const_mul, hcond]

/-- In the unconditional selective model of Example 3 (`sn-article.tex:199-201`), the ratio of
selective sample-size probabilities between $n_1$ and $n_1'$ is
$\frac{f_{N_1}(n_1) \Phi(\theta n_1^{1/2} - c)}{f_{N_1}(n_1') \Phi(\theta (n_1')^{1/2} - c)}$,
demonstrating that $N_1$ is no longer independent of $\theta$. -/
theorem randomSampleSizeSelectiveMarginalPMF_ratio (fN1 : ℕ → ℝ) (c θ : ℝ) (n₁ n₁' : ℕ)
    (hZ : randomSampleSizeTotalProb fN1 c θ ≠ 0) :
    randomSampleSizeSelectiveMarginalPMF fN1 c θ n₁ /
      randomSampleSizeSelectiveMarginalPMF fN1 c θ n₁' =
      (fN1 n₁ * randomSampleSizeCondProb c θ n₁) /
        (fN1 n₁' * randomSampleSizeCondProb c θ n₁') := by
  simp only [randomSampleSizeSelectiveMarginalPMF_apply]
  exact div_div_div_cancel_right₀ hZ _ _

/-- Integrating `randomSampleSizeCondSelectiveDensity` (`\label{EQ: sample size}`,
`sn-article.tex:203`) over $y$ recovers the unconditional sample-size PMF $f_{N_1}(n_1)$, which is
completely independent of $\theta$ (`sn-article.tex:203-205`). -/
theorem integral_randomSampleSizeCondSelectiveDensity {𝒴 : Type u} [MeasurableSpace 𝒴]
    (μY : Measure 𝒴) (fN1 : ℕ → ℝ) (fY : ℝ → ℕ → 𝒴 → ℝ) (p : ℕ → 𝒴 → ℝ)
    (c θ : ℝ) (n₁ : ℕ)
    (hcond : ∫ y, fY θ n₁ y * p n₁ y ∂μY = randomSampleSizeCondProb c θ n₁)
    (hΦ : randomSampleSizeCondProb c θ n₁ ≠ 0) :
    ∫ y, randomSampleSizeCondSelectiveDensity fN1 fY p c θ n₁ y ∂μY = fN1 n₁ := by
  simp only [randomSampleSizeCondSelectiveDensity_apply]
  have hrew :
      (fun y : 𝒴 ↦ fN1 n₁ * fY θ n₁ y * p n₁ y / randomSampleSizeCondProb c θ n₁) =
        fun y : 𝒴 ↦ fN1 n₁ * (fY θ n₁ y * p n₁ y) / randomSampleSizeCondProb c θ n₁ := by
    ext y; ring
  rw [hrew, integral_div, integral_const_mul, hcond, mul_div_cancel_right₀ _ hΦ]

/-! ### Example 4: Location Model (`sn-article.tex:220-234`) -/

/-- The unnormalized conditional likelihood kernel $\prod_{i=1}^n g(t + a_i - \theta)$ for the
maximum likelihood estimator $T = \hat\theta$ given the configuration statistic
$A = (Y_1 - \hat\theta, \ldots, Y_n - \hat\theta)$ in Example 4 (`sn-article.tex:221-224`). -/
def locationLikelihoodProd {n : ℕ} (g : ℝ → ℝ) (θ t : ℝ) (a : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, g (t + a i - θ)

lemma locationLikelihoodProd_def {n : ℕ} (g : ℝ → ℝ) :
    locationLikelihoodProd (n := n) g = fun θ t a ↦ ∏ i : Fin n, g (t + a i - θ) := by rfl

@[simp]
lemma locationLikelihoodProd_apply {n : ℕ} (g : ℝ → ℝ) (θ t : ℝ) (a : Fin n → ℝ) :
    locationLikelihoodProd g θ t a = ∏ i : Fin n, g (t + a i - θ) := by rfl

/-- The normalizing constant
$c(\theta, a) =
\left(\int_{-\infty}^\infty \prod_{i=1}^n g(\tilde t + a_i - \theta) \, d\tilde t\right)^{-1}$
for the conditional density of $\hat\theta \mid A = a$ in Example 4 (`sn-article.tex:223-225`). -/
noncomputable def locationNormConst {n : ℕ} (g : ℝ → ℝ) (θ : ℝ) (a : Fin n → ℝ) : ℝ :=
  (∫ t : ℝ, locationLikelihoodProd g θ t a)⁻¹

lemma locationNormConst_def {n : ℕ} (g : ℝ → ℝ) :
    locationNormConst (n := n) g = fun θ a ↦ (∫ t : ℝ, locationLikelihoodProd g θ t a)⁻¹ := by rfl

@[simp]
lemma locationNormConst_apply {n : ℕ} (g : ℝ → ℝ) (θ : ℝ) (a : Fin n → ℝ) :
    locationNormConst g θ a = (∫ t : ℝ, locationLikelihoodProd g θ t a)⁻¹ := by rfl

/-- Translation invariance of the normalizing constant in Example 4 (`sn-article.tex:223-227`):
$c(\theta, a) = c(0, a)$ for all $\theta \in \mathbb{R}$, justifying the substitution of $c(0, a)$
in the $p$-value formula $u(T, a)$ on line 227. -/
theorem locationNormConst_eq_zero {n : ℕ} (g : ℝ → ℝ) (θ : ℝ) (a : Fin n → ℝ) :
    locationNormConst g θ a = locationNormConst g 0 a := by
  simp only [locationNormConst_apply, locationLikelihoodProd_apply]
  congr 1
  have hrew :
      (fun t : ℝ ↦ ∏ i : Fin n, g (t + a i - θ)) =
        fun t : ℝ ↦ ∏ i : Fin n, g ((t - θ) + a i - 0) := by
    ext t
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  rw [hrew, integral_sub_right_eq_self (fun u : ℝ ↦ ∏ i : Fin n, g (u + a i - 0)) θ]

/-- The conditional density
$f_{T \mid A}(t \mid a; \theta) = c(\theta, a) \prod_{i=1}^n g(t + a_i - \theta)$
of $\hat\theta \mid A = a$ in Example 4 (`sn-article.tex:223`). -/
noncomputable def locationCondDensity {n : ℕ} (g : ℝ → ℝ) (θ : ℝ) (a : Fin n → ℝ) (t : ℝ) : ℝ :=
  locationNormConst g θ a * locationLikelihoodProd g θ t a

lemma locationCondDensity_def {n : ℕ} (g : ℝ → ℝ) :
    locationCondDensity (n := n) g =
      fun θ a t ↦ locationNormConst g θ a * locationLikelihoodProd g θ t a := by rfl

@[simp]
lemma locationCondDensity_apply {n : ℕ} (g : ℝ → ℝ) (θ : ℝ) (a : Fin n → ℝ) (t : ℝ) :
    locationCondDensity g θ a t = locationNormConst g θ a * locationLikelihoodProd g θ t a := by rfl

/-- The conditional $p$-value
$u(t, a) = c(0, a) \int_t^\infty \prod_{i=1}^n g(\tilde t + a_i) \, d\tilde t$
for testing $\theta = 0$ conditionally on the configuration $A = a$ in Example 4
(`sn-article.tex:227`). -/
noncomputable def locationPValue {n : ℕ} (g : ℝ → ℝ) (t : ℝ) (a : Fin n → ℝ) : ℝ :=
  locationNormConst g 0 a * ∫ u in Set.Ioi t, ∏ i : Fin n, g (u + a i)

lemma locationPValue_def {n : ℕ} (g : ℝ → ℝ) :
    locationPValue (n := n) g =
      fun t a ↦ locationNormConst g 0 a * ∫ u in Set.Ioi t, ∏ i : Fin n, g (u + a i) := by rfl

@[simp]
lemma locationPValue_apply {n : ℕ} (g : ℝ → ℝ) (t : ℝ) (a : Fin n → ℝ) :
    locationPValue g t a =
      locationNormConst g 0 a * ∫ u in Set.Ioi t, ∏ i : Fin n, g (u + a i) := by rfl

/-- The selection rule $p(t, a) = \mathbf{1}\{u(t, a) \le \alpha\}$ in Example 4
(`sn-article.tex:233`). -/
noncomputable def locationSelectionRule {n : ℕ} (g : ℝ → ℝ) (α : ℝ)
    (t : ℝ) (a : Fin n → ℝ) : ℝ :=
  indicatorSelection {t' : ℝ | locationPValue g t' a ≤ α} t

lemma locationSelectionRule_def {n : ℕ} (g : ℝ → ℝ) (α : ℝ) :
    locationSelectionRule (n := n) g α =
      fun t a ↦ indicatorSelection {t' : ℝ | locationPValue g t' a ≤ α} t := by rfl

@[simp]
lemma locationSelectionRule_apply {n : ℕ} (g : ℝ → ℝ) (α : ℝ) (t : ℝ) (a : Fin n → ℝ) :
    locationSelectionRule g α t a =
      indicatorSelection {t' : ℝ | locationPValue g t' a ≤ α} t := by rfl

/-- The selective density of $(\hat\theta, A)$ in Example 4 (`sn-article.tex:231`):
$f_S(t, a; \theta) =
\frac{f(a) c(\theta, a) \prod_{i=1}^n g(t + a_i - \theta) p(t, a)}
     {\mathbb{P}_\theta(u(T, a) \le \alpha \mid a)}$. -/
noncomputable def locationSelectiveDensity {n : ℕ} (fA : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ)
    (α θ t : ℝ) (a : Fin n → ℝ) : ℝ :=
  condSelectiveDensity volume fA (locationCondDensity g) (locationSelectionRule g α) θ t a

lemma locationSelectiveDensity_def {n : ℕ} (fA : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ) (α : ℝ) :
    locationSelectiveDensity fA g α =
      condSelectiveDensity volume fA (locationCondDensity g) (locationSelectionRule g α) := by rfl

@[simp]
lemma locationSelectiveDensity_apply {n : ℕ} (fA : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ)
    (α θ t : ℝ) (a : Fin n → ℝ) :
    locationSelectiveDensity fA g α θ t a =
      condSelectiveDensity volume fA (locationCondDensity g) (locationSelectionRule g α) θ t a := by
  rfl

/-! ### Nuisance Parameters and Full Exponential Families (`sn-article.tex:236-251`) -/

/-- The conditional selective density in a nuisance-parameter model $\theta = (\psi, \chi)$ where
$T \mid A$ is free of $\chi$ (`sn-article.tex:238`):
$f_S(t, a; \psi, \chi) =
\frac{f_A(a; \psi, \chi) f_{T \mid A}(t \mid a; \psi) p(t, a)}{\varphi(\psi; a)}$. -/
noncomputable def nuisanceCondSelectiveDensity {𝒯 : Type u} {𝒜 : Type v}
    {Θ₁ : Type*} {Θ₂ : Type*} [MeasurableSpace 𝒯] (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (ψ : Θ₁) (χ : Θ₂) (t : 𝒯) (a : 𝒜) : ℝ :=
  fA ψ χ a * fTA ψ a t * p t a / condSelectionProb μT fTA p ψ a

lemma nuisanceCondSelectiveDensity_def {𝒯 : Type u} {𝒜 : Type v}
    {Θ₁ : Type*} {Θ₂ : Type*} [MeasurableSpace 𝒯] (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ) :
    nuisanceCondSelectiveDensity μT fA fTA p =
      fun ψ χ t a ↦ fA ψ χ a * fTA ψ a t * p t a / condSelectionProb μT fTA p ψ a := by rfl

@[simp]
lemma nuisanceCondSelectiveDensity_apply {𝒯 : Type u} {𝒜 : Type v}
    {Θ₁ : Type*} {Θ₂ : Type*} [MeasurableSpace 𝒯] (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (ψ : Θ₁) (χ : Θ₂) (t : 𝒯) (a : 𝒜) :
    nuisanceCondSelectiveDensity μT fA fTA p ψ χ t a =
      fA ψ χ a * fTA ψ a t * p t a / condSelectionProb μT fTA p ψ a := by rfl

/-- The unconditional selective density in a nuisance-parameter model $\theta = (\psi, \chi)$
(`sn-article.tex:242`):
$f_S(t, a; \psi, \chi) =
\frac{f_A(a; \psi, \chi) f_{T \mid A}(t \mid a; \psi) p(t, a)}{\varphi(\psi, \chi)}$. -/
noncomputable def nuisanceUncondSelectiveDensity {𝒯 : Type u} {𝒜 : Type v}
    {Θ₁ : Type*} {Θ₂ : Type*} [MeasurableSpace 𝒯] [MeasurableSpace 𝒜]
    (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (ψ : Θ₁) (χ : Θ₂) (t : 𝒯) (a : 𝒜) : ℝ :=
  fA ψ χ a * fTA ψ a t * p t a /
    jointSelectionProb μA μT (fA ψ χ) fTA p ψ

lemma nuisanceUncondSelectiveDensity_def {𝒯 : Type u} {𝒜 : Type v}
    {Θ₁ : Type*} {Θ₂ : Type*} [MeasurableSpace 𝒯] [MeasurableSpace 𝒜]
    (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ) :
    nuisanceUncondSelectiveDensity μA μT fA fTA p =
      fun ψ χ t a ↦ fA ψ χ a * fTA ψ a t * p t a /
        jointSelectionProb μA μT (fA ψ χ) fTA p ψ := by rfl

@[simp]
lemma nuisanceUncondSelectiveDensity_apply {𝒯 : Type u} {𝒜 : Type v}
    {Θ₁ : Type*} {Θ₂ : Type*} [MeasurableSpace 𝒯] [MeasurableSpace 𝒜]
    (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (ψ : Θ₁) (χ : Θ₂) (t : 𝒯) (a : 𝒜) :
    nuisanceUncondSelectiveDensity μA μT fA fTA p ψ χ t a =
      fA ψ χ a * fTA ψ a t * p t a /
        jointSelectionProb μA μT (fA ψ χ) fTA p ψ := by rfl

/-- Full exponential family density in terms of canonical parameter $\theta = (\psi, \chi)$ and
sufficient statistics $(s_1, s_2)$ (`sn-article.tex:248`):
$f(s_1, s_2; \psi, \chi) = h(s_1, s_2) \exp(\psi s_1 + \chi^T s_2 - K(\psi, \chi))$. -/
noncomputable def expFamilyJointDensity {ι : Type u} [Fintype ι]
    (h : ℝ → (ι → ℝ) → ℝ) (K : ℝ → (ι → ℝ) → ℝ)
    (ψ : ℝ) (χ : ι → ℝ) (s₁ : ℝ) (s₂ : ι → ℝ) : ℝ :=
  h s₁ s₂ * Real.exp (ψ * s₁ + (∑ i : ι, χ i * s₂ i) - K ψ χ)

lemma expFamilyJointDensity_def {ι : Type u} [Fintype ι]
    (h : ℝ → (ι → ℝ) → ℝ) (K : ℝ → (ι → ℝ) → ℝ) :
    expFamilyJointDensity h K =
      fun ψ χ s₁ s₂ ↦ h s₁ s₂ * Real.exp (ψ * s₁ + (∑ i : ι, χ i * s₂ i) - K ψ χ) := by rfl

@[simp]
lemma expFamilyJointDensity_apply {ι : Type u} [Fintype ι]
    (h : ℝ → (ι → ℝ) → ℝ) (K : ℝ → (ι → ℝ) → ℝ)
    (ψ : ℝ) (χ : ι → ℝ) (s₁ : ℝ) (s₂ : ι → ℝ) :
    expFamilyJointDensity h K ψ χ s₁ s₂ =
      h s₁ s₂ * Real.exp (ψ * s₁ + (∑ i : ι, χ i * s₂ i) - K ψ χ) := by rfl

/-- In the full exponential family
$f(y; \theta) = h(y) \exp\{\psi s_1(y) + \chi^T s_2(y) - K(\theta)\}$
(`sn-article.tex:248-250`), the conditional distribution of $s_1(Y)$ given $s_2(Y) = s_2$ is
completely independent of the nuisance parameter $\chi$:
$\frac{f(s_1, s_2; \psi, \chi)}{\int f(\tilde s_1, s_2; \psi, \chi) \, d\mu_1(\tilde s_1)} =
\frac{h(s_1, s_2) \exp(\psi s_1)}
     {\int h(\tilde s_1, s_2) \exp(\psi \tilde s_1) \, d\mu_1(\tilde s_1)}$. -/
theorem expFamilyCondDensity_eq_free_of_nuisance {ι : Type u} [Fintype ι]
    (μ₁ : Measure ℝ) (h : ℝ → (ι → ℝ) → ℝ) (K : ℝ → (ι → ℝ) → ℝ)
    (ψ : ℝ) (χ : ι → ℝ) (s₁ : ℝ) (s₂ : ι → ℝ) :
    expFamilyJointDensity h K ψ χ s₁ s₂ /
      (∫ s₁', expFamilyJointDensity h K ψ χ s₁' s₂ ∂μ₁) =
      (h s₁ s₂ * Real.exp (ψ * s₁)) /
        (∫ s₁', h s₁' s₂ * Real.exp (ψ * s₁') ∂μ₁) := by
  simp only [expFamilyJointDensity_apply]
  have hfact : ∀ t : ℝ,
      h t s₂ * Real.exp (ψ * t + (∑ i : ι, χ i * s₂ i) - K ψ χ) =
        (h t s₂ * Real.exp (ψ * t)) * Real.exp ((∑ i : ι, χ i * s₂ i) - K ψ χ) := by
    intro t
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hfun :
      (fun s₁' : ℝ ↦ h s₁' s₂ * Real.exp (ψ * s₁' + (∑ i : ι, χ i * s₂ i) - K ψ χ)) =
        fun s₁' : ℝ ↦
          (h s₁' s₂ * Real.exp (ψ * s₁')) * Real.exp ((∑ i : ι, χ i * s₂ i) - K ψ χ) := by
    ext s₁'; exact hfact s₁'
  rw [hfact s₁, hfun, integral_mul_const,
    mul_div_mul_right _ _ (Real.exp_ne_zero _)]

/-! ### Example 5: Inference on Winners (`\label{EX: winners}`, `sn-article.tex:254-271`) -/

/-- The selection function $\mathbf{1}(I = 1) = \mathbf{1}(y_1 > y_i \;\forall i > 1)$ for selecting
the first coordinate $T = Y_1$ as the winner over $A = (Y_2, \ldots, Y_m)$ in Example 5
(`\label{EX: winners}`, `sn-article.tex:255-262`). -/
noncomputable def winnerFirstSelection {κ : Type u} (y₁ : ℝ) (a : κ → ℝ) : ℝ :=
  indicatorSelection {t : ℝ | ∀ i : κ, a i < t} y₁

lemma winnerFirstSelection_def {κ : Type u} :
    winnerFirstSelection (κ := κ) =
      fun y₁ a ↦ indicatorSelection {t : ℝ | ∀ i : κ, a i < t} y₁ := by rfl

@[simp]
lemma winnerFirstSelection_apply {κ : Type u} (y₁ : ℝ) (a : κ → ℝ) :
    winnerFirstSelection y₁ a = indicatorSelection {t : ℝ | ∀ i : κ, a i < t} y₁ := by rfl

/-- The first selective density for *Inference on winners* (`\label{EQ: selmean1}`,
`sn-article.tex:257`), where the entire vector $(Y_1, \ldots, Y_m)^T$ is sampled jointly until
$Y_1$ is observed to be the maximum. -/
noncomputable def winnerJointSelectiveDensity {κ : Type u} [MeasurableSpace (κ → ℝ)]
    (μ₁ : Measure ℝ) (μA : Measure (κ → ℝ))
    (f₁ : ℝ → ℝ → ℝ) (fRest : (κ → ℝ) → (κ → ℝ) → ℝ)
    (θ₁ : ℝ) (θRest : κ → ℝ) (y₁ : ℝ) (a : κ → ℝ) : ℝ :=
  uncondSelectiveDensity μA μ₁ (fRest θRest) (fun ψ _ t ↦ f₁ ψ t)
    winnerFirstSelection θ₁ y₁ a

lemma winnerJointSelectiveDensity_def {κ : Type u} [MeasurableSpace (κ → ℝ)]
    (μ₁ : Measure ℝ) (μA : Measure (κ → ℝ))
    (f₁ : ℝ → ℝ → ℝ) (fRest : (κ → ℝ) → (κ → ℝ) → ℝ) :
    winnerJointSelectiveDensity μ₁ μA f₁ fRest =
      fun θ₁ θRest y₁ a ↦
        uncondSelectiveDensity μA μ₁ (fRest θRest) (fun ψ _ t ↦ f₁ ψ t)
          winnerFirstSelection θ₁ y₁ a := by rfl

@[simp]
lemma winnerJointSelectiveDensity_apply {κ : Type u} [MeasurableSpace (κ → ℝ)]
    (μ₁ : Measure ℝ) (μA : Measure (κ → ℝ))
    (f₁ : ℝ → ℝ → ℝ) (fRest : (κ → ℝ) → (κ → ℝ) → ℝ)
    (θ₁ : ℝ) (θRest : κ → ℝ) (y₁ : ℝ) (a : κ → ℝ) :
    winnerJointSelectiveDensity μ₁ μA f₁ fRest θ₁ θRest y₁ a =
      uncondSelectiveDensity μA μ₁ (fRest θRest) (fun ψ _ t ↦ f₁ ψ t)
        winnerFirstSelection θ₁ y₁ a := by rfl

/-- The second selective density for *Inference on winners* (`\label{EQ: selmean2}`,
`sn-article.tex:261`), where $A = (Y_2, \ldots, Y_m)^T$ is sampled from its unconditional
distribution and, conditionally on $A = a$, $Y_1$ is sampled until $Y_1 > \max_{i > 1} y_i$. -/
noncomputable def winnerCondSelectiveDensity {κ : Type u}
    (μ₁ : Measure ℝ) (f₁ : ℝ → ℝ → ℝ) (fRest : (κ → ℝ) → (κ → ℝ) → ℝ)
    (θ₁ : ℝ) (θRest : κ → ℝ) (y₁ : ℝ) (a : κ → ℝ) : ℝ :=
  condSelectiveDensity μ₁ (fRest θRest) (fun ψ _ t ↦ f₁ ψ t)
    winnerFirstSelection θ₁ y₁ a

lemma winnerCondSelectiveDensity_def {κ : Type u}
    (μ₁ : Measure ℝ) (f₁ : ℝ → ℝ → ℝ) (fRest : (κ → ℝ) → (κ → ℝ) → ℝ) :
    winnerCondSelectiveDensity μ₁ f₁ fRest =
      fun θ₁ θRest y₁ a ↦
        condSelectiveDensity μ₁ (fRest θRest) (fun ψ _ t ↦ f₁ ψ t)
          winnerFirstSelection θ₁ y₁ a := by rfl

@[simp]
lemma winnerCondSelectiveDensity_apply {κ : Type u}
    (μ₁ : Measure ℝ) (f₁ : ℝ → ℝ → ℝ) (fRest : (κ → ℝ) → (κ → ℝ) → ℝ)
    (θ₁ : ℝ) (θRest : κ → ℝ) (y₁ : ℝ) (a : κ → ℝ) :
    winnerCondSelectiveDensity μ₁ f₁ fRest θ₁ θRest y₁ a =
      condSelectiveDensity μ₁ (fRest θRest) (fun ψ _ t ↦ f₁ ψ t)
        winnerFirstSelection θ₁ y₁ a := by rfl

/-- In the first winner model (`\label{EQ: selmean1}`, `sn-article.tex:257`), the marginal density
of the non-selected observations $A = (Y_2, \ldots, Y_m)^T$ depends on $\theta_1$ via the ratio
$\frac{\mathbb{P}_{\theta_1}(Y_1 > a_i \;\forall i > 1 \mid a)}
{\mathbb{P}_\theta(Y_1 > Y_i \;\forall i > 1)}$
(`sn-article.tex:265`), whereas in the second winner model (`\label{EQ: selmean2}`,
`sn-article.tex:261`) the marginal density of $A$ is
$f_{\mathrm{rest}}(a; \theta_2, \ldots, \theta_m)$
and both models agree on the conditional density of $Y_1$ given $A = a$. -/
theorem winnerJointSelectiveDensity_cond_eq {κ : Type u} [MeasurableSpace (κ → ℝ)]
    (μ₁ : Measure ℝ) (μA : Measure (κ → ℝ))
    (f₁ : ℝ → ℝ → ℝ) (fRest : (κ → ℝ) → (κ → ℝ) → ℝ)
    (θ₁ : ℝ) (θRest : κ → ℝ) (y₁ : ℝ) (a : κ → ℝ)
    (hfA : fRest θRest a ≠ 0)
    (hφ : jointSelectionProb μA μ₁ (fRest θRest) (fun ψ _ t ↦ f₁ ψ t)
      winnerFirstSelection θ₁ ≠ 0)
    (hφa : condSelectionProb μ₁ (fun ψ _ t ↦ f₁ ψ t) winnerFirstSelection θ₁ a ≠ 0) :
    winnerJointSelectiveDensity μ₁ μA f₁ fRest θ₁ θRest y₁ a /
      (∫ y₁', winnerJointSelectiveDensity μ₁ μA f₁ fRest θ₁ θRest y₁' a ∂μ₁) =
    winnerCondSelectiveDensity μ₁ f₁ fRest θ₁ θRest y₁ a /
      (∫ y₁', winnerCondSelectiveDensity μ₁ f₁ fRest θ₁ θRest y₁' a ∂μ₁) := by
  simp only [winnerJointSelectiveDensity_apply, winnerCondSelectiveDensity_apply]
  rw [uncondSelectiveDensity_div_marginal_eq μA μ₁ (fRest θRest)
      (fun ψ _ t ↦ f₁ ψ t) winnerFirstSelection θ₁ y₁ a hfA hφ,
    integral_condSelectiveDensity_marginal_A μ₁ (fRest θRest)
      (fun ψ _ t ↦ f₁ ψ t) winnerFirstSelection θ₁ a hφa,
    condSelectiveDensity_apply, div_right_comm, mul_assoc,
    mul_div_cancel_left₀ _ hfA]

end Papers.arxiv_2502_02213
