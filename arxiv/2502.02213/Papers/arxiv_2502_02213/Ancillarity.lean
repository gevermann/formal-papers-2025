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

public import Papers.arxiv_2502_02213.SamplingModels
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4 (Part 1): Minimal Sufficiency, $G$-Ancillarity, and Perfect Fit

This module formalizes the first half of Section 4 (*Ancillarity in selection models with nuisance
parameters*, `sn-article.tex:281-319`) of Daniel García Rasines and G. Alastair Young,
*Sampling models for selective inference* (`arXiv:2502.02213`).

## Main declarations

- `Papers.arxiv_2502_02213.IsMinimalSufficientStat`,
  `Papers.arxiv_2502_02213.selectiveDensity_ratio`,
  `Papers.arxiv_2502_02213.isMinimalSufficientStat_selective_iff`:
  minimal sufficiency preservation under selection (`sn-article.tex:294-298`).
- `Papers.arxiv_2502_02213.selectiveMarginalA`,
  `Papers.arxiv_2502_02213.integral_nuisanceUncondSelectiveDensity_marginal_A`,
  `Papers.arxiv_2502_02213.selectiveCondDensity_eq_free_of_nuisance`:
  selective marginal density of $A$ and nuisance-freeness of $T \mid A$
  (`\label{EQ: reducedconditionalmodel2}`, `sn-article.tex:298-301`).
- `Papers.arxiv_2502_02213.IsCompleteForNuisance`, `Papers.arxiv_2502_02213.IsGAncillary`,
  `Papers.arxiv_2502_02213.selectiveMarginalExpectation_eq`,
  `Papers.arxiv_2502_02213.isGAncillary_selective_iff`:
  Godambe's $G$-ancillarity and Proposition 1 (`\label{PROP: godambe}`, `sn-article.tex:289-307`).
- `Papers.arxiv_2502_02213.HasPerfectFit`, `Papers.arxiv_2502_02213.HasExactMode`,
  `Papers.arxiv_2502_02213.exponential_not_hasExactMode`,
  `Papers.arxiv_2502_02213.exponential_hasPerfectFit_unrestricted`,
  `Papers.arxiv_2502_02213.exponential_not_hasPerfectFit_boundedBelow`,
  `Papers.arxiv_2502_02213.logExponentialDensity`,
  `Papers.arxiv_2502_02213.logExponential_hasExactMode`:
  Barndorff-Nielsen's perfect fit (`\label{EQ: M_noninformation}`, `sn-article.tex:313-318`) and
  the exponential vs. log-exponential analysis (`sn-article.tex:318`).
-/

public section

namespace Papers.arxiv_2502_02213

open MeasureTheory ProbabilityTheory
open scoped BigOperators

universe u v w

/-! ### Minimal Sufficiency Preservation under Selection (`sn-article.tex:294-298`) -/

/-- Minimal sufficiency of a statistic $S : \mathcal{Y} \to \mathcal{S}$ on a common support
$E \subseteq \mathcal{Y}$ via the Lehmann–Scheffé likelihood-ratio criterion used in the proof of
Proposition 1 (`sn-article.tex:294-298`): for all $y_1, y_2 \in E$, the density ratio
$f(y_1; \theta) / f(y_2; \theta)$ is free of $\theta$ if and only if $S(y_1) = S(y_2)$. -/
def IsMinimalSufficientStat {𝒴 : Type u} {Θ : Type v} {𝒮 : Type w}
    (E : Set 𝒴) (f : Θ → 𝒴 → ℝ) (S : 𝒴 → 𝒮) : Prop :=
  ∀ y₁ ∈ E, ∀ y₂ ∈ E, (∃ c : ℝ, ∀ θ : Θ, f θ y₁ / f θ y₂ = c) ↔ S y₁ = S y₂

lemma isMinimalSufficientStat_def {𝒴 : Type u} {Θ : Type v} {𝒮 : Type w}
    (E : Set 𝒴) (f : Θ → 𝒴 → ℝ) (S : 𝒴 → 𝒮) :
    IsMinimalSufficientStat E f S =
      (∀ y₁ ∈ E, ∀ y₂ ∈ E, (∃ c : ℝ, ∀ θ : Θ, f θ y₁ / f θ y₂ = c) ↔ S y₁ = S y₂) := by rfl

@[simp]
lemma isMinimalSufficientStat_iff {𝒴 : Type u} {Θ : Type v} {𝒮 : Type w}
    (E : Set 𝒴) (f : Θ → 𝒴 → ℝ) (S : 𝒴 → 𝒮) :
    IsMinimalSufficientStat E f S ↔
      ∀ y₁ ∈ E, ∀ y₂ ∈ E, (∃ c : ℝ, ∀ θ : Θ, f θ y₁ / f θ y₂ = c) ↔ S y₁ = S y₂ := by rfl

/-- Selective likelihood ratio identity (`sn-article.tex:296`):
$\frac{f_S(y_1; \theta)}{f_S(y_2; \theta)} = \frac{f(y_1; \theta)}{f(y_2; \theta)}
\frac{p(y_1)}{p(y_2)}$ whenever $\varphi(\theta) \neq 0$. -/
theorem selectiveDensity_ratio {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) (θ : Θ) (y₁ y₂ : 𝒴)
    (hφ : selectionProb μ f p θ ≠ 0) :
    selectiveDensity μ f p θ y₁ / selectiveDensity μ f p θ y₂ =
      (f θ y₁ / f θ y₂) * (p y₁ / p y₂) := by
  simp only [selectiveDensity_apply]
  rw [div_div_div_cancel_right₀ hφ, mul_div_mul_comm]

/-- Preservation of minimal sufficiency under selection (`sn-article.tex:294-298`): on any
selective support $E \subseteq \mathcal{Y}$ where $p(y) \neq 0$ for all $y \in E$, a statistic $S$
is minimal sufficient in the selective model if and only if it is minimal sufficient in the
non-selective model restricted to $E$. -/
theorem isMinimalSufficientStat_selective_iff {𝒴 : Type u} {Θ : Type v} {𝒮 : Type w}
    [MeasurableSpace 𝒴] (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ)
    (E : Set 𝒴) (S : 𝒴 → 𝒮)
    (hp : ∀ y ∈ E, p y ≠ 0) (hφ : ∀ θ : Θ, selectionProb μ f p θ ≠ 0) :
    IsMinimalSufficientStat E (selectiveDensity μ f p) S ↔ IsMinimalSufficientStat E f S := by
  simp only [isMinimalSufficientStat_iff]
  refine forall₄_congr fun y₁ hy₁ y₂ hy₂ ↦ ?_
  have hr : p y₁ / p y₂ ≠ 0 := div_ne_zero (hp y₁ hy₁) (hp y₂ hy₂)
  constructor
  · intro h
    rw [← h]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c * (p y₁ / p y₂), fun θ ↦ ?_⟩
      rw [selectiveDensity_ratio μ f p θ y₁ y₂ (hφ θ), hc θ]
    · rintro ⟨c, hc⟩
      refine ⟨c / (p y₁ / p y₂), fun θ ↦ ?_⟩
      have hθ := hc θ
      rw [selectiveDensity_ratio μ f p θ y₁ y₂ (hφ θ)] at hθ
      exact eq_div_of_mul_eq hr hθ
  · intro h
    rw [← h]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c / (p y₁ / p y₂), fun θ ↦ ?_⟩
      have hθ := hc θ
      rw [selectiveDensity_ratio μ f p θ y₁ y₂ (hφ θ)] at hθ
      exact eq_div_of_mul_eq hr hθ
    · rintro ⟨c, hc⟩
      refine ⟨c * (p y₁ / p y₂), fun θ ↦ ?_⟩
      rw [selectiveDensity_ratio μ f p θ y₁ y₂ (hφ θ), hc θ]

/-! ### Selective Marginal of $A$ and Nuisance-Free Conditional of $T \mid A$ -/

/-- The marginal density of the ancillary statistic $A$ under the unconditional selective model
(`sn-article.tex:304`, `332`):
$f_S(a; \psi, \chi) = \frac{\varphi(\psi; a)}{\varphi(\psi, \chi)} f_A(a; \psi, \chi)$. -/
noncomputable def selectiveMarginalA {𝒯 : Type u} {𝒜 : Type v} {Θ₁ Θ₂ : Type*}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (ψ : Θ₁) (χ : Θ₂) (a : 𝒜) : ℝ :=
  fA ψ χ a * condSelectionProb μT fTA p ψ a /
    jointSelectionProb μA μT (fA ψ χ) fTA p ψ

lemma selectiveMarginalA_def {𝒯 : Type u} {𝒜 : Type v} {Θ₁ Θ₂ : Type*}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ) :
    selectiveMarginalA μA μT fA fTA p =
      fun ψ χ a ↦ fA ψ χ a * condSelectionProb μT fTA p ψ a /
        jointSelectionProb μA μT (fA ψ χ) fTA p ψ := by rfl

@[simp]
lemma selectiveMarginalA_apply {𝒯 : Type u} {𝒜 : Type v} {Θ₁ Θ₂ : Type*}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (ψ : Θ₁) (χ : Θ₂) (a : 𝒜) :
    selectiveMarginalA μA μT fA fTA p ψ χ a =
      fA ψ χ a * condSelectionProb μT fTA p ψ a /
        jointSelectionProb μA μT (fA ψ χ) fTA p ψ := by rfl

/-- Integrating `nuisanceUncondSelectiveDensity` over $t$ yields `selectiveMarginalA`
(`sn-article.tex:332`). -/
theorem integral_nuisanceUncondSelectiveDensity_marginal_A {𝒯 : Type u} {𝒜 : Type v}
    {Θ₁ Θ₂ : Type*} [MeasurableSpace 𝒯] [MeasurableSpace 𝒜]
    (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (ψ : Θ₁) (χ : Θ₂) (a : 𝒜) :
    ∫ t, nuisanceUncondSelectiveDensity μA μT fA fTA p ψ χ t a ∂μT =
      selectiveMarginalA μA μT fA fTA p ψ χ a := by
  simp only [nuisanceUncondSelectiveDensity_apply, selectiveMarginalA_apply]
  have hrew :
      (fun t : 𝒯 ↦
        fA ψ χ a * fTA ψ a t * p t a / jointSelectionProb μA μT (fA ψ χ) fTA p ψ) =
      fun t : 𝒯 ↦
        fA ψ χ a * (fTA ψ a t * p t a) / jointSelectionProb μA μT (fA ψ χ) fTA p ψ := by
    ext t; ring
  rw [hrew, integral_div, integral_const_mul, ← condSelectionProb_apply]

/-- Nuisance-freeness of the selective conditional distribution of $T \mid A$
(`\label{EQ: reducedconditionalmodel2}`, `sn-article.tex:298-301`):
$f_S(t \mid a; \psi, \chi) = \frac{p(t, a)}{\varphi(\psi; a)} f_{T \mid A}(t \mid a; \psi)$,
which does not depend on the nuisance parameter $\chi$. -/
theorem selectiveCondDensity_eq_free_of_nuisance {𝒯 : Type u} {𝒜 : Type v} {Θ₁ Θ₂ : Type*}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (ψ : Θ₁) (χ : Θ₂) (t : 𝒯) (a : 𝒜)
    (hfA : fA ψ χ a ≠ 0)
    (hφ : jointSelectionProb μA μT (fA ψ χ) fTA p ψ ≠ 0) :
    nuisanceUncondSelectiveDensity μA μT fA fTA p ψ χ t a /
      selectiveMarginalA μA μT fA fTA p ψ χ a =
      (p t a / condSelectionProb μT fTA p ψ a) * fTA ψ a t := by
  simp only [nuisanceUncondSelectiveDensity_apply, selectiveMarginalA_apply]
  rw [div_div_div_cancel_right₀ hφ, mul_assoc, mul_div_mul_left _ _ hfA]
  ring

/-! ### Godambe's $G$-Ancillarity and Proposition 1 (`\label{PROP: godambe}`, L289–307) -/

/-- Completeness of a family of densities $\{f_A(\cdot; \chi) : \chi \in \Theta_2\}$ with respect
to $\mu_A$ (`sn-article.tex:289`): every measurable $g : \mathcal{A} \to \mathbb{R}$ that is
integrable against $f_A(\cdot; \chi)$ with zero expectation for all $\chi \in \Theta_2$ vanishes
$f_A(\cdot; \chi) \, d\mu_A$-almost everywhere for every $\chi \in \Theta_2$. -/
def IsCompleteForNuisance {𝒜 : Type u} {Θ₂ : Type v} [MeasurableSpace 𝒜]
    (μA : Measure 𝒜) (fA : Θ₂ → 𝒜 → ℝ) : Prop :=
  ∀ g : 𝒜 → ℝ, Measurable g →
    (∀ χ : Θ₂, Integrable (fun a ↦ g a * fA χ a) μA) →
    (∀ χ : Θ₂, ∫ a, g a * fA χ a ∂μA = 0) →
    ∀ χ : Θ₂, ∀ᵐ a ∂μA, fA χ a ≠ 0 → g a = 0

lemma isCompleteForNuisance_def {𝒜 : Type u} {Θ₂ : Type v} [MeasurableSpace 𝒜]
    (μA : Measure 𝒜) (fA : Θ₂ → 𝒜 → ℝ) :
    IsCompleteForNuisance μA fA =
      (∀ g : 𝒜 → ℝ, Measurable g →
        (∀ χ : Θ₂, Integrable (fun a ↦ g a * fA χ a) μA) →
        (∀ χ : Θ₂, ∫ a, g a * fA χ a ∂μA = 0) →
        ∀ χ : Θ₂, ∀ᵐ a ∂μA, fA χ a ≠ 0 → g a = 0) := by rfl

@[simp]
lemma isCompleteForNuisance_iff {𝒜 : Type u} {Θ₂ : Type v} [MeasurableSpace 𝒜]
    (μA : Measure 𝒜) (fA : Θ₂ → 𝒜 → ℝ) :
    IsCompleteForNuisance μA fA ↔
      ∀ g : 𝒜 → ℝ, Measurable g →
        (∀ χ : Θ₂, Integrable (fun a ↦ g a * fA χ a) μA) →
        (∀ χ : Θ₂, ∫ a, g a * fA χ a ∂μA = 0) →
        ∀ χ : Θ₂, ∀ᵐ a ∂μA, fA χ a ≠ 0 → g a = 0 := by rfl

/-- Godambe's $G$-ancillarity (`sn-article.tex:289`): $A$ is $G$-ancillary for $\psi$ if, for
every fixed $\psi \in \Theta_1$, the marginal family
$\{f_A(\cdot; \psi, \chi) : \chi \in \Theta_2\}$ is complete for the nuisance parameter $\chi$. -/
def IsGAncillary {𝒜 : Type u} {Θ₁ Θ₂ : Type*} [MeasurableSpace 𝒜]
    (μA : Measure 𝒜) (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) : Prop :=
  ∀ ψ : Θ₁, IsCompleteForNuisance μA (fA ψ)

lemma isGAncillary_def {𝒜 : Type u} {Θ₁ Θ₂ : Type*} [MeasurableSpace 𝒜]
    (μA : Measure 𝒜) (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) :
    IsGAncillary μA fA = ∀ ψ : Θ₁, IsCompleteForNuisance μA (fA ψ) := by rfl

@[simp]
lemma isGAncillary_iff {𝒜 : Type u} {Θ₁ Θ₂ : Type*} [MeasurableSpace 𝒜]
    (μA : Measure 𝒜) (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) :
    IsGAncillary μA fA ↔ ∀ ψ : Θ₁, IsCompleteForNuisance μA (fA ψ) := by rfl

/-- Selective marginal expectation identity (`sn-article.tex:304`):
$\mathbb{E}_{\psi, \chi}[g(A) \mid S] =
\frac{\mathbb{E}_{\psi, \chi}[g(A) \varphi(\psi; A)]}{\varphi(\psi, \chi)}$. -/
theorem selectiveMarginalExpectation_eq {𝒯 : Type u} {𝒜 : Type v} {Θ₁ Θ₂ : Type*}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (ψ : Θ₁) (χ : Θ₂) (g : 𝒜 → ℝ) :
    ∫ a, g a * selectiveMarginalA μA μT fA fTA p ψ χ a ∂μA =
      (∫ a, (g a * condSelectionProb μT fTA p ψ a) * fA ψ χ a ∂μA) /
        jointSelectionProb μA μT (fA ψ χ) fTA p ψ := by
  simp only [selectiveMarginalA_apply]
  have hrew :
      (fun a : 𝒜 ↦
        g a * (fA ψ χ a * condSelectionProb μT fTA p ψ a /
          jointSelectionProb μA μT (fA ψ χ) fTA p ψ)) =
      fun a : 𝒜 ↦
        (g a * condSelectionProb μT fTA p ψ a) * fA ψ χ a /
          jointSelectionProb μA μT (fA ψ χ) fTA p ψ := by
    ext a; ring
  rw [hrew, integral_div]

/-- **Proposition 1** (`\label{PROP: godambe}`, `sn-article.tex:290-307`):
if the selection mechanism satisfies $\varphi(\psi; a) > 0$ for all $(\psi, a)$ (and
$\varphi(\psi, \chi) > 0$ with measurable $a \mapsto \varphi(\psi; a)$), then $A$ is
$G$-ancillary in the non-selective model if and only if $A$ is $G$-ancillary in the selective
model. -/
theorem isGAncillary_selective_iff {𝒯 : Type u} {𝒜 : Type v} {Θ₁ Θ₂ : Type*}
    [MeasurableSpace 𝒯] [MeasurableSpace 𝒜] (μA : Measure 𝒜) (μT : Measure 𝒯)
    (fA : Θ₁ → Θ₂ → 𝒜 → ℝ) (fTA : Θ₁ → 𝒜 → 𝒯 → ℝ) (p : 𝒯 → 𝒜 → ℝ)
    (hφa : ∀ ψ a, 0 < condSelectionProb μT fTA p ψ a)
    (hφ : ∀ ψ χ, 0 < jointSelectionProb μA μT (fA ψ χ) fTA p ψ)
    (hmeas : ∀ ψ, Measurable (condSelectionProb μT fTA p ψ)) :
    IsGAncillary μA fA ↔ IsGAncillary μA (selectiveMarginalA μA μT fA fTA p) := by
  simp only [isGAncillary_iff, isCompleteForNuisance_iff]
  constructor
  · intro hG ψ g hg hint hzero χ
    have hgφ : Measurable (fun a ↦ g a * condSelectionProb μT fTA p ψ a) :=
      hg.mul (hmeas ψ)
    have hint' : ∀ χ' : Θ₂,
        Integrable (fun a ↦ (g a * condSelectionProb μT fTA p ψ a) * fA ψ χ' a) μA := by
      intro χ'
      have heq :
          (fun a ↦ (g a * condSelectionProb μT fTA p ψ a) * fA ψ χ' a) =
          fun a ↦ jointSelectionProb μA μT (fA ψ χ') fTA p ψ *
            (g a * selectiveMarginalA μA μT fA fTA p ψ χ' a) := by
        ext a
        simp only [selectiveMarginalA_apply]
        have hne : jointSelectionProb μA μT (fA ψ χ') fTA p ψ ≠ 0 := (hφ ψ χ').ne'
        field_simp [hne]
      rw [heq]
      exact (hint χ').const_mul _
    have hzero' : ∀ χ' : Θ₂,
        ∫ a, (g a * condSelectionProb μT fTA p ψ a) * fA ψ χ' a ∂μA = 0 := by
      intro χ'
      have h0 := hzero χ'
      rw [selectiveMarginalExpectation_eq] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right (hφ ψ χ').ne'
    filter_upwards [hG ψ (fun a ↦ g a * condSelectionProb μT fTA p ψ a) hgφ hint' hzero' χ]
      with a ha hfS
    have hfA : fA ψ χ a ≠ 0 := by
      intro h0
      apply hfS
      simp [selectiveMarginalA_apply, h0]
    exact (mul_eq_zero.mp (ha hfA)).resolve_right (hφa ψ a).ne'
  · intro hGS ψ g hg hint hzero χ
    have hgφ : Measurable (fun a ↦ g a / condSelectionProb μT fTA p ψ a) :=
      hg.div (hmeas ψ)
    have hint' : ∀ χ' : Θ₂,
        Integrable (fun a ↦ (g a / condSelectionProb μT fTA p ψ a) *
          selectiveMarginalA μA μT fA fTA p ψ χ' a) μA := by
      intro χ'
      have heq :
          (fun a ↦ (g a / condSelectionProb μT fTA p ψ a) *
            selectiveMarginalA μA μT fA fTA p ψ χ' a) =
          fun a ↦ (jointSelectionProb μA μT (fA ψ χ') fTA p ψ)⁻¹ *
            (g a * fA ψ χ' a) := by
        ext a
        simp only [selectiveMarginalA_apply]
        have hne1 : condSelectionProb μT fTA p ψ a ≠ 0 := (hφa ψ a).ne'
        have hne2 : jointSelectionProb μA μT (fA ψ χ') fTA p ψ ≠ 0 := (hφ ψ χ').ne'
        field_simp [hne1, hne2]
      rw [heq]
      exact (hint χ').const_mul _
    have hzero' : ∀ χ' : Θ₂,
        ∫ a, (g a / condSelectionProb μT fTA p ψ a) *
          selectiveMarginalA μA μT fA fTA p ψ χ' a ∂μA = 0 := by
      intro χ'
      rw [selectiveMarginalExpectation_eq]
      have heq :
          (fun a ↦ (g a / condSelectionProb μT fTA p ψ a *
            condSelectionProb μT fTA p ψ a) * fA ψ χ' a) =
          fun a ↦ g a * fA ψ χ' a := by
        ext a
        rw [div_mul_cancel₀ _ (hφa ψ a).ne']
      rw [heq, hzero χ', zero_div]
    filter_upwards [hGS ψ (fun a ↦ g a / condSelectionProb μT fTA p ψ a) hgφ hint' hzero' χ]
      with a ha hfA
    have hfS : selectiveMarginalA μA μT fA fTA p ψ χ a ≠ 0 := by
      simp only [selectiveMarginalA_apply]
      exact div_ne_zero (mul_ne_zero hfA (hφa ψ a).ne') (hφ ψ χ).ne'
    exact (div_eq_zero_iff.mp (ha hfS)).resolve_right (hφa ψ a).ne'

/-! ### Perfect Fit (`\label{EQ: M_noninformation}`, L313–318) and Exponential Family -/

/-- Barndorff-Nielsen's approximate-mode perfect-fit condition (`\label{EQ: M_noninformation}`,
`sn-article.tex:314-316`): a family $\{g(\cdot; \lambda) : \lambda \in \Lambda\}$ on domain
$S \subseteq \mathcal{X}$ provides a perfect fit for $x \in \mathcal{X}$ if for every
$\varepsilon > 0$ there exists $\lambda \in \Lambda$ such that $g(\cdot; \lambda)$ is bounded above
on $S$ and $g(x; \lambda) > (1 - \varepsilon) \sup_{\tilde x \in S} g(\tilde x; \lambda)$. -/
def HasPerfectFit {𝒳 : Type u} {Λ : Type v} (S : Set 𝒳) (g : Λ → 𝒳 → ℝ) (x : 𝒳) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ lam : Λ,
    BddAbove ((g lam) '' S) ∧ (1 - ε) * sSup ((g lam) '' S) < g lam x

lemma hasPerfectFit_def {𝒳 : Type u} {Λ : Type v} (S : Set 𝒳) (g : Λ → 𝒳 → ℝ) (x : 𝒳) :
    HasPerfectFit S g x =
      (∀ ε : ℝ, 0 < ε → ∃ lam : Λ,
        BddAbove ((g lam) '' S) ∧ (1 - ε) * sSup ((g lam) '' S) < g lam x) := by rfl

@[simp]
lemma hasPerfectFit_iff {𝒳 : Type u} {Λ : Type v} (S : Set 𝒳) (g : Λ → 𝒳 → ℝ) (x : 𝒳) :
    HasPerfectFit S g x ↔
      ∀ ε : ℝ, 0 < ε → ∃ lam : Λ,
        BddAbove ((g lam) '' S) ∧ (1 - ε) * sSup ((g lam) '' S) < g lam x := by rfl

/-- Exact-mode perfect fit (`sn-article.tex:318`, `334`): there exists $\lambda \in \Lambda$ with
$g(x; \lambda) > 0$ such that $x$ is a global maximizer of $g(\cdot; \lambda)$ over $S$. -/
def HasExactMode {𝒳 : Type u} {Λ : Type v} (S : Set 𝒳) (g : Λ → 𝒳 → ℝ) (x : 𝒳) : Prop :=
  ∃ lam : Λ, 0 < g lam x ∧ ∀ x' ∈ S, g lam x' ≤ g lam x

lemma hasExactMode_def {𝒳 : Type u} {Λ : Type v} (S : Set 𝒳) (g : Λ → 𝒳 → ℝ) (x : 𝒳) :
    HasExactMode S g x =
      (∃ lam : Λ, 0 < g lam x ∧ ∀ x' ∈ S, g lam x' ≤ g lam x) := by rfl

@[simp]
lemma hasExactMode_iff {𝒳 : Type u} {Λ : Type v} (S : Set 𝒳) (g : Λ → 𝒳 → ℝ) (x : 𝒳) :
    HasExactMode S g x ↔
      ∃ lam : Λ, 0 < g lam x ∧ ∀ x' ∈ S, g lam x' ≤ g lam x := by rfl

/-- An exact positive mode $x \in S$ implies approximate-mode perfect fit
(`\label{EQ: M_noninformation}`, `sn-article.tex:315`). -/
theorem HasExactMode.hasPerfectFit {𝒳 : Type u} {Λ : Type v} {S : Set 𝒳} {g : Λ → 𝒳 → ℝ}
    {x : 𝒳} (hx : x ∈ S) (h : HasExactMode S g x) : HasPerfectFit S g x := by
  rw [hasExactMode_iff] at h
  rw [hasPerfectFit_iff]
  rcases h with ⟨lam, hpos, hmax⟩
  intro ε hε
  have hbdd : BddAbove ((g lam) '' S) := ⟨g lam x, by rintro _ ⟨x', hx', rfl⟩; exact hmax x' hx'⟩
  have hne : ((g lam) '' S).Nonempty := ⟨g lam x, x, hx, rfl⟩
  have hsup : sSup ((g lam) '' S) = g lam x :=
    le_antisymm (csSup_le hne (by rintro _ ⟨x', hx', rfl⟩; exact hmax x' hx'))
      (le_csSup hbdd ⟨x, hx, rfl⟩)
  refine ⟨lam, hbdd, ?_⟩
  rw [hsup]
  nlinarith

private lemma expPDF_of_pos {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  have h1 := exponentialPDF_of_nonneg (r := r) hx.le
  have h2 : exponentialPDF r x = ENNReal.ofReal (exponentialPDFReal r x) := rfl
  rw [h2] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (exponentialPDFReal_nonneg hr x) (by positivity)).mp h1

/-- No positive observation $x > 0$ is an exact mode of any exponential density
$g(x; \lambda) = \lambda e^{-\lambda x}$ ($\lambda > 0$) on $(0, \infty)$ (`sn-article.tex:318`),
since $g(x/2; \lambda) > g(x; \lambda)$. -/
theorem exponential_not_hasExactMode {x : ℝ} (hx : 0 < x) :
    ¬ HasExactMode (Set.Ioi (0 : ℝ))
      (fun lam : {r : ℝ // 0 < r} ↦ exponentialPDFReal lam.1) x := by
  rw [hasExactMode_iff]
  rintro ⟨⟨lam, hlam⟩, -, hmax⟩
  have hhalf_pos : 0 < x / 2 := half_pos hx
  have hle := hmax (x / 2) hhalf_pos
  dsimp only at hle
  rw [expPDF_of_pos hlam hhalf_pos, expPDF_of_pos hlam hx] at hle
  have hlt : Real.exp (-(lam * x)) < Real.exp (-(lam * (x / 2))) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hlt' : lam * Real.exp (-(lam * x)) < lam * Real.exp (-(lam * (x / 2))) :=
    mul_lt_mul_of_pos_left hlt hlam
  linarith

/-- Counterexample to the literal remark on `sn-article.tex:318` under the approximate-mode
definition (`\label{EQ: M_noninformation}`, `sn-article.tex:315`): with unrestricted rate space
$\Lambda = (0, \infty)$, the exponential family $\{\lambda e^{-\lambda x} : \lambda > 0\}$ *does*
satisfy `HasPerfectFit` at every $x > 0$, because $\sup_{\tilde x > 0} \lambda e^{-\lambda \tilde x}
= \lambda$ and $\lim_{\lambda \to 0^+} e^{-\lambda x} = 1$. -/
theorem exponential_hasPerfectFit_unrestricted {x : ℝ} (hx : 0 < x) :
    HasPerfectFit (Set.Ioi (0 : ℝ))
      (fun lam : {r : ℝ // 0 < r} ↦ exponentialPDFReal lam.1) x := by
  rw [hasPerfectFit_iff]
  intro ε hε
  set δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_le_ε : δ ≤ ε := min_le_left ε 1
  set lam : ℝ := δ / (2 * x)
  have hlam : 0 < lam := div_pos hδ_pos (by linarith)
  have hbdd : BddAbove ((exponentialPDFReal lam) '' Set.Ioi (0 : ℝ)) := by
    refine ⟨lam, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy' : 0 < y := Set.mem_Ioi.mp hy
    rw [expPDF_of_pos hlam hy']
    have hexp : Real.exp (-(lam * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have hne : ((exponentialPDFReal lam) '' Set.Ioi (0 : ℝ)).Nonempty :=
    ⟨exponentialPDFReal lam x, x, hx, rfl⟩
  have hsup_le : sSup ((exponentialPDFReal lam) '' Set.Ioi (0 : ℝ)) ≤ lam := by
    refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy' : 0 < y := Set.mem_Ioi.mp hy
    rw [expPDF_of_pos hlam hy']
    have hexp : Real.exp (-(lam * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have hsup_nonneg : 0 ≤ sSup ((exponentialPDFReal lam) '' Set.Ioi (0 : ℝ)) := by
    have hx_mem : exponentialPDFReal lam x ∈ (exponentialPDFReal lam) '' Set.Ioi (0 : ℝ) :=
      ⟨x, hx, rfl⟩
    exact (exponentialPDFReal_nonneg hlam x).trans (le_csSup hbdd hx_mem)
  refine ⟨⟨lam, hlam⟩, hbdd, ?_⟩
  dsimp only
  rw [expPDF_of_pos hlam hx]
  have hlamx : lam * x = δ / 2 := by
    dsimp [lam]
    field_simp [hx.ne']
  have hexp_ge : 1 - δ / 2 ≤ Real.exp (-(lam * x)) := by
    have h1 := Real.add_one_le_exp (-(lam * x))
    linarith
  have hgt : (1 - ε) * lam < lam * Real.exp (-(lam * x)) := by nlinarith
  by_cases h1ε : 0 ≤ 1 - ε
  · exact (mul_le_mul_of_nonneg_left hsup_le h1ε).trans_lt hgt
  · have hneg : (1 - ε) * sSup ((exponentialPDFReal lam) '' Set.Ioi (0 : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h1ε) hsup_nonneg
    have hpos : 0 < lam * Real.exp (-(lam * x)) := mul_pos hlam (Real.exp_pos _)
    linarith

/-- When the exponential rate parameter is bounded below ($\lambda \ge \lambda_0 > 0$), the family
also fails the approximate-mode condition (`\label{EQ: M_noninformation}`, `sn-article.tex:315`)
at every $x > 0$. -/
theorem exponential_not_hasPerfectFit_boundedBelow {lam₀ x : ℝ} (hlam₀ : 0 < lam₀) (hx : 0 < x) :
    ¬ HasPerfectFit (Set.Ioi (0 : ℝ))
      (fun lam : {r : ℝ // lam₀ ≤ r} ↦ exponentialPDFReal lam.1) x := by
  rw [hasPerfectFit_iff]
  push Not
  refine ⟨(1 - Real.exp (-(lam₀ * x))) / 2, ?_, ?_⟩
  · have hexp : Real.exp (-(lam₀ * x)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  · rintro ⟨lam, hlam⟩ hbdd
    dsimp only
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀ hlam
    have hsup_ge : lam ≤ sSup ((exponentialPDFReal lam) '' Set.Ioi (0 : ℝ)) := by
      by_contra hlt
      push Not at hlt
      set s := sSup ((exponentialPDFReal lam) '' Set.Ioi (0 : ℝ))
      have hgap : 0 < lam - s := sub_pos.mpr hlt
      set y : ℝ := (lam - s) / (2 * lam ^ 2)
      have hy : 0 < y := div_pos hgap (by positivity)
      have hle : exponentialPDFReal lam y ≤ s := le_csSup hbdd ⟨y, hy, rfl⟩
      rw [expPDF_of_pos hlam_pos hy] at hle
      have hexp : 1 - lam * y ≤ Real.exp (-(lam * y)) := by
        have := Real.add_one_le_exp (-(lam * y)); linarith
      have hly : lam * (1 - lam * y) = (lam + s) / 2 := by
        dsimp [y]
        field_simp [hlam_pos.ne']
        ring
      nlinarith
    rw [expPDF_of_pos hlam_pos hx]
    have hmono : Real.exp (-(lam * x)) ≤ Real.exp (-(lam₀ * x)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hcoeff_pos : 0 < 1 - (1 - Real.exp (-(lam₀ * x))) / 2 := by
      have : 0 < Real.exp (-(lam₀ * x)) := Real.exp_pos _
      linarith
    have h1 : (1 - (1 - Real.exp (-(lam₀ * x))) / 2) * lam ≤
        (1 - (1 - Real.exp (-(lam₀ * x))) / 2) *
          sSup ((exponentialPDFReal lam) '' Set.Ioi (0 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsup_ge hcoeff_pos.le
    have hexp_lt : Real.exp (-(lam₀ * x)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    nlinarith

/-- Density of the log-transformed exponential variable $Z = \log X$ (`sn-article.tex:318`):
$f_Z(z; \lambda) = \lambda e^z \exp(-\lambda e^z)$ for $z \in \mathbb{R}$ and $\lambda > 0$. -/
noncomputable def logExponentialDensity (lam z : ℝ) : ℝ :=
  lam * Real.exp z * Real.exp (-lam * Real.exp z)

lemma logExponentialDensity_def (lam : ℝ) :
    logExponentialDensity lam = fun z ↦ lam * Real.exp z * Real.exp (-lam * Real.exp z) := by rfl

@[simp]
lemma logExponentialDensity_apply (lam z : ℝ) :
    logExponentialDensity lam z = lam * Real.exp z * Real.exp (-lam * Real.exp z) := by rfl

/-- After log-transformation $Z = \log X$ (`sn-article.tex:318`), the exponential family attains
an exact global mode at every $z \in \mathbb{R}$ (achieved at $\lambda = e^{-z}$). -/
theorem logExponential_hasExactMode (z : ℝ) :
    HasExactMode Set.univ (fun lam : {r : ℝ // 0 < r} ↦ logExponentialDensity lam.1) z := by
  rw [hasExactMode_iff]
  refine ⟨⟨Real.exp (-z), Real.exp_pos _⟩, ?_, ?_⟩
  · simp only [logExponentialDensity_apply]
    positivity
  · intro z' _
    simp only [logExponentialDensity_apply]
    set u : ℝ := Real.exp (-z) * Real.exp z'
    have hu_z : Real.exp (-z) * Real.exp z = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hkey : u * Real.exp (-u) ≤ Real.exp (-1) := by
      have h1 : u ≤ Real.exp (u - 1) := by
        have := Real.add_one_le_exp (u - 1); linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
      have h3 : Real.exp (u - 1) * Real.exp (-u) = Real.exp (-1) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hlhs : Real.exp (-z) * Real.exp z' * Real.exp (-Real.exp (-z) * Real.exp z') =
        u * Real.exp (-u) := by
      dsimp [u]; congr 2; ring
    have hrhs : Real.exp (-z) * Real.exp z * Real.exp (-Real.exp (-z) * Real.exp z) =
        Real.exp (-1) := by
      have hneg : -Real.exp (-z) * Real.exp z = -1 := by linarith
      rw [hu_z, one_mul, hneg]
    rw [hlhs, hrhs]
    exact hkey

/-- Consequently, the log-transformed exponential family provides an approximate-mode perfect fit
for every $z \in \mathbb{R}$ (`sn-article.tex:318`). -/
theorem logExponential_hasPerfectFit (z : ℝ) :
    HasPerfectFit Set.univ (fun lam : {r : ℝ // 0 < r} ↦ logExponentialDensity lam.1) z :=
  (logExponential_hasExactMode z).hasPerfectFit (Set.mem_univ z)

end Papers.arxiv_2502_02213
