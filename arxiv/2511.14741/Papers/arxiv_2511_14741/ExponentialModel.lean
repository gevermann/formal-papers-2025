module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Pseudo-Poisson
   Distributions with Nonlinear Conditional Rates", arXiv:2511.14741,
   https://arxiv.org/abs/2511.14741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14741.PseudoPoisson

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Exponential Pseudo-Poisson Model

This module formalizes the exponential bivariate pseudo-Poisson distribution (Section 2.1–2.2 and
Figure 1 of `arXiv:2511.14741`), its parameter space, sub-models (Cases I–V), joint probability
mass function, closed-form moments, strict overdispersion, covariance, Pearson correlation, and
the moment ratio used in method-of-moments estimation. All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_14741.expCondRate`, `Papers.arxiv_2511_14741.expCondRateNN`:
  exponential conditional Poisson rate `δ + β * (1 - exp (-γ * x₁))`.
* `Papers.arxiv_2511_14741.IsExpParams`, `Papers.arxiv_2511_14741.IsExpCaseI` through
  `Papers.arxiv_2511_14741.IsExpCaseV`: exponential parameter domain and constrained sub-models.
* `Papers.arxiv_2511_14741.expMeasure`, `Papers.arxiv_2511_14741.IsExpPseudoPoisson`:
  canonical joint distribution on `ℕ × ℕ` and law predicate.
* `Papers.arxiv_2511_14741.expMeasure_real_singleton`: joint probability mass function.
* `Papers.arxiv_2511_14741.integral_snd_expMeasure`,
  `Papers.arxiv_2511_14741.variance_snd_expMeasure`,
  `Papers.arxiv_2511_14741.covariance_expMeasure`,
  `Papers.arxiv_2511_14741.expRho`, `Papers.arxiv_2511_14741.pearsonCorr_expMeasure`:
  closed-form moments, strict overdispersion, covariance, and Pearson correlation.
* `Papers.arxiv_2511_14741.expMomentRatio`, `Papers.arxiv_2511_14741.exp_moment_ratio_eq`:
  exponential moment ratio for method-of-moments estimation.

## Source correspondence

* Section 2 Definition (`main.tex:184-192`): `expCondRate`, `IsExpParams`,
  `IsExpCaseI`–`IsExpCaseV`.
* Figure 1 (`\label{fig:exp flow}`, `main.tex:194-228`): `IsExpCaseI.isExpParams`,
  `IsExpCaseII.isExpParams`, `IsExpCaseIII.isExpParams`, `IsExpCaseIV.isExpCaseI`,
  `IsExpCaseIV.isExpCaseII`, `IsExpCaseV.isExpCaseIII`, `IsExpCaseV.isExpCaseII`.
* Section 2.1 (`\label{eq:P(X1, X2) exp}`, `main.tex:230-238`): `expMeasure`,
  `IsExpPseudoPoisson`, `expMeasure_real_singleton`.
* Section 2.2 (`\label{sec: moments exp}`, `main.tex:239-291`): `integral_fst_expMeasure`,
  `variance_fst_expMeasure`, `integral_exp_neg_mul_poissonMeasure`, `integral_snd_expMeasure`,
  `variance_snd_expMeasure`, `integral_snd_lt_variance_snd_expMeasure`,
  `integral_natCast_mul_pow_exp_neg_poissonMeasure`, `integral_fst_mul_snd_expMeasure`,
  `covariance_expMeasure`, `expRho`, `pearsonCorr_expMeasure`.
* Section 2.2.1 (`\label{eq: nu exp}`, `main.tex:308-311`): `expMomentRatio`,
  `exp_moment_ratio_eq`.
-/

public section

namespace Papers.arxiv_2511_14741

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

/-! ### Conditional rate, parameter space, and sub-models -/

/-- Exponential conditional rate `λ₂(x₁) = δ + β * (1 - exp (-γ * x₁))` (`main.tex:188`). -/
noncomputable def expCondRate (β γ δ : ℝ) (x₁ : ℕ) : ℝ :=
  δ + β * (1 - Real.exp (-γ * (x₁ : ℝ)))

/-- Definitional unfolding of `expCondRate`. -/
theorem expCondRate_def (β γ δ : ℝ) :
    expCondRate β γ δ = fun x₁ : ℕ ↦ δ + β * (1 - Real.exp (-γ * (x₁ : ℝ))) := by
  rfl

/-- Applied evaluation of `expCondRate`. -/
@[simp]
theorem expCondRate_apply (β γ δ : ℝ) (x₁ : ℕ) :
    expCondRate β γ δ x₁ = δ + β * (1 - Real.exp (-(γ * (x₁ : ℝ)))) := by
  simp only [expCondRate_def, neg_mul]

/-- At `x₁ = 0`, the exponential conditional rate equals the intercept `δ`. -/
theorem expCondRate_zero (β γ δ : ℝ) : expCondRate β γ δ 0 = δ := by
  simp

/-- Nonnegative-real conditional rate for the exponential pseudo-Poisson kernel. -/
noncomputable def expCondRateNN (β γ δ : ℝ) (x₁ : ℕ) : ℝ≥0 :=
  (expCondRate β γ δ x₁).toNNReal

/-- Definitional unfolding of `expCondRateNN`. -/
theorem expCondRateNN_def (β γ δ : ℝ) :
    expCondRateNN β γ δ = fun x₁ ↦ (expCondRate β γ δ x₁).toNNReal := by
  rfl

/-- Applied evaluation of `expCondRateNN`. -/
@[simp]
theorem expCondRateNN_apply (β γ δ : ℝ) (x₁ : ℕ) :
    expCondRateNN β γ δ x₁ = (δ + β * (1 - Real.exp (-(γ * (x₁ : ℝ))))).toNNReal := by
  rw [expCondRateNN_def]
  simp

/-- At `x₁ = 0`, `expCondRateNN` evaluates to `δ.toNNReal`. -/
theorem expCondRateNN_zero (β γ δ : ℝ) : expCondRateNN β γ δ 0 = δ.toNNReal := by
  simp

/-- Valid parameter space for the exponential pseudo-Poisson model (`main.tex:190, 238`):
`α > 0`, `γ > 0`, `β ≠ 0`, and `δ ≥ max (-β) 0`. -/
def IsExpParams (α β γ δ : ℝ) : Prop :=
  0 < α ∧ 0 < γ ∧ β ≠ 0 ∧ max (-β) 0 ≤ δ

/-- Definitional unfolding of `IsExpParams`. -/
theorem isExpParams_def (α β γ δ : ℝ) :
    IsExpParams α β γ δ ↔ 0 < α ∧ 0 < γ ∧ β ≠ 0 ∧ max (-β) 0 ≤ δ := by rfl

/-- Characterization of `IsExpParams` in `simp` normal form. -/
@[simp]
theorem isExpParams_iff (α β γ δ : ℝ) :
    IsExpParams α β γ δ ↔ 0 < α ∧ 0 < γ ∧ ¬β = 0 ∧ -β ≤ δ ∧ 0 ≤ δ := by
  simp [isExpParams_def]

namespace IsExpParams

variable {α β γ δ : ℝ}

/-- The marginal rate `α` is strictly positive. -/
theorem alpha_pos (h : IsExpParams α β γ δ) : 0 < α := h.1

/-- The decay rate `γ` is strictly positive. -/
theorem gamma_pos (h : IsExpParams α β γ δ) : 0 < γ := h.2.1

/-- The amplitude `β` is nonzero. -/
theorem beta_ne_zero (h : IsExpParams α β γ δ) : β ≠ 0 := h.2.2.1

/-- The intercept `δ` satisfies `max (-β) 0 ≤ δ`. -/
theorem max_neg_beta_zero_le_delta (h : IsExpParams α β γ δ) : max (-β) 0 ≤ δ := h.2.2.2

/-- The intercept `δ` is nonnegative. -/
theorem delta_nonneg (h : IsExpParams α β γ δ) : 0 ≤ δ :=
  (le_max_right (-β) 0).trans h.max_neg_beta_zero_le_delta

/-- The intercept `δ` satisfies `-β ≤ δ`. -/
theorem neg_beta_le_delta (h : IsExpParams α β γ δ) : -β ≤ δ :=
  (le_max_left (-β) 0).trans h.max_neg_beta_zero_le_delta

/-- The sum `δ + β` is nonnegative. -/
theorem zero_le_delta_add_beta (h : IsExpParams α β γ δ) : 0 ≤ δ + β := by
  linarith [h.neg_beta_le_delta]

private lemma one_sub_exp_bounds {γ : ℝ} (hγ : 0 < γ) (x₁ : ℕ) :
    0 ≤ 1 - Real.exp (-(γ * (x₁ : ℝ))) ∧ 1 - Real.exp (-(γ * (x₁ : ℝ))) < 1 := by
  have h1 : Real.exp (-(γ * (x₁ : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) x₁]
  exact ⟨sub_nonneg.mpr h1, sub_lt_self 1 (Real.exp_pos _)⟩

/-- The exponential conditional rate is nonnegative for all `x₁ : ℕ`. -/
theorem expCondRate_nonneg (h : IsExpParams α β γ δ) (x₁ : ℕ) :
    0 ≤ expCondRate β γ δ x₁ := by
  rw [expCondRate_apply]
  obtain ⟨h0, h1⟩ := one_sub_exp_bounds h.gamma_pos x₁
  rcases lt_or_gt_of_ne h.beta_ne_zero with hβ | hβ
  · have hmul : β * 1 ≤ β * (1 - Real.exp (-(γ * (x₁ : ℝ)))) :=
      mul_le_mul_of_nonpos_left h1.le hβ.le
    linarith [h.zero_le_delta_add_beta]
  · exact add_nonneg h.delta_nonneg (mul_nonneg hβ.le h0)

/-- The exponential conditional rate is strictly positive for all `0 < x₁`. -/
theorem expCondRate_pos (h : IsExpParams α β γ δ) {x₁ : ℕ} (hx₁ : 0 < x₁) :
    0 < expCondRate β γ δ x₁ := by
  rw [expCondRate_apply]
  have hx₁_pos : (0 : ℝ) < x₁ := by exact_mod_cast hx₁
  have hexp_lt : Real.exp (-(γ * (x₁ : ℝ))) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [h.gamma_pos]
  have hsub_pos : 0 < 1 - Real.exp (-(γ * (x₁ : ℝ))) := sub_pos.mpr hexp_lt
  have hsub_lt : 1 - Real.exp (-(γ * (x₁ : ℝ))) < 1 := sub_lt_self 1 (Real.exp_pos _)
  rcases lt_or_gt_of_ne h.beta_ne_zero with hβ | hβ
  · have hmul : β * 1 < β * (1 - Real.exp (-(γ * (x₁ : ℝ)))) :=
      (mul_lt_mul_left_of_neg hβ).mpr hsub_lt
    linarith [h.zero_le_delta_add_beta]
  · linarith [h.delta_nonneg, mul_pos hβ hsub_pos]

/-- The exponential conditional rate is bounded above by `δ + max β 0`. -/
theorem expCondRate_le (h : IsExpParams α β γ δ) (x₁ : ℕ) :
    expCondRate β γ δ x₁ ≤ δ + max β 0 := by
  rw [expCondRate_apply]
  obtain ⟨h0, h1⟩ := one_sub_exp_bounds h.gamma_pos x₁
  have hmul : β * (1 - Real.exp (-(γ * (x₁ : ℝ)))) ≤ max β 0 :=
    (mul_le_mul_of_nonneg_right (le_max_left β 0) h0).trans
      (mul_le_of_le_one_right (le_max_right β 0) h1.le)
  linarith

/-- Coercing `expCondRateNN` back to `ℝ` recovers `expCondRate` under `IsExpParams`. -/
theorem coe_expCondRateNN (h : IsExpParams α β γ δ) (x₁ : ℕ) :
    (expCondRateNN β γ δ x₁ : ℝ) = expCondRate β γ δ x₁ := by
  rw [expCondRateNN_def]; exact Real.coe_toNNReal _ (h.expCondRate_nonneg x₁)

/-- Upper bound for `(expCondRateNN β γ δ x₁ : ℝ)` under `IsExpParams`. -/
theorem expCondRateNN_le (h : IsExpParams α β γ δ) (x₁ : ℕ) :
    (expCondRateNN β γ δ x₁ : ℝ) ≤ δ + max β 0 := by
  rw [h.coe_expCondRateNN]; exact h.expCondRate_le x₁

end IsExpParams

/-- At `x₁ = 0`, `expCondRate` is strictly positive if and only if `0 < δ`. -/
theorem expCondRate_zero_pos_iff (β γ δ : ℝ) : 0 < expCondRate β γ δ 0 ↔ 0 < δ := by
  rw [expCondRate_zero]

/-- Case I exponential sub-model (`fig:exp flow`, `main.tex:199-200`): `β = 1` or `β = -1`. -/
def IsExpCaseI (α β γ δ : ℝ) : Prop := IsExpParams α β γ δ ∧ (β = 1 ∨ β = -1)

/-- Definitional unfolding of `IsExpCaseI`. -/
theorem isExpCaseI_def (α β γ δ : ℝ) :
    IsExpCaseI α β γ δ ↔ IsExpParams α β γ δ ∧ (β = 1 ∨ β = -1) := by rfl

/-- Characterization of `IsExpCaseI` in terms of primitive parameter constraints. -/
@[simp]
theorem isExpCaseI_iff (α β γ δ : ℝ) :
    IsExpCaseI α β γ δ ↔
      (0 < α ∧ 0 < γ ∧ ¬β = 0 ∧ -β ≤ δ ∧ 0 ≤ δ) ∧ (β = 1 ∨ β = -1) := by
  simp [isExpCaseI_def]

/-- Case II exponential sub-model (`fig:exp flow`, `main.tex:204`): `γ = 1`. -/
def IsExpCaseII (α β γ δ : ℝ) : Prop := IsExpParams α β γ δ ∧ γ = 1

/-- Definitional unfolding of `IsExpCaseII`. -/
theorem isExpCaseII_def (α β γ δ : ℝ) :
    IsExpCaseII α β γ δ ↔ IsExpParams α β γ δ ∧ γ = 1 := by rfl

/-- Characterization of `IsExpCaseII` in terms of primitive parameter constraints. -/
@[simp]
theorem isExpCaseII_iff (α β γ δ : ℝ) :
    IsExpCaseII α β γ δ ↔ (0 < α ∧ 0 < γ ∧ ¬β = 0 ∧ -β ≤ δ ∧ 0 ≤ δ) ∧ γ = 1 := by
  simp [isExpCaseII_def]

/-- Case III no-intercept sub-model (`fig:exp flow`, `main.tex:211`): `δ = 0`. -/
def IsExpCaseIII (α β γ δ : ℝ) : Prop := IsExpParams α β γ δ ∧ δ = 0

/-- Definitional unfolding of `IsExpCaseIII`. -/
theorem isExpCaseIII_def (α β γ δ : ℝ) :
    IsExpCaseIII α β γ δ ↔ IsExpParams α β γ δ ∧ δ = 0 := by rfl

/-- Characterization of `IsExpCaseIII` in terms of primitive parameter constraints. -/
@[simp]
theorem isExpCaseIII_iff (α β γ δ : ℝ) :
    IsExpCaseIII α β γ δ ↔ (0 < α ∧ 0 < γ ∧ ¬β = 0 ∧ -β ≤ δ ∧ 0 ≤ δ) ∧ δ = 0 := by
  simp [isExpCaseIII_def]

/-- Case IV exponential sub-model (`fig:exp flow`, `main.tex:207-208`):
`β ∈ {1, -1}` and `γ = 1`. -/
def IsExpCaseIV (α β γ δ : ℝ) : Prop := IsExpParams α β γ δ ∧ (β = 1 ∨ β = -1) ∧ γ = 1

/-- Definitional unfolding of `IsExpCaseIV`. -/
theorem isExpCaseIV_def (α β γ δ : ℝ) :
    IsExpCaseIV α β γ δ ↔ IsExpParams α β γ δ ∧ (β = 1 ∨ β = -1) ∧ γ = 1 := by rfl

/-- Characterization of `IsExpCaseIV` in terms of primitive parameter constraints. -/
@[simp]
theorem isExpCaseIV_iff (α β γ δ : ℝ) :
    IsExpCaseIV α β γ δ ↔
      (0 < α ∧ 0 < γ ∧ ¬β = 0 ∧ -β ≤ δ ∧ 0 ≤ δ) ∧ (β = 1 ∨ β = -1) ∧ γ = 1 := by
  simp [isExpCaseIV_def]

/-- Case V exponential sub-model (`fig:exp flow`, `main.tex:215`): `γ = 1` and `δ = 0`. -/
def IsExpCaseV (α β γ δ : ℝ) : Prop := IsExpParams α β γ δ ∧ γ = 1 ∧ δ = 0

/-- Definitional unfolding of `IsExpCaseV`. -/
theorem isExpCaseV_def (α β γ δ : ℝ) :
    IsExpCaseV α β γ δ ↔ IsExpParams α β γ δ ∧ γ = 1 ∧ δ = 0 := by rfl

/-- Characterization of `IsExpCaseV` in terms of primitive parameter constraints. -/
@[simp]
theorem isExpCaseV_iff (α β γ δ : ℝ) :
    IsExpCaseV α β γ δ ↔
      (0 < α ∧ 0 < γ ∧ ¬β = 0 ∧ -β ≤ δ ∧ 0 ≤ δ) ∧ γ = 1 ∧ δ = 0 := by
  simp [isExpCaseV_def]

/-- Figure 1 flow implication (`fig:exp flow`): Case I specializes the exponential model. -/
theorem IsExpCaseI.isExpParams {α β γ δ : ℝ} (h : IsExpCaseI α β γ δ) : IsExpParams α β γ δ := h.1

/-- Figure 1 flow implication (`fig:exp flow`): Case II specializes the exponential model. -/
theorem IsExpCaseII.isExpParams {α β γ δ : ℝ} (h : IsExpCaseII α β γ δ) : IsExpParams α β γ δ :=
  h.1

/-- Figure 1 flow implication (`fig:exp flow`): Case III specializes the exponential model. -/
theorem IsExpCaseIII.isExpParams {α β γ δ : ℝ} (h : IsExpCaseIII α β γ δ) : IsExpParams α β γ δ :=
  h.1

/-- Figure 1 flow implication (`fig:exp flow`): Case IV specializes Case I. -/
theorem IsExpCaseIV.isExpCaseI {α β γ δ : ℝ} (h : IsExpCaseIV α β γ δ) : IsExpCaseI α β γ δ :=
  ⟨h.1, h.2.1⟩

/-- Figure 1 flow implication (`fig:exp flow`): Case IV specializes Case II. -/
theorem IsExpCaseIV.isExpCaseII {α β γ δ : ℝ} (h : IsExpCaseIV α β γ δ) : IsExpCaseII α β γ δ :=
  ⟨h.1, h.2.2⟩

/-- Figure 1 flow implication (`fig:exp flow`): Case V specializes Case III. -/
theorem IsExpCaseV.isExpCaseIII {α β γ δ : ℝ} (h : IsExpCaseV α β γ δ) : IsExpCaseIII α β γ δ :=
  ⟨h.1, h.2.2⟩

/-- Figure 1 flow implication (`fig:exp flow`): Case V specializes Case II. -/
theorem IsExpCaseV.isExpCaseII {α β γ δ : ℝ} (h : IsExpCaseV α β γ δ) : IsExpCaseII α β γ δ :=
  ⟨h.1, h.2.1⟩

/-- Case IV specializes the full exponential model. -/
theorem IsExpCaseIV.isExpParams {α β γ δ : ℝ} (h : IsExpCaseIV α β γ δ) : IsExpParams α β γ δ :=
  h.1

/-- Case V specializes the full exponential model. -/
theorem IsExpCaseV.isExpParams {α β γ δ : ℝ} (h : IsExpCaseV α β γ δ) : IsExpParams α β γ δ := h.1

/-- The no-intercept constraint `δ = 0` in Case III forces `0 < β` (`main.tex:192`). -/
theorem IsExpCaseIII.beta_pos {α β γ δ : ℝ} (h : IsExpCaseIII α β γ δ) : 0 < β := by
  have hle : -β ≤ 0 := by simpa [h.2] using h.1.neg_beta_le_delta
  exact lt_of_le_of_ne (by linarith) h.1.beta_ne_zero.symm

/-- Case V also forces `0 < β` by specializing Case III. -/
theorem IsExpCaseV.beta_pos {α β γ δ : ℝ} (h : IsExpCaseV α β γ δ) : 0 < β :=
  h.isExpCaseIII.beta_pos

/-! ### Measure, law, and probability mass functions -/

/-- Canonical joint measure on `ℕ × ℕ` for the exponential pseudo-Poisson model. -/
noncomputable def expMeasure (α β γ δ : ℝ) : Measure (ℕ × ℕ) :=
  pseudoPoissonMeasure α.toNNReal (expCondRateNN β γ δ)

/-- Definitional unfolding of `expMeasure`. -/
theorem expMeasure_def (α β γ δ : ℝ) :
    expMeasure α β γ δ = pseudoPoissonMeasure α.toNNReal (expCondRateNN β γ δ) := by rfl

instance instIsProbabilityMeasureExpMeasure (α β γ δ : ℝ) :
    IsProbabilityMeasure (expMeasure α β γ δ) := by
  rw [expMeasure_def]; infer_instance

/-- The first marginal of `expMeasure α β γ δ` is `poissonMeasure α.toNNReal`. -/
@[simp]
theorem fst_expMeasure (α β γ δ : ℝ) :
    (expMeasure α β γ δ).fst = poissonMeasure α.toNNReal := by
  rw [expMeasure_def, fst_pseudoPoissonMeasure]

/-- Law predicate asserting that `(X₁, X₂)` on `(Ω, P)` follows the exponential pseudo-Poisson
distribution with parameters `(α, β, γ, δ)`. -/
def IsExpPseudoPoisson {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ X₂ : Ω → ℕ) (α β γ δ : ℝ) : Prop :=
  IsBivariatePseudoPoisson P X₁ X₂ α.toNNReal (expCondRateNN β γ δ)

/-- Definitional unfolding of `IsExpPseudoPoisson`. -/
theorem isExpPseudoPoisson_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ X₂ : Ω → ℕ) (α β γ δ : ℝ) :
    IsExpPseudoPoisson P X₁ X₂ α β γ δ ↔
      IsBivariatePseudoPoisson P X₁ X₂ α.toNNReal (expCondRateNN β γ δ) := by rfl

/-- Characterization of `IsExpPseudoPoisson` via `HasLaw`. -/
@[simp]
theorem isExpPseudoPoisson_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ X₂ : Ω → ℕ) (α β γ δ : ℝ) :
    IsExpPseudoPoisson P X₁ X₂ α β γ δ ↔
      HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (expMeasure α β γ δ) P := by
  rw [isExpPseudoPoisson_def, isBivariatePseudoPoisson_iff, expMeasure_def]

/-- The coordinate projections on `ℕ × ℕ` have law `expMeasure α β γ δ`. -/
theorem isExpPseudoPoisson_prod (α β γ δ : ℝ) :
    IsExpPseudoPoisson (expMeasure α β γ δ) Prod.fst Prod.snd α β γ δ := by
  rw [isExpPseudoPoisson_def, expMeasure_def]
  exact isBivariatePseudoPoisson_prod α.toNNReal (expCondRateNN β γ δ)

/-- If `(X₁, X₂)` satisfies `IsExpPseudoPoisson`, the pair has law `expMeasure α β γ δ`. -/
theorem IsExpPseudoPoisson.hasLaw_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℕ} {α β γ δ : ℝ} (h : IsExpPseudoPoisson P X₁ X₂ α β γ δ) :
    HasLaw (fun ω ↦ (X₁ ω, X₂ ω)) (expMeasure α β γ δ) P :=
  (isExpPseudoPoisson_iff P X₁ X₂ α β γ δ).mp h

/-- If `(X₁, X₂)` satisfies `IsExpPseudoPoisson`, `X₁` has marginal law `poissonMeasure`. -/
theorem IsExpPseudoPoisson.hasLaw_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℕ} {α β γ δ : ℝ} (h : IsExpPseudoPoisson P X₁ X₂ α β γ δ) :
    HasLaw X₁ (poissonMeasure α.toNNReal) P :=
  IsBivariatePseudoPoisson.hasLaw_fst h

/-- Joint probability mass function `P(X₁ = x₁, X₂ = x₂)` (`eq:P(X1, X2) exp`,
`main.tex:236`). -/
theorem expMeasure_real_singleton {α β γ δ : ℝ} (h : IsExpParams α β γ δ) (x₁ x₂ : ℕ) :
    (expMeasure α β γ δ).real {(x₁, x₂)} =
      (Real.exp (-α) * α ^ x₁ / (x₁ ! : ℝ)) *
        (Real.exp (-(δ + β * (1 - Real.exp (-γ * (x₁ : ℝ))))) *
          (δ + β * (1 - Real.exp (-γ * (x₁ : ℝ)))) ^ x₂ / (x₂ ! : ℝ)) := by
  rw [expMeasure_def, pseudoPoissonMeasure_real_singleton,
    Real.coe_toNNReal α h.alpha_pos.le, h.coe_expCondRateNN x₁, expCondRate_def]

/-- Case III degeneracy (`main.tex:192`): when `δ = 0`, any outcome `(0, x₂)` with `0 < x₂`
has zero probability mass. -/
theorem expMeasure_real_singleton_zero_of_delta_zero {α β γ : ℝ} {x₂ : ℕ} (hx₂ : 0 < x₂) :
    (expMeasure α β γ 0).real {(0, x₂)} = 0 := by
  rw [expMeasure_def]
  exact pseudoPoissonMeasure_real_singleton_eq_zero_of_rate_zero _ _ (by simp) hx₂

/-- Case III degeneracy phrased directly on `IsExpCaseIII`. -/
theorem IsExpCaseIII.expMeasure_real_singleton_zero {α β γ δ : ℝ}
    (h : IsExpCaseIII α β γ δ) {x₂ : ℕ} (hx₂ : 0 < x₂) :
    (expMeasure α β γ δ).real {(0, x₂)} = 0 := by
  rw [h.2]; exact expMeasure_real_singleton_zero_of_delta_zero hx₂

/-! ### Closed-form moments, variance, covariance, and correlation -/

private lemma hasSum_natCast_mul_pow_poissonMeasure (r : ℝ≥0) (z : ℝ) :
    HasSum (fun k : ℕ ↦ Real.exp (-r) * (r : ℝ) ^ k / (k ! : ℝ) * ((k : ℝ) * z ^ k))
      ((r : ℝ) * z * Real.exp ((z - 1) * r)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  have hsum := (TauCeti.Probability.hasSum_pow_poissonMeasure r z).mul_left ((r : ℝ) * z)
  refine hsum.congr_fun fun k ↦ ?_
  rw [Nat.factorial_succ]; push_cast
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma integrable_pow_poissonMeasure (r : ℝ≥0) (z : ℝ) :
    Integrable (fun k : ℕ ↦ z ^ k) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (TauCeti.Probability.hasSum_pow_poissonMeasure r |z|).summable.congr fun k ↦ ?_
  rw [norm_pow, Real.norm_eq_abs]

private lemma memLp_pow_poissonMeasure (r : ℝ≥0) (z : ℝ) :
    MemLp (fun k : ℕ ↦ z ^ k) 2 (poissonMeasure r) := by
  rw [memLp_two_iff_integrable_sq (Measurable.of_discrete.aestronglyMeasurable)]
  have heq : (fun k : ℕ ↦ (z ^ k) ^ 2) = fun k : ℕ ↦ (z ^ 2) ^ k := by
    funext k; rw [← pow_mul, mul_comm k 2, pow_mul]
  rw [heq]; exact integrable_pow_poissonMeasure r (z ^ 2)

private lemma integral_pow_poissonMeasure (r : ℝ≥0) (z : ℝ) :
    ∫ k : ℕ, z ^ k ∂poissonMeasure r = Real.exp ((r : ℝ) * (z - 1)) := by
  rw [integral_poissonMeasure]; simp only [smul_eq_mul]
  rw [(TauCeti.Probability.hasSum_pow_poissonMeasure r z).tsum_eq, mul_comm (z - 1) (r : ℝ)]

private lemma integrable_natCast_mul_pow_poissonMeasure (r : ℝ≥0) (z : ℝ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * z ^ k) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (hasSum_natCast_mul_pow_poissonMeasure r |z|).summable.congr fun k ↦ ?_
  rw [norm_mul, Real.norm_natCast, norm_pow, Real.norm_eq_abs]

private lemma integral_natCast_mul_pow_poissonMeasure (r : ℝ≥0) (z : ℝ) :
    ∫ k : ℕ, (k : ℝ) * z ^ k ∂poissonMeasure r =
      (r : ℝ) * z * Real.exp ((r : ℝ) * (z - 1)) := by
  rw [integral_poissonMeasure]; simp only [smul_eq_mul]
  rw [(hasSum_natCast_mul_pow_poissonMeasure r z).tsum_eq, mul_comm (z - 1) (r : ℝ)]

private lemma exp_rpow_eq (α t : ℝ) : (Real.exp α) ^ t = Real.exp (α * t) :=
  (Real.exp_mul α t).symm

private lemma exp_neg_pow_eq (γ : ℝ) (x₁ : ℕ) :
    (Real.exp (-γ)) ^ x₁ = Real.exp (-γ * (x₁ : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]

private lemma coe_expCondRateNN_eq_affine_apply {α β γ δ : ℝ} (h : IsExpParams α β γ δ)
    (x₁ : ℕ) : (expCondRateNN β γ δ x₁ : ℝ) = (δ + β) - β * (Real.exp (-γ)) ^ x₁ := by
  rw [h.coe_expCondRateNN x₁, expCondRate_def, exp_neg_pow_eq]; ring

private lemma exp_nu_bounds {γ : ℝ} (hγ : 0 < γ) : 0 < Real.exp (-γ) ∧ Real.exp (-γ) < 1 :=
  ⟨Real.exp_pos (-γ), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)⟩

private lemma exp_mean_snd_pos {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    0 < δ + β * (1 - (Real.exp α) ^ (Real.exp (-γ) - 1)) := by
  obtain ⟨_, hν1⟩ := exp_nu_bounds h.gamma_pos
  have hrpow_pos : 0 < (Real.exp α) ^ (Real.exp (-γ) - 1) := by
    rw [exp_rpow_eq]; exact Real.exp_pos _
  have hrpow_lt_one : (Real.exp α) ^ (Real.exp (-γ) - 1) < 1 := by
    rw [exp_rpow_eq, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg h.alpha_pos (sub_neg.mpr hν1)
  have hsub_pos : 0 < 1 - (Real.exp α) ^ (Real.exp (-γ) - 1) := sub_pos.mpr hrpow_lt_one
  have hsub_lt : 1 - (Real.exp α) ^ (Real.exp (-γ) - 1) < 1 := sub_lt_self 1 hrpow_pos
  rcases lt_or_gt_of_ne h.beta_ne_zero with hβ | hβ
  · have hmul : β * 1 < β * (1 - (Real.exp α) ^ (Real.exp (-γ) - 1)) :=
      (mul_lt_mul_left_of_neg hβ).mpr hsub_lt
    linarith [h.zero_le_delta_add_beta]
  · linarith [h.delta_nonneg, mul_pos hβ hsub_pos]

private lemma exp_rpow_diff_pos {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    0 < (Real.exp α) ^ ((Real.exp (-γ)) ^ 2 - 1) -
      (Real.exp α) ^ (2 * Real.exp (-γ) - 2) := by
  obtain ⟨_, hν1⟩ := exp_nu_bounds hγ
  rw [exp_rpow_eq, exp_rpow_eq, sub_pos, Real.exp_lt_exp]
  have hsq : 0 < (Real.exp (-γ) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hν1.ne)
  have hdiff : α * (2 * Real.exp (-γ) - 2) + α * (Real.exp (-γ) - 1) ^ 2 =
      α * ((Real.exp (-γ)) ^ 2 - 1) := by ring
  linarith [mul_pos hα hsq]

/-- The first coordinate `p ↦ (p.1 : ℝ)` is in `L²(expMeasure α β γ δ)`. -/
theorem memLp_fst_expMeasure (α β γ δ : ℝ) :
    MemLp (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) 2 (expMeasure α β γ δ) := by
  rw [expMeasure_def]; exact memLp_fst_pseudoPoissonMeasure α.toNNReal (expCondRateNN β γ δ)

/-- The exponential conditional rate belongs to `L²(poissonMeasure α.toNNReal)`. -/
theorem memLp_expCondRateNN {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    MemLp (fun x₁ : ℕ ↦ (expCondRateNN β γ δ x₁ : ℝ)) 2 (poissonMeasure α.toNNReal) := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (max (δ + max β 0) 0) ?_
  filter_upwards with x₁
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact (h.expCondRateNN_le x₁).trans (le_max_left _ _)

/-- The second coordinate `p ↦ (p.2 : ℝ)` is in `L²(expMeasure α β γ δ)`. -/
theorem memLp_snd_expMeasure {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    MemLp (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) 2 (expMeasure α β γ δ) := by
  rw [expMeasure_def, memLp_snd_pseudoPoissonMeasure_iff]; exact memLp_expCondRateNN h

/-- Mean of the first coordinate (`eq: E(X1) exp`, `main.tex:242`): `E[X₁] = α`. -/
@[simp]
theorem integral_fst_expMeasure {α : ℝ} (hα : 0 < α) (β γ δ : ℝ) :
    ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂expMeasure α β γ δ = α := by
  rw [expMeasure_def, integral_fst_pseudoPoissonMeasure, Real.coe_toNNReal α hα.le]

/-- Variance of the first coordinate (`eq: Var(X1) exp`, `main.tex:255`): `Var(X₁) = α`. -/
@[simp]
theorem variance_fst_expMeasure {α : ℝ} (hα : 0 < α) (β γ δ : ℝ) :
    Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); expMeasure α β γ δ] = α := by
  rw [expMeasure_def, variance_fst_pseudoPoissonMeasure, Real.coe_toNNReal α hα.le]

/-- Exponential generating identity (`eq: E(e) exp`, `main.tex:248-252`):
`E[ν^X₁] = μ^(ν - 1)` where `μ = exp α` and `ν = exp (-γ)`. -/
theorem integral_exp_neg_mul_poissonMeasure {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    ∫ x₁ : ℕ, (Real.exp (-γ)) ^ x₁ ∂poissonMeasure α.toNNReal =
      (Real.exp α) ^ (Real.exp (-γ) - 1) := by
  rw [integral_pow_poissonMeasure, Real.coe_toNNReal α hα.le, exp_rpow_eq]

/-- Strict bounds `1 / μ < μ ^ (ν - 1) < 1` (`main.tex:253`). -/
theorem inv_exp_lt_exp_rpow_lt_one {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    1 / Real.exp α < (Real.exp α) ^ (Real.exp (-γ) - 1) ∧
      (Real.exp α) ^ (Real.exp (-γ) - 1) < 1 := by
  obtain ⟨_, hν1⟩ := exp_nu_bounds hγ
  rw [exp_rpow_eq, one_div, ← Real.exp_neg]
  exact ⟨Real.exp_lt_exp.mpr (by nlinarith),
    Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hα (sub_neg.mpr hν1))⟩

/-- Expectation of the second coordinate (`eq: E(X2) exp`, `main.tex:243-244`):
`E[X₂] = δ + β * (1 - μ^(ν - 1))`. -/
theorem integral_snd_expMeasure {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure α β γ δ =
      δ + β * (1 - (Real.exp α) ^ (Real.exp (-γ) - 1)) := by
  rw [expMeasure_def, integral_snd_pseudoPoissonMeasure _ _
    ((memLp_expCondRateNN h).integrable one_le_two)]
  simp_rw [coe_expCondRateNN_eq_affine_apply h]
  rw [integral_sub (integrable_const _)
    ((integrable_pow_poissonMeasure α.toNNReal (Real.exp (-γ))).const_mul β),
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_exp_neg_mul_poissonMeasure h.alpha_pos γ]
  ring

/-- Strict positivity of the mean of `X₂` (`main.tex:253`): `0 < E[X₂]`. -/
theorem integral_snd_expMeasure_pos {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    0 < ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure α β γ δ := by
  rw [integral_snd_expMeasure h]; exact exp_mean_snd_pos h

/-- Variance of the second coordinate (`eq: Var(X2)`, `main.tex:260-264`):
`Var(X₂) = β * (1 - μ^(ν - 1)) + δ + β² * (μ^(ν² - 1) - μ^(2ν - 2))`. -/
theorem variance_snd_expMeasure {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] =
      β * (1 - (Real.exp α) ^ (Real.exp (-γ) - 1)) + δ +
        β ^ 2 * ((Real.exp α) ^ ((Real.exp (-γ)) ^ 2 - 1) -
          (Real.exp α) ^ (2 * Real.exp (-γ) - 2)) := by
  rw [expMeasure_def, variance_snd_pseudoPoissonMeasure _ _ (memLp_expCondRateNN h),
    ← expMeasure_def, integral_snd_expMeasure h]
  simp_rw [coe_expCondRateNN_eq_affine_apply h]
  rw [variance_const_sub (Measurable.of_discrete.aestronglyMeasurable) (δ + β),
    variance_const_mul, variance_eq_sub (memLp_pow_poissonMeasure α.toNNReal (Real.exp (-γ)))]
  simp only [Pi.pow_apply]
  have hsq : (fun x₁ : ℕ ↦ ((Real.exp (-γ)) ^ x₁) ^ 2) =
      fun x₁ : ℕ ↦ ((Real.exp (-γ)) ^ 2) ^ x₁ := by
    funext x₁; rw [← pow_mul, mul_comm x₁ 2, pow_mul]
  rw [hsq, integral_pow_poissonMeasure, integral_exp_neg_mul_poissonMeasure h.alpha_pos γ,
    Real.coe_toNNReal α h.alpha_pos.le, ← exp_rpow_eq]
  have hrpow2 : ((Real.exp α) ^ (Real.exp (-γ) - 1)) ^ 2 =
      (Real.exp α) ^ (2 * Real.exp (-γ) - 2) := by
    rw [exp_rpow_eq, exp_rpow_eq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hrpow2]; ring

/-- Strict overdispersion of the second marginal (`main.tex:266`): `E[X₂] < Var(X₂)`. -/
theorem integral_snd_lt_variance_snd_expMeasure {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    (∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure α β γ δ) <
      Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] := by
  rw [integral_snd_expMeasure h, variance_snd_expMeasure h]
  have hmul : 0 < β ^ 2 * ((Real.exp α) ^ ((Real.exp (-γ)) ^ 2 - 1) -
      (Real.exp α) ^ (2 * Real.exp (-γ) - 2)) :=
    mul_pos (sq_pos_of_ne_zero h.beta_ne_zero) (exp_rpow_diff_pos h.alpha_pos h.gamma_pos)
  linarith

/-- Weighted exponential moment (`main.tex:274-281`):
`E[X₁ * ν^X₁] = α * ν * μ^(ν - 1)`. -/
theorem integral_natCast_mul_pow_exp_neg_poissonMeasure {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    ∫ x₁ : ℕ, (x₁ : ℝ) * (Real.exp (-γ)) ^ x₁ ∂poissonMeasure α.toNNReal =
      α * Real.exp (-γ) * (Real.exp α) ^ (Real.exp (-γ) - 1) := by
  rw [integral_natCast_mul_pow_poissonMeasure, Real.coe_toNNReal α hα.le, exp_rpow_eq]

/-- Cross moment (`eq: E(X1X2) exp`, `main.tex:268-271`):
`E[X₁ X₂] = α * (δ + β * (1 - ν * μ^(ν - 1)))`. -/
theorem integral_fst_mul_snd_expMeasure {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    ∫ p : ℕ × ℕ, (p.1 : ℝ) * (p.2 : ℝ) ∂expMeasure α β γ δ =
      α * (δ + β * (1 - Real.exp (-γ) * (Real.exp α) ^ (Real.exp (-γ) - 1))) := by
  rw [expMeasure_def, integral_fst_mul_snd_pseudoPoissonMeasure _ _ (memLp_expCondRateNN h)]
  simp_rw [coe_expCondRateNN_eq_affine_apply h]
  have heq : (fun x₁ : ℕ ↦ (x₁ : ℝ) * ((δ + β) - β * (Real.exp (-γ)) ^ x₁)) =
      fun x₁ : ℕ ↦ (δ + β) * (x₁ : ℝ) - β * ((x₁ : ℝ) * (Real.exp (-γ)) ^ x₁) := by
    funext x₁; ring
  rw [heq, integral_sub
    ((TauCeti.Probability.integrable_natCast_rpow_poissonMeasure α.toNNReal
      zero_le_one |>.congr (Filter.Eventually.of_forall fun _ ↦ Real.rpow_one _)).const_mul
      (δ + β))
    ((integrable_natCast_mul_pow_poissonMeasure α.toNNReal (Real.exp (-γ))).const_mul β),
    integral_const_mul, integral_const_mul, TauCeti.Probability.integral_natCast_poissonMeasure,
    Real.coe_toNNReal α h.alpha_pos.le,
    integral_natCast_mul_pow_exp_neg_poissonMeasure h.alpha_pos γ]
  ring

/-- Closed-form covariance (`eq: Cov(X1X2) exp`, `main.tex:283-285`):
`Cov(X₁, X₂) = α * β * (1 - ν) * μ^(ν - 1)`. -/
theorem covariance_expMeasure {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] =
      α * β * (1 - Real.exp (-γ)) * (Real.exp α) ^ (Real.exp (-γ) - 1) := by
  rw [covariance_eq_sub (memLp_fst_expMeasure α β γ δ) (memLp_snd_expMeasure h)]
  simp only [Pi.mul_apply]
  rw [integral_fst_mul_snd_expMeasure h, integral_fst_expMeasure h.alpha_pos,
    integral_snd_expMeasure h]
  ring

private lemma exp_cov_factor_pos {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    0 < α * (1 - Real.exp (-γ)) * (Real.exp α) ^ (Real.exp (-γ) - 1) := by
  obtain ⟨_, hν1⟩ := exp_nu_bounds h.gamma_pos
  rw [exp_rpow_eq]
  exact mul_pos (mul_pos h.alpha_pos (sub_pos.mpr hν1)) (Real.exp_pos _)

/-- Covariance is strictly positive if and only if `0 < β` (`main.tex:287`). -/
theorem covariance_expMeasure_pos_iff {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    0 < cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] ↔
      0 < β := by
  rw [covariance_expMeasure h]
  have h1 := exp_cov_factor_pos h
  have hmul : α * β * (1 - Real.exp (-γ)) * (Real.exp α) ^ (Real.exp (-γ) - 1) =
      β * (α * (1 - Real.exp (-γ)) * (Real.exp α) ^ (Real.exp (-γ) - 1)) := by ring
  rw [hmul, mul_pos_iff_of_pos_right h1]

/-- Covariance is strictly negative if and only if `β < 0` (`main.tex:287`). -/
theorem covariance_expMeasure_neg_iff {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] < 0 ↔
      β < 0 := by
  rw [covariance_expMeasure h]
  have h1 := exp_cov_factor_pos h
  have hmul : α * β * (1 - Real.exp (-γ)) * (Real.exp α) ^ (Real.exp (-γ) - 1) =
      β * (α * (1 - Real.exp (-γ)) * (Real.exp α) ^ (Real.exp (-γ) - 1)) := by ring
  rw [hmul]
  exact ⟨fun hlt ↦ by nlinarith, fun hlt ↦ mul_neg_of_neg_of_pos hlt h1⟩

/-- Closed-form Pearson correlation coefficient (`eq: rho exp`, `main.tex:290`). -/
noncomputable def expRho (α β γ δ : ℝ) : ℝ :=
  let μ := Real.exp α
  let ν := Real.exp (-γ)
  Real.sqrt α * β * (1 - ν) * μ ^ (ν - 1) /
    Real.sqrt (β ^ 2 * (μ ^ (ν ^ 2 - 1) - μ ^ (2 * ν - 2)) + β * (1 - μ ^ (ν - 1)) + δ)

/-- Definitional unfolding of `expRho`. -/
theorem expRho_def (α β γ δ : ℝ) :
    expRho α β γ δ =
      Real.sqrt α * β * (1 - Real.exp (-γ)) * (Real.exp α) ^ (Real.exp (-γ) - 1) /
        Real.sqrt (β ^ 2 * ((Real.exp α) ^ ((Real.exp (-γ)) ^ 2 - 1) -
          (Real.exp α) ^ (2 * Real.exp (-γ) - 2)) +
          β * (1 - (Real.exp α) ^ (Real.exp (-γ) - 1)) + δ) := by
  rfl

/-- Exact Pearson correlation formula (`eq: rho exp`, `main.tex:289-290`) on `expMeasure`. -/
theorem pearsonCorr_expMeasure {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
        (expMeasure α β γ δ) =
      expRho α β γ δ := by
  rw [pearsonCorr_def, covariance_expMeasure h, variance_fst_expMeasure h.alpha_pos,
    variance_snd_expMeasure h, expRho_def]
  set R := β ^ 2 * ((Real.exp α) ^ ((Real.exp (-γ)) ^ 2 - 1) -
    (Real.exp α) ^ (2 * Real.exp (-γ) - 2)) +
    β * (1 - (Real.exp α) ^ (Real.exp (-γ) - 1)) + δ
  have hR_pos : 0 < R := by
    have hmean := exp_mean_snd_pos h
    have hdiff := mul_pos (sq_pos_of_ne_zero h.beta_ne_zero)
      (exp_rpow_diff_pos h.alpha_pos h.gamma_pos)
    linarith
  have hV2_eq : β * (1 - (Real.exp α) ^ (Real.exp (-γ) - 1)) + δ +
      β ^ 2 * ((Real.exp α) ^ ((Real.exp (-γ)) ^ 2 - 1) -
        (Real.exp α) ^ (2 * Real.exp (-γ) - 2)) = R := by ring
  rw [hV2_eq]
  have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt h.alpha_pos.le
  have hsα_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr h.alpha_pos).ne'
  have hsR_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
  calc
    α * β * (1 - Real.exp (-γ)) * (Real.exp α) ^ (Real.exp (-γ) - 1) /
        (Real.sqrt α * Real.sqrt R)
      = (Real.sqrt α * Real.sqrt α) * β * (1 - Real.exp (-γ)) *
          (Real.exp α) ^ (Real.exp (-γ) - 1) / (Real.sqrt α * Real.sqrt R) := by rw [hsq]
    _ = Real.sqrt α * β * (1 - Real.exp (-γ)) *
          (Real.exp α) ^ (Real.exp (-γ) - 1) / Real.sqrt R := by field_simp

private lemma exp_sqrt_var_prod_pos {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    0 < Real.sqrt Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); expMeasure α β γ δ] *
      Real.sqrt Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] := by
  have hv1 : 0 < Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); expMeasure α β γ δ] := by
    rw [variance_fst_expMeasure h.alpha_pos]; exact h.alpha_pos
  have hv2 : 0 < Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] :=
    (integral_snd_expMeasure_pos h).trans (integral_snd_lt_variance_snd_expMeasure h)
  exact mul_pos (Real.sqrt_pos.mpr hv1) (Real.sqrt_pos.mpr hv2)

/-- Sign characterization of `expRho` for positive correlation (`main.tex:287`). -/
theorem pearsonCorr_expMeasure_pos_iff {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    0 < pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
        (expMeasure α β γ δ) ↔
      0 < β := by
  rw [pearsonCorr_def, div_pos_iff_of_pos_right (exp_sqrt_var_prod_pos h),
    covariance_expMeasure_pos_iff h]

/-- Sign characterization of `expRho` for negative correlation (`main.tex:287`). -/
theorem pearsonCorr_expMeasure_neg_iff {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
        (expMeasure α β γ δ) < 0 ↔
      β < 0 := by
  have hden := exp_sqrt_var_prod_pos h
  rw [pearsonCorr_def, div_eq_mul_inv, ← covariance_expMeasure_neg_iff h]
  have hinv : 0 < (Real.sqrt Var[fun p : ℕ × ℕ ↦ (p.1 : ℝ); expMeasure α β γ δ] *
      Real.sqrt Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ])⁻¹ := inv_pos.mpr hden
  exact ⟨fun hlt ↦ by nlinarith, fun hlt ↦ mul_neg_of_neg_of_pos hlt hinv⟩

/-! #### Lifted identities for arbitrary `(X₁, X₂)` satisfying `IsExpPseudoPoisson` -/

namespace IsExpPseudoPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {α β γ δ : ℝ}

private lemma measurable_natCast_fst : Measurable (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) :=
  measurable_from_nat.comp measurable_fst

private lemma measurable_natCast_snd : Measurable (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) :=
  measurable_from_nat.comp measurable_snd

private lemma map_integral_eq (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ)
    {f : ℕ × ℕ → ℝ} (hf : Measurable f) :
    ∫ ω, f (X₁ ω, X₂ ω) ∂P = ∫ p : ℕ × ℕ, f p ∂expMeasure α β γ δ := by
  rw [← hP.hasLaw_pair.map_eq, integral_map hP.hasLaw_pair.aemeasurable hf.aestronglyMeasurable]

private lemma map_variance_eq (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ)
    {f : ℕ × ℕ → ℝ} (hf : Measurable f) :
    Var[fun ω ↦ f (X₁ ω, X₂ ω); P] = Var[f; expMeasure α β γ δ] := by
  rw [← hP.hasLaw_pair.map_eq, variance_map hf.aemeasurable hP.hasLaw_pair.aemeasurable]; rfl

private lemma map_memLp (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ)
    {f : ℕ × ℕ → ℝ} (hf : MemLp f 2 (expMeasure α β γ δ)) :
    MemLp (fun ω ↦ f (X₁ ω, X₂ ω)) 2 P := by
  rw [← hP.hasLaw_pair.map_eq] at hf
  exact (memLp_map_measure_iff hf.aestronglyMeasurable hP.hasLaw_pair.aemeasurable).mp hf

private lemma covariance_eq (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ) :
    cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); P] =
      cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] := by
  rw [← hP.hasLaw_pair.map_eq, covariance_map measurable_natCast_fst.aestronglyMeasurable
    measurable_natCast_snd.aestronglyMeasurable hP.hasLaw_pair.aemeasurable]; rfl

private lemma pearsonCorr_eq (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ) :
    pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P =
      pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
        (expMeasure α β γ δ) := by
  rw [pearsonCorr_def, hP.covariance_eq, hP.map_variance_eq measurable_natCast_fst,
    hP.map_variance_eq measurable_natCast_snd, ← pearsonCorr_def]

/-- `X₁` belongs to `L²(P)` for any `IsExpPseudoPoisson` pair. -/
theorem memLp_fst (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ) :
    MemLp (fun ω ↦ (X₁ ω : ℝ)) 2 P :=
  hP.map_memLp (memLp_fst_expMeasure α β γ δ)

/-- `X₂` belongs to `L²(P)` for any `IsExpPseudoPoisson` pair under `IsExpParams`. -/
theorem memLp_snd (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ) (h : IsExpParams α β γ δ) :
    MemLp (fun ω ↦ (X₂ ω : ℝ)) 2 P :=
  hP.map_memLp (memLp_snd_expMeasure h)

/-- Lifted first marginal mean: `E[X₁] = α`. -/
theorem integral_fst (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ) (hα : 0 < α) :
    ∫ ω, (X₁ ω : ℝ) ∂P = α := by
  rw [hP.map_integral_eq measurable_natCast_fst]; exact integral_fst_expMeasure hα β γ δ

/-- Lifted first marginal variance: `Var(X₁) = α`. -/
theorem variance_fst (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ) (hα : 0 < α) :
    Var[fun ω ↦ (X₁ ω : ℝ); P] = α := by
  rw [hP.map_variance_eq measurable_natCast_fst]; exact variance_fst_expMeasure hα β γ δ

/-- Lifted second marginal mean (`eq: E(X2) exp`): `E[X₂] = δ + β * (1 - μ^(ν - 1))`. -/
theorem integral_snd (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ) (h : IsExpParams α β γ δ) :
    ∫ ω, (X₂ ω : ℝ) ∂P = δ + β * (1 - (Real.exp α) ^ (Real.exp (-γ) - 1)) := by
  rw [hP.map_integral_eq measurable_natCast_snd]; exact integral_snd_expMeasure h

/-- Lifted positivity of `E[X₂]`. -/
theorem integral_snd_pos (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ) (h : IsExpParams α β γ δ) :
    0 < ∫ ω, (X₂ ω : ℝ) ∂P := by
  rw [hP.map_integral_eq measurable_natCast_snd]; exact integral_snd_expMeasure_pos h

/-- Lifted second marginal variance (`eq: Var(X2)`). -/
theorem variance_snd (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ) (h : IsExpParams α β γ δ) :
    Var[fun ω ↦ (X₂ ω : ℝ); P] =
      β * (1 - (Real.exp α) ^ (Real.exp (-γ) - 1)) + δ +
        β ^ 2 * ((Real.exp α) ^ ((Real.exp (-γ)) ^ 2 - 1) -
          (Real.exp α) ^ (2 * Real.exp (-γ) - 2)) := by
  rw [hP.map_variance_eq measurable_natCast_snd]; exact variance_snd_expMeasure h

/-- Lifted strict overdispersion: `E[X₂] < Var(X₂)`. -/
theorem integral_snd_lt_variance_snd (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ)
    (h : IsExpParams α β γ δ) :
    (∫ ω, (X₂ ω : ℝ) ∂P) < Var[fun ω ↦ (X₂ ω : ℝ); P] := by
  rw [hP.map_integral_eq measurable_natCast_snd, hP.map_variance_eq measurable_natCast_snd]
  exact integral_snd_lt_variance_snd_expMeasure h

/-- Lifted cross moment (`eq: E(X1X2) exp`). -/
theorem integral_fst_mul_snd (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ)
    (h : IsExpParams α β γ δ) :
    ∫ ω, (X₁ ω : ℝ) * (X₂ ω : ℝ) ∂P =
      α * (δ + β * (1 - Real.exp (-γ) * (Real.exp α) ^ (Real.exp (-γ) - 1))) := by
  rw [hP.map_integral_eq (f := fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ)) (by fun_prop)]
  exact integral_fst_mul_snd_expMeasure h

/-- Lifted closed-form covariance (`eq: Cov(X1X2) exp`). -/
theorem covariance (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ) (h : IsExpParams α β γ δ) :
    cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); P] =
      α * β * (1 - Real.exp (-γ)) * (Real.exp α) ^ (Real.exp (-γ) - 1) := by
  rw [hP.covariance_eq]; exact covariance_expMeasure h

/-- Lifted positive-covariance sign equivalence (`main.tex:287`). -/
theorem covariance_pos_iff (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ)
    (h : IsExpParams α β γ δ) :
    0 < cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); P] ↔ 0 < β := by
  rw [hP.covariance_eq]; exact covariance_expMeasure_pos_iff h

/-- Lifted negative-covariance sign equivalence (`main.tex:287`). -/
theorem covariance_neg_iff (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ)
    (h : IsExpParams α β γ δ) :
    cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); P] < 0 ↔ β < 0 := by
  rw [hP.covariance_eq]; exact covariance_expMeasure_neg_iff h

/-- Lifted Pearson correlation formula (`eq: rho exp`). -/
theorem pearsonCorr (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ) (h : IsExpParams α β γ δ) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P =
      expRho α β γ δ := by
  rw [hP.pearsonCorr_eq]; exact pearsonCorr_expMeasure h

/-- Lifted positive-correlation sign equivalence (`main.tex:287`). -/
theorem pearsonCorr_pos_iff (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ)
    (h : IsExpParams α β γ δ) :
    0 < ProbabilityTheory.pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P ↔ 0 < β := by
  rw [hP.pearsonCorr_eq]; exact pearsonCorr_expMeasure_pos_iff h

/-- Lifted negative-correlation sign equivalence (`main.tex:287`). -/
theorem pearsonCorr_neg_iff (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ)
    (h : IsExpParams α β γ δ) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P < 0 ↔ β < 0 := by
  rw [hP.pearsonCorr_eq]; exact pearsonCorr_expMeasure_neg_iff h

end IsExpPseudoPoisson

/-- Concrete Table 1 non-vacuity witness (`α = 5, β = -20, γ = 1 / 2, δ = 25`): satisfies
`IsExpParams`, strictly positive conditional rates everywhere, strict overdispersion, and
strictly negative covariance and Pearson correlation. -/
theorem exp_table1_nonvacuity_witness :
    IsExpParams 5 (-20) (1 / 2) 25 ∧
      (∀ x₁ : ℕ, 0 < expCondRate (-20) (1 / 2) 25 x₁) ∧
      0 < (∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure 5 (-20) (1 / 2) 25) ∧
      (∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure 5 (-20) (1 / 2) 25) <
        Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure 5 (-20) (1 / 2) 25] ∧
      cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
          expMeasure 5 (-20) (1 / 2) 25] < 0 ∧
      pearsonCorr (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
          (expMeasure 5 (-20) (1 / 2) 25) < 0 := by
  have hparams : IsExpParams 5 (-20) (1 / 2) 25 := by rw [isExpParams_iff]; norm_num
  have hrate : ∀ x₁ : ℕ, 0 < expCondRate (-20) (1 / 2) 25 x₁ := by
    intro x₁
    rcases Nat.eq_zero_or_pos x₁ with rfl | hx₁
    · rw [expCondRate_zero]; norm_num
    · exact hparams.expCondRate_pos hx₁
  refine ⟨hparams, hrate, integral_snd_expMeasure_pos hparams,
    integral_snd_lt_variance_snd_expMeasure hparams,
    (covariance_expMeasure_neg_iff hparams).mpr (by norm_num),
    (pearsonCorr_expMeasure_neg_iff hparams).mpr (by norm_num)⟩

/-! ### Moment ratio for method-of-moments estimation -/

/-- Moment-ratio function `α² (ν - 1)² / (exp (α (ν - 1)²) - 1)` governing the implicit MME
equation for `ν` (`eq: nu exp`, `main.tex:310`). -/
noncomputable def expMomentRatio (α ν : ℝ) : ℝ :=
  α ^ 2 * (ν - 1) ^ 2 / (Real.exp (α * (ν - 1) ^ 2) - 1)

/-- Definitional unfolding of `expMomentRatio`. -/
theorem expMomentRatio_def (α ν : ℝ) :
    expMomentRatio α ν = α ^ 2 * (ν - 1) ^ 2 / (Real.exp (α * (ν - 1) ^ 2) - 1) := by rfl

/-- Strict positivity of `expMomentRatio` for `0 < α` and `ν ≠ 1`. -/
theorem expMomentRatio_pos {α ν : ℝ} (hα : 0 < α) (hν : ν ≠ 1) : 0 < expMomentRatio α ν := by
  rw [expMomentRatio_def]
  have hsq : 0 < (ν - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hν)
  exact div_pos (mul_pos (sq_pos_of_pos hα) hsq)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα hsq)))

/-- Exact moment-ratio identity (`main.tex:308-310`):
`Cov(X₁, X₂)² / (Var(X₂) - E[X₂]) = expMomentRatio α (exp (-γ))`. -/
theorem exp_moment_ratio_eq {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] ^ 2 /
        (Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] -
          ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure α β γ δ) =
      expMomentRatio α (Real.exp (-γ)) := by
  rw [covariance_expMeasure h, variance_snd_expMeasure h, integral_snd_expMeasure h,
    expMomentRatio_def]
  set ν := Real.exp (-γ)
  obtain ⟨_, hν1⟩ := exp_nu_bounds h.gamma_pos
  have hsub_ne : Real.exp (α * (ν - 1) ^ 2) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos h.alpha_pos
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hν1.ne))))).ne'
  rw [exp_rpow_eq, exp_rpow_eq, exp_rpow_eq]
  have hfactor : Real.exp (α * (ν ^ 2 - 1)) =
      Real.exp (α * (2 * ν - 2)) * Real.exp (α * (ν - 1) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsq_exp : Real.exp (α * (ν - 1)) ^ 2 = Real.exp (α * (2 * ν - 2)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hnum : (α * β * (1 - ν) * Real.exp (α * (ν - 1))) ^ 2 =
      β ^ 2 * Real.exp (α * (2 * ν - 2)) * (α ^ 2 * (ν - 1) ^ 2) := by
    calc (α * β * (1 - ν) * Real.exp (α * (ν - 1))) ^ 2
        = β ^ 2 * Real.exp (α * (ν - 1)) ^ 2 * (α ^ 2 * (ν - 1) ^ 2) := by ring
      _ = β ^ 2 * Real.exp (α * (2 * ν - 2)) * (α ^ 2 * (ν - 1) ^ 2) := by rw [hsq_exp]
  have hden : β * (1 - Real.exp (α * (ν - 1))) + δ +
      β ^ 2 * (Real.exp (α * (ν ^ 2 - 1)) - Real.exp (α * (2 * ν - 2))) -
      (δ + β * (1 - Real.exp (α * (ν - 1)))) =
      β ^ 2 * Real.exp (α * (2 * ν - 2)) * (Real.exp (α * (ν - 1) ^ 2) - 1) := by
    rw [hfactor]; ring
  rw [hnum, hden]
  have hβ : β ≠ 0 := h.beta_ne_zero
  have hexp_ne : Real.exp (α * (2 * ν - 2)) ≠ 0 := Real.exp_ne_zero _
  field_simp

/-- Lifted moment-ratio identity for general `(X₁, X₂)` satisfying `IsExpPseudoPoisson`. -/
theorem IsExpPseudoPoisson.moment_ratio_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℕ} {α β γ δ : ℝ} (hP : IsExpPseudoPoisson P X₁ X₂ α β γ δ)
    (h : IsExpParams α β γ δ) :
    cov[fun ω ↦ (X₁ ω : ℝ), fun ω ↦ (X₂ ω : ℝ); P] ^ 2 /
        (Var[fun ω ↦ (X₂ ω : ℝ); P] - ∫ ω, (X₂ ω : ℝ) ∂P) =
      expMomentRatio α (Real.exp (-γ)) := by
  rw [hP.covariance_eq, hP.map_variance_eq measurable_natCast_snd,
    hP.map_integral_eq measurable_natCast_snd]
  exact exp_moment_ratio_eq h

end Papers.arxiv_2511_14741
