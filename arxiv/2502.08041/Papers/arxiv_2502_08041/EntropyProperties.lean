module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Franco, Gerardo Febres, Nelson
   Fernández, Carlos Gershenson, "The Art of Misclassification: Too Many Classes, Not Enough
   Points", arXiv:2502.08041 (v1), https://arxiv.org/abs/2502.08041v1, DOI:
   https://doi.org/10.1140/epjds/s13688-025-00565-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08041.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Entropy Identities, Classificability Bounds, and Worked Examples

Analytical properties of the local entropy, invariant reference density, population and empirical
classificability limits, $k$-nearest neighbor local estimators, worked two-class linear example,
and discrete model-space resolution bounds from *The Art of Misclassification: Too Many Classes,
Not Enough Points* (`arXiv:2502.08041v1`).

## Main declarations

- `Papers.arxiv_2502_08041.pointwiseLocalEntropy_constInvariantDensity`: closed-form identity
  $\mathcal{H}(p, \rho_{\mathrm{const}}(p)) = 1 - \max_\alpha p(\alpha)$ (Section 4).
- `Papers.arxiv_2502_08041.normClassificabilityLimit_eq_integral_sup`: representation of
  $\mathscr{C}_\Pi^{\mathrm{norm}}$ as expected maximum posterior probability (Sections 3–4).
- `Papers.arxiv_2502_08041.classificabilityLimit_eq_one_of_zero_kl`,
  `Papers.arxiv_2502_08041.pointwiseLocalEntropy_constInvariantDensity_pure`,
  `Papers.arxiv_2502_08041.classificabilityLimit_uniform_eq_inv_card`,
  `Papers.arxiv_2502_08041.normClassificabilityLimit_uniform_eq_inv_card`: extreme boundary
  values $\mathscr{C}_\Pi = 1$ and $\mathscr{C}_\Pi = 1 / |\Gamma|$ (Section 3).
- `Papers.arxiv_2502_08041.integral_extendClassDensity`,
  `Papers.arxiv_2502_08041.integral_extendClassDensity_of_integral_one`: Fubini total-integral
  preservation for product-space class density extensions (Section 3).
- `Papers.arxiv_2502_08041.sum_mul_le_sup_mul`: pointwise Bayes posterior optimality
  (Section 3).
- `Papers.arxiv_2502_08041.empLocalEntropy_eq_one_sub_sup`,
  `Papers.arxiv_2502_08041.empClassificability_mem_Icc`,
  `Papers.arxiv_2502_08041.empLocalEntropyKNN_eq_one_sub_sup_of_card`,
  `Papers.arxiv_2502_08041.empClassificabilityKNN_mem_Icc_of_card`: simplified entropy formulas
  and $[1/|\Gamma|, 1]$ bounds for threshold-ball and $k$-NN classificability estimators
  (Sections 4–5).
- `Papers.arxiv_2502_08041.continuous_constInvariantDensity`,
  `Papers.arxiv_2502_08041.continuous_one_sub_sup`,
  `Papers.arxiv_2502_08041.continuousOn_pointwiseLocalEntropy_constInvariantDensity`: continuity
  of the invariant density and maximum-posterior entropy on the probability simplex (Section 4).
- `Papers.arxiv_2502_08041.linearDensity`,
  `Papers.arxiv_2502_08041.normClassificabilityLimit_linearDensity`: worked two-class linear
  example on $[0, 1]$ with $\mathscr{C}_\Pi^{\mathrm{norm}} = 3/4$ (Section 2).
- `Papers.arxiv_2502_08041.modelSpaceSize_mono`,
  `Papers.arxiv_2502_08041.pow_le_modelSpaceSize`: monotonicity and exponential growth of
  discrete model-space resolution cardinality (Section 6).

## Source correspondence

- Section 2 (`sec2`, `fig:why_example`): two-class linear density example with limit $3/4$.
- Section 3 (`sec3`, `def:classificability`, `eq:classificability`): product extension integral,
  Bayes optimality, and boundary values $1$ and $1/|\Gamma|$.
- Section 4 (`sec4`, `eq:constant_density`): simplified local entropy $1 - \max_\alpha p(\alpha)$,
  continuity, and empirical classificability bounds.
- Section 5 (`sec5`): $k$-NN local entropy identity and empirical classificability bounds.
- Section 6 (`sec6`, `eq:spacesize`): model-space cardinality growth $m^D \le \prod_{d=1}^D r_d$.

## Formalization Notes

- None in this module; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2502_08041

open MeasureTheory Finset

public section

/-! ### Section 4: Constant-Density Local Entropy Identity -/

private lemma inf'_exp_one_sub_eq {Γ : Type*} [Fintype Γ] [Nonempty Γ] (p : Γ → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun β ↦ Real.exp (1 - p β)) =
      Real.exp (1 - Finset.univ.sup' Finset.univ_nonempty p) := by
  apply le_antisymm
  · obtain ⟨β₀, _, hβ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
    rw [hβ₀]
    exact Finset.inf'_le _ (Finset.mem_univ β₀)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun β _ ↦ Real.exp_le_exp.mpr ?_
    linarith [Finset.le_sup' p (Finset.mem_univ β)]

/-- Under the constant-distribution invariant density
$\rho(\alpha) = p(\alpha) \min_{\beta \in \Gamma} e^{1 - p(\beta)}$, the pointwise local
entropy simplifies to $\mathcal{H}(p, \rho) = 1 - \max_{\alpha \in \Gamma} p(\alpha)$. -/
theorem pointwiseLocalEntropy_constInvariantDensity {Γ : Type*} [Fintype Γ] [Nonempty Γ]
    {p : Γ → ℝ} (hp₀ : ∀ α, 0 ≤ p α) (hp₁ : ∑ α, p α = 1) :
    pointwiseLocalEntropy p (constInvariantDensity p) =
      1 - Finset.univ.sup' Finset.univ_nonempty p := by
  let _ := hp₀
  rw [pointwiseLocalEntropy_def, InformationTheory.discreteKLDiv_eq_sum]
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  have hterm : ∀ α : Γ,
      p α * Real.log (p α / constInvariantDensity p α) = p α * -(1 - M) := fun α ↦ by
    rw [constInvariantDensity_apply, inf'_exp_one_sub_eq]
    by_cases hpα : p α = 0
    · simp [hpα]
    · rw [div_mul_cancel_left₀ hpα _, Real.log_inv, Real.log_exp]
  simp_rw [hterm, ← Finset.sum_mul, hp₁, one_mul]
  ring

/-! ### Section 3: Normalized Classificability Limit and Boundary Values -/

/-- The normalized classificability limit equals the expected maximum posterior class
probability $\int_\Omega \max_{\alpha \in \Gamma} p(\bar{x}, \alpha)\, f(\bar{x})\, d\mu(\bar{x})$.
-/
theorem normClassificabilityLimit_eq_integral_sup {Ω Γ : Type*} [MeasurableSpace Ω]
    [Fintype Γ] [Nonempty Γ] (μ : Measure Ω) (f : Ω → ℝ) (p : Ω → Γ → ℝ)
    (hp : ∀ x, (∀ α, 0 ≤ p x α) ∧ ∑ α, p x α = 1)
    (hf_int : Integrable f μ)
    (hsup_int : Integrable (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (p x) * f x) μ)
    (hf_one : ∫ x, f x ∂μ = 1) :
    normClassificabilityLimit μ f p =
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (p x) * f x ∂μ := by
  rw [normClassificabilityLimit_def]
  have hcongr : (fun x ↦ pointwiseLocalEntropy (p x) (constInvariantDensity (p x)) * f x) =
      fun x ↦ f x - Finset.univ.sup' Finset.univ_nonempty (p x) * f x := by
    ext x
    rw [pointwiseLocalEntropy_constInvariantDensity (hp x).1 (hp x).2]
    ring
  rw [hcongr, integral_sub hf_int hsup_int, hf_one]
  ring

/-- When $D_{\mathrm{KL}}(p(\bar{x}, \cdot) \Vert \rho(\bar{x}, \cdot)) = 0$ $\mu$-almost
everywhere, the theoretical classificability limit attains its upper bound $\mathscr{C}_\Pi = 1$.
-/
theorem classificabilityLimit_eq_one_of_zero_kl {Ω Γ : Type*} [MeasurableSpace Ω]
    [Fintype Γ] (μ : Measure Ω) (p ρ : Ω → Γ → ℝ)
    (hkl : ∀ᵐ x ∂μ, InformationTheory.discreteKLDiv (p x) (ρ x) = 0) :
    classificabilityLimit μ p ρ = 1 := by
  rw [classificabilityLimit_def, integral_eq_zero_of_ae hkl, mul_zero, sub_zero]

/-- For a deterministic (one-hot) probability vector with $p(\alpha_0) = 1$, the constant-density
local entropy vanishes. -/
theorem pointwiseLocalEntropy_constInvariantDensity_pure {Γ : Type*} [Fintype Γ] [Nonempty Γ]
    {p : Γ → ℝ} (α₀ : Γ) (hp₀ : p α₀ = 1) (hp_other : ∀ α ≠ α₀, p α = 0) :
    pointwiseLocalEntropy p (constInvariantDensity p) = 0 := by
  have hnonneg : ∀ α, 0 ≤ p α := fun α ↦ by
    by_cases hα : α = α₀
    · subst hα; linarith
    · linarith [hp_other α hα]
  have hsum : ∑ α, p α = 1 := by
    rw [Finset.sum_eq_single α₀ (fun α _ hα ↦ hp_other α hα)
      (fun h ↦ (h (Finset.mem_univ α₀)).elim), hp₀]
  have hsup : Finset.univ.sup' Finset.univ_nonempty p = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty p fun α _ ↦ ?_
      by_cases hα : α = α₀
      · subst hα; exact le_of_eq hp₀
      · linarith [hp_other α hα]
    · exact hp₀ ▸ Finset.le_sup' p (Finset.mem_univ α₀)
  rw [pointwiseLocalEntropy_constInvariantDensity hnonneg hsum, hsup, sub_self]

/-- For uniform class probabilities $p(\bar{x}, \alpha) = 1/|\Gamma|$ and invariant density
$\rho(\bar{x}, \alpha) = e^{-1}/|\Gamma|$ under a probability measure $\mu$, the theoretical
classificability limit equals the random-guessing floor $\mathscr{C}_\Pi = 1 / |\Gamma|$. -/
theorem classificabilityLimit_uniform_eq_inv_card {Ω Γ : Type*} [MeasurableSpace Ω]
    [Fintype Γ] [Nonempty Γ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p ρ : Ω → Γ → ℝ)
    (hp : ∀ x α, p x α = 1 / (Fintype.card Γ : ℝ))
    (hρ : ∀ x α, ρ x α = (1 / (Fintype.card Γ : ℝ)) * Real.exp (-1)) :
    classificabilityLimit μ p ρ = 1 / (Fintype.card Γ : ℝ) := by
  have hK_pos : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK_ne : (Fintype.card Γ : ℝ) ≠ 0 := hK_pos.ne'
  have hinv_ne : (1 / (Fintype.card Γ : ℝ)) ≠ 0 := one_div_ne_zero hK_ne
  have hkl : ∀ x : Ω, InformationTheory.discreteKLDiv (p x) (ρ x) = 1 := fun x ↦ by
    rw [InformationTheory.discreteKLDiv_eq_sum]
    have hterm : ∀ α : Γ, p x α * Real.log (p x α / ρ x α) = 1 / (Fintype.card Γ : ℝ) :=
      fun α ↦ by
        rw [hp x α, hρ x α, div_mul_cancel_left₀ hinv_ne _, Real.log_inv, Real.log_exp]
        ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hK_ne]
  rw [classificabilityLimit_def]
  simp_rw [hkl]
  rw [integral_const, probReal_univ, one_smul]
  field_simp
  ring

/-- For uniform class probabilities $p(\bar{x}, \alpha) = 1/|\Gamma|$, the normalized
classificability limit equals $1 / |\Gamma|$. -/
theorem normClassificabilityLimit_uniform_eq_inv_card {Ω Γ : Type*} [MeasurableSpace Ω]
    [Fintype Γ] [Nonempty Γ] (μ : Measure Ω) (f : Ω → ℝ) (p : Ω → Γ → ℝ)
    (hp : ∀ x α, p x α = 1 / (Fintype.card Γ : ℝ))
    (hf_int : Integrable f μ) (hf_one : ∫ x, f x ∂μ = 1) :
    normClassificabilityLimit μ f p = 1 / (Fintype.card Γ : ℝ) := by
  have hK_pos : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK_ne : (Fintype.card Γ : ℝ) ≠ 0 := hK_pos.ne'
  have hp_simp : ∀ x, (∀ α, 0 ≤ p x α) ∧ ∑ α, p x α = 1 := fun x ↦ by
    refine ⟨fun α ↦ ?_, ?_⟩
    · rw [hp x α]; positivity
    · simp_rw [hp x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hK_ne]
  have hsup : ∀ x, Finset.univ.sup' Finset.univ_nonempty (p x) = 1 / (Fintype.card Γ : ℝ) :=
    fun x ↦ by
      apply le_antisymm
      · exact Finset.sup'_le Finset.univ_nonempty (p x) fun α _ ↦ le_of_eq (hp x α)
      · obtain ⟨α₀⟩ := ‹Nonempty Γ›
        exact (hp x α₀) ▸ Finset.le_sup' (p x) (Finset.mem_univ α₀)
  have hsup_int : Integrable (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (p x) * f x) μ := by
    simp_rw [hsup]
    exact hf_int.const_mul _
  rw [normClassificabilityLimit_eq_integral_sup μ f p hp_simp hf_int hsup_int hf_one]
  simp_rw [hsup]
  rw [integral_const_mul, hf_one, mul_one]

/-! ### Section 3: Product-Space Density Extension and Bayes-Optimal Rule -/

/-- Extending a class density $f$ by an independent auxiliary density $g$ on a product space
multiplies their total integrals: $\int f^*(x, y)\,d(\mu_1 \times \mu_2) =
\left(\int f\,d\mu_1\right)\left(\int g\,d\mu_2\right)$. -/
theorem integral_extendClassDensity {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SFinite μ₁] [SFinite μ₂]
    (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    ∫ z, extendClassDensity f g z ∂(μ₁.prod μ₂) = (∫ x, f x ∂μ₁) * (∫ y, g y ∂μ₂) := by
  simp_rw [extendClassDensity_apply]
  exact integral_prod_mul f g

/-- If the auxiliary factor $g$ has unit integral $\int g\,d\mu_2 = 1$, the product-space
extension preserves the total integral of $f$. -/
theorem integral_extendClassDensity_of_integral_one {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SFinite μ₁] [SFinite μ₂]
    (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) (hg : ∫ y, g y ∂μ₂ = 1) :
    ∫ z, extendClassDensity f g z ∂(μ₁.prod μ₂) = ∫ x, f x ∂μ₁ := by
  rw [integral_extendClassDensity, hg, mul_one]

/-- Pointwise Bayes optimality: at any $\bar{x}$ with $f(\bar{x}) \ge 0$, every classifier $h$
satisfies $p(\bar{x}, h(\bar{x})) f(\bar{x}) \le \max_{\alpha \in \Gamma} p(\bar{x}, \alpha)
f(\bar{x})$. -/
theorem sum_mul_le_sup_mul {Ω Γ : Type*} [Fintype Γ] [Nonempty Γ]
    (p : Ω → Γ → ℝ) (f : Ω → ℝ) (h : Ω → Γ) (x : Ω)
    (hp : ∀ α, 0 ≤ p x α) (hf : 0 ≤ f x) :
    p x (h x) * f x ≤ Finset.univ.sup' Finset.univ_nonempty (p x) * f x := by
  let _ := hp
  exact mul_le_mul_of_nonneg_right (Finset.le_sup' (p x) (Finset.mem_univ (h x))) hf

/-- Pointwise Bayes-optimal classifier $h^*(\bar{x}) \in \arg\max_{\alpha \in \Gamma} p(\bar{x},
\alpha)$ maximizing posterior class probability at every observation $\bar{x}$. -/
noncomputable def bayesOptimalClassifier {Ω Γ : Type*} [Fintype Γ] [Nonempty Γ]
    (p : Ω → Γ → ℝ) (x : Ω) : Γ :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (p x)).choose

/-- `bayesOptimalClassifier p x` attains the maximum posterior probability
$\max_{\alpha \in \Gamma} p(\bar{x}, \alpha)$ at every point $\bar{x}$. -/
theorem bayesOptimalClassifier_spec {Ω Γ : Type*} [Fintype Γ] [Nonempty Γ]
    (p : Ω → Γ → ℝ) (x : Ω) :
    p x (bayesOptimalClassifier p x) = Finset.univ.sup' Finset.univ_nonempty (p x) :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (p x)).choose_spec.2.symm

/-- Population expected classification accuracy
$\mathcal{A}_\Pi(h) = \int_\Omega p(\bar{x}, h(\bar{x})) f(\bar{x})\,d\mu(\bar{x})$ of a
classifier $h : \Omega \to \Gamma$ under posterior probabilities $p$ and mixture density $f$. -/
noncomputable def expectedPosteriorAccuracy {Ω Γ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (p : Ω → Γ → ℝ) (h : Ω → Γ) : ℝ :=
  ∫ x, p x (h x) * f x ∂μ

/-- Population accuracy upper bound (Section 3, Definition 3–4): no classifier
$h : \Omega \to \Gamma$ can exceed the normalized classificability limit
$\mathscr{C}_\Pi^{\mathrm{norm}}$. -/
theorem expectedPosteriorAccuracy_le_normClassificabilityLimit {Ω Γ : Type*} [MeasurableSpace Ω]
    [Fintype Γ] [Nonempty Γ] (μ : Measure Ω) (f : Ω → ℝ) (p : Ω → Γ → ℝ) (h : Ω → Γ)
    (hp : ∀ x, (∀ α, 0 ≤ p x α) ∧ ∑ α, p x α = 1)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ)
    (hh_int : Integrable (fun x ↦ p x (h x) * f x) μ)
    (hsup_int : Integrable (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (p x) * f x) μ)
    (hf_one : ∫ x, f x ∂μ = 1) :
    expectedPosteriorAccuracy μ f p h ≤ normClassificabilityLimit μ f p := by
  rw [expectedPosteriorAccuracy,
    normClassificabilityLimit_eq_integral_sup μ f p hp hf_int hsup_int hf_one]
  exact integral_mono hh_int hsup_int fun x ↦
    sum_mul_le_sup_mul p f h x (hp x).1 (hf_nonneg x)

/-- Attainment of the classificability limit (Section 3–4): the Bayes-optimal classifier
$h^*(\bar{x}) = \arg\max_\alpha p(\bar{x}, \alpha)$ achieves expected accuracy equal to
$\mathscr{C}_\Pi^{\mathrm{norm}}$. -/
theorem expectedPosteriorAccuracy_bayesOptimalClassifier_eq {Ω Γ : Type*} [MeasurableSpace Ω]
    [Fintype Γ] [Nonempty Γ] (μ : Measure Ω) (f : Ω → ℝ) (p : Ω → Γ → ℝ)
    (hp : ∀ x, (∀ α, 0 ≤ p x α) ∧ ∑ α, p x α = 1)
    (hf_int : Integrable f μ)
    (hsup_int : Integrable (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (p x) * f x) μ)
    (hf_one : ∫ x, f x ∂μ = 1) :
    expectedPosteriorAccuracy μ f p (bayesOptimalClassifier p) =
      normClassificabilityLimit μ f p := by
  rw [expectedPosteriorAccuracy,
    normClassificabilityLimit_eq_integral_sup μ f p hp hf_int hsup_int hf_one]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [bayesOptimalClassifier_spec p x]

/-! ### Section 4: Threshold-Ball Empirical Estimators -/

/-- Threshold-ball empirical class probabilities are nonnegative. -/
theorem empRelProb_nonneg {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) (α : Γ) :
    0 ≤ empRelProb D x θ α := by
  classical
  rw [empRelProb_eq_sum]
  positivity

/-- Whenever the threshold ball $\mathcal{B}(\bar{x}, \theta)$ is nonempty, the empirical local
class probabilities sum to $1$. -/
theorem sum_empRelProb_eq_one {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) (hne : (thresholdBall D x θ).Nonempty) :
    ∑ α : Γ, empRelProb D x θ α = 1 := by
  classical
  simp_rw [empRelProb_eq_sum, ← Finset.sum_div]
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne))]
  norm_cast
  rw [Finset.sum_comm]
  have h1 : ∀ j ∈ thresholdBall D x θ,
      (∑ α : Γ, if D.label j = α then (1 : ℕ) else 0) = 1 := fun j _ ↦ by simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, one_mul]

/-- Whenever $\mathcal{B}(\bar{x}, \theta)$ is nonempty, the empirical local entropy equals
$1 - \max_{\alpha \in \Gamma} \hat{p}(\bar{x}, \alpha)$. -/
theorem empLocalEntropy_eq_one_sub_sup {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ]
    [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ)
    (hne : (thresholdBall D x θ).Nonempty) :
    empLocalEntropy D x θ = 1 - Finset.univ.sup' Finset.univ_nonempty (empRelProb D x θ) := by
  rw [empLocalEntropy_def]
  have hρ : empInvariantDensity D x θ = constInvariantDensity (empRelProb D x θ) := by
    ext α
    rw [empInvariantDensity_def]
  rw [hρ]
  exact pointwiseLocalEntropy_constInvariantDensity (empRelProb_nonneg D x θ)
    (sum_empRelProb_eq_one D x θ hne)

/-- Whenever $\mathcal{B}(\bar{x}, \theta)$ is nonempty, empirical local entropy is nonnegative.
-/
theorem empLocalEntropy_nonneg {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ] [Nonempty Γ]
    {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ)
    (hne : (thresholdBall D x θ).Nonempty) :
    0 ≤ empLocalEntropy D x θ := by
  rw [empLocalEntropy_eq_one_sub_sup D x θ hne]
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (empRelProb D x θ) ≤ 1 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦ ?_
    calc empRelProb D x θ α ≤ ∑ β : Γ, empRelProb D x θ β :=
          Finset.single_le_sum (fun β _ ↦ empRelProb_nonneg D x θ β) (Finset.mem_univ α)
      _ = 1 := sum_empRelProb_eq_one D x θ hne
  linarith

/-- Whenever $\mathcal{B}(\bar{x}, \theta)$ is nonempty, empirical local entropy is bounded above
by $1 - 1 / |\Gamma|$. -/
theorem empLocalEntropy_le_one_sub_inv_card {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ]
    [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ)
    (hne : (thresholdBall D x θ).Nonempty) :
    empLocalEntropy D x θ ≤ 1 - 1 / (Fintype.card Γ : ℝ) := by
  rw [empLocalEntropy_eq_one_sub_sup D x θ hne]
  have hK_pos : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le : (1 : ℝ) ≤
      (Fintype.card Γ : ℝ) * Finset.univ.sup' Finset.univ_nonempty (empRelProb D x θ) := by
    calc (1 : ℝ) = ∑ α : Γ, empRelProb D x θ α := (sum_empRelProb_eq_one D x θ hne).symm
      _ ≤ ∑ _α : Γ, Finset.univ.sup' Finset.univ_nonempty (empRelProb D x θ) :=
          Finset.sum_le_sum fun α _ ↦ Finset.le_sup' _ (Finset.mem_univ α)
      _ = (Fintype.card Γ : ℝ) * Finset.univ.sup' Finset.univ_nonempty (empRelProb D x θ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hinv_le : 1 / (Fintype.card Γ : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty (empRelProb D x θ) := by
    rw [div_le_iff₀ hK_pos, mul_comm]
    exact hsum_le
  linarith

/-- For any nonempty dataset ($n > 0$) and positive threshold $\theta > 0$, the empirical
classificability estimator lies in $[1 / |\Gamma|, 1]$. -/
theorem empClassificability_mem_Icc {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ]
    [Nonempty Γ] {n : ℕ} (hn : 0 < n) (D : LabeledDataset Ω Γ n) {θ : ℝ} (hθ : 0 < θ) :
    1 / (Fintype.card Γ : ℝ) ≤ empClassificability D θ ∧ empClassificability D θ ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hne : ∀ i : Fin n, (thresholdBall D (D.point i) θ).Nonempty := fun i ↦
    ⟨i, (mem_thresholdBall_iff D (D.point i) θ i).mpr (by simp [hθ])⟩
  have hsum_nn : 0 ≤ ∑ i : Fin n, empLocalEntropy D (D.point i) θ :=
    Finset.sum_nonneg fun i _ ↦ empLocalEntropy_nonneg D (D.point i) θ (hne i)
  have hsum_le : ∑ i : Fin n, empLocalEntropy D (D.point i) θ ≤
      (n : ℝ) * (1 - 1 / (Fintype.card Γ : ℝ)) := by
    calc ∑ i : Fin n, empLocalEntropy D (D.point i) θ
        ≤ ∑ _i : Fin n, (1 - 1 / (Fintype.card Γ : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ empLocalEntropy_le_one_sub_inv_card D (D.point i) θ (hne i)
      _ = (n : ℝ) * (1 - 1 / (Fintype.card Γ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [empClassificability_def]
  refine ⟨?_, ?_⟩
  · have hdiv : (∑ i : Fin n, empLocalEntropy D (D.point i) θ) / (n : ℝ) ≤
        1 - 1 / (Fintype.card Γ : ℝ) := by
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact hsum_le
    linarith
  · have hdiv : 0 ≤ (∑ i : Fin n, empLocalEntropy D (D.point i) θ) / (n : ℝ) :=
      div_nonneg hsum_nn hn_pos.le
    linarith

/-! ### Section 5: $k$-Nearest Neighbor Empirical Estimators -/

/-- $k$-nearest neighbor empirical class probabilities are nonnegative. -/
theorem empRelProbKNN_nonneg {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (k : ℕ) (α : Γ) :
    0 ≤ empRelProbKNN D x k α := by
  classical
  rw [empRelProbKNN_eq_sum]
  positivity

/-- Whenever the $k$-nearest neighbor set has cardinality $k \ge 1$, the empirical $k$-NN class
probabilities sum to $1$. -/
theorem sum_empRelProbKNN_eq_one_of_card {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) {k : ℕ} (hk₁ : 1 ≤ k)
    (hcard : (knnSet D x k).card = k) :
    ∑ α : Γ, empRelProbKNN D x k α = 1 := by
  classical
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [empRelProbKNN_eq_sum, ← Finset.sum_div]
  rw [div_eq_iff hk_ne, one_mul]
  norm_cast
  rw [Finset.sum_comm]
  have h1 : ∀ j ∈ knnSet D x k,
      (∑ α : Γ, if D.label j = α then (1 : ℕ) else 0) = 1 := fun j _ ↦ by simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hcard]

/-- Whenever the $k$-nearest neighbor set has cardinality $k \ge 1$, the $k$-NN empirical local
entropy equals $1 - \max_{\alpha \in \Gamma} \hat{p}(\bar{x}, \alpha; k)$. -/
theorem empLocalEntropyKNN_eq_one_sub_sup_of_card {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ]
    [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) {k : ℕ} (hk₁ : 1 ≤ k)
    (hcard : (knnSet D x k).card = k) :
    empLocalEntropyKNN D x k = 1 - Finset.univ.sup' Finset.univ_nonempty (empRelProbKNN D x k) := by
  rw [empLocalEntropyKNN_def]
  have hρ : empInvariantDensityKNN D x k = constInvariantDensity (empRelProbKNN D x k) := by
    ext α
    rw [empInvariantDensityKNN_def]
  rw [hρ]
  exact pointwiseLocalEntropy_constInvariantDensity (empRelProbKNN_nonneg D x k)
    (sum_empRelProbKNN_eq_one_of_card D x hk₁ hcard)

/-- Whenever the $k$-nearest neighbor set has cardinality $k \ge 1$, $k$-NN empirical local
entropy is nonnegative. -/
theorem empLocalEntropyKNN_nonneg_of_card {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ]
    [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) {k : ℕ} (hk₁ : 1 ≤ k)
    (hcard : (knnSet D x k).card = k) :
    0 ≤ empLocalEntropyKNN D x k := by
  rw [empLocalEntropyKNN_eq_one_sub_sup_of_card D x hk₁ hcard]
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (empRelProbKNN D x k) ≤ 1 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦ ?_
    calc empRelProbKNN D x k α ≤ ∑ β : Γ, empRelProbKNN D x k β :=
          Finset.single_le_sum (fun β _ ↦ empRelProbKNN_nonneg D x k β) (Finset.mem_univ α)
      _ = 1 := sum_empRelProbKNN_eq_one_of_card D x hk₁ hcard
  linarith

/-- Whenever the $k$-nearest neighbor set has cardinality $k \ge 1$, $k$-NN empirical local
entropy is bounded above by $1 - 1 / |\Gamma|$. -/
theorem empLocalEntropyKNN_le_one_sub_inv_card_of_card {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (x : Ω) {k : ℕ} (hk₁ : 1 ≤ k)
    (hcard : (knnSet D x k).card = k) :
    empLocalEntropyKNN D x k ≤ 1 - 1 / (Fintype.card Γ : ℝ) := by
  rw [empLocalEntropyKNN_eq_one_sub_sup_of_card D x hk₁ hcard]
  have hK_pos : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le : (1 : ℝ) ≤
      (Fintype.card Γ : ℝ) * Finset.univ.sup' Finset.univ_nonempty (empRelProbKNN D x k) := by
    calc (1 : ℝ) = ∑ α : Γ, empRelProbKNN D x k α :=
          (sum_empRelProbKNN_eq_one_of_card D x hk₁ hcard).symm
      _ ≤ ∑ _α : Γ, Finset.univ.sup' Finset.univ_nonempty (empRelProbKNN D x k) :=
          Finset.sum_le_sum fun α _ ↦ Finset.le_sup' _ (Finset.mem_univ α)
      _ = (Fintype.card Γ : ℝ) * Finset.univ.sup' Finset.univ_nonempty (empRelProbKNN D x k) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hinv_le : 1 / (Fintype.card Γ : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty (empRelProbKNN D x k) := by
    rw [div_le_iff₀ hK_pos, mul_comm]
    exact hsum_le
  linarith

/-- For $0 < n$ and $k \ge 1$ with each sample's $k$-NN set of cardinality $k$, the $k$-nearest
neighbor empirical classificability estimator lies in $[1 / |\Gamma|, 1]$. -/
theorem empClassificabilityKNN_mem_Icc_of_card {Ω Γ : Type*} [PseudoMetricSpace Ω] [Fintype Γ]
    [Nonempty Γ] {n : ℕ} (hn : 0 < n) (D : LabeledDataset Ω Γ n) {k : ℕ} (hk₁ : 1 ≤ k)
    (hcard : ∀ i : Fin n, (knnSet D (D.point i) k).card = k) :
    1 / (Fintype.card Γ : ℝ) ≤ empClassificabilityKNN D k ∧ empClassificabilityKNN D k ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_nn : 0 ≤ ∑ i : Fin n, empLocalEntropyKNN D (D.point i) k :=
    Finset.sum_nonneg fun i _ ↦ empLocalEntropyKNN_nonneg_of_card D (D.point i) hk₁ (hcard i)
  have hsum_le : ∑ i : Fin n, empLocalEntropyKNN D (D.point i) k ≤
      (n : ℝ) * (1 - 1 / (Fintype.card Γ : ℝ)) := by
    calc ∑ i : Fin n, empLocalEntropyKNN D (D.point i) k
        ≤ ∑ _i : Fin n, (1 - 1 / (Fintype.card Γ : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦
            empLocalEntropyKNN_le_one_sub_inv_card_of_card D (D.point i) hk₁ (hcard i)
      _ = (n : ℝ) * (1 - 1 / (Fintype.card Γ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [empClassificabilityKNN_def]
  refine ⟨?_, ?_⟩
  · have hdiv : (∑ i : Fin n, empLocalEntropyKNN D (D.point i) k) / (n : ℝ) ≤
        1 - 1 / (Fintype.card Γ : ℝ) := by
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact hsum_le
    linarith
  · have hdiv : 0 ≤ (∑ i : Fin n, empLocalEntropyKNN D (D.point i) k) / (n : ℝ) :=
      div_nonneg hsum_nn hn_pos.le
    linarith

/-! ### Section 4: Continuity on the Probability Simplex -/

private lemma continuous_finset_inf' {X Γ : Type*} [TopologicalSpace X] [Fintype Γ] [Nonempty Γ]
    (f : Γ → X → ℝ) (hf : ∀ β, Continuous (f β)) :
    Continuous (fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun β ↦ f β x) := by
  classical
  have h : Continuous (Finset.univ.inf' Finset.univ_nonempty f) :=
    Finset.inf'_induction Finset.univ_nonempty f (p := Continuous)
      (fun _ hg₁ _ hg₂ ↦ hg₁.min hg₂) fun β _ ↦ hf β
  convert h using 1
  ext x
  simp [Finset.inf'_apply]

private lemma continuous_finset_sup' {X Γ : Type*} [TopologicalSpace X] [Fintype Γ] [Nonempty Γ]
    (f : Γ → X → ℝ) (hf : ∀ β, Continuous (f β)) :
    Continuous (fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun β ↦ f β x) := by
  classical
  have h : Continuous (Finset.univ.sup' Finset.univ_nonempty f) :=
    Finset.sup'_induction Finset.univ_nonempty f (p := Continuous)
      (fun _ hg₁ _ hg₂ ↦ hg₁.max hg₂) fun β _ ↦ hf β
  convert h using 1
  ext x
  simp [Finset.sup'_apply]

/-- The constant-distribution invariant density operator
$p \mapsto \rho_{\mathrm{const}}(p)$ is continuous on $\mathbb{R}^\Gamma$. -/
theorem continuous_constInvariantDensity {Γ : Type*} [Fintype Γ] [Nonempty Γ] :
    Continuous (constInvariantDensity : (Γ → ℝ) → (Γ → ℝ)) := by
  refine continuous_pi fun α ↦ ?_
  have hfn : (fun p : Γ → ℝ ↦ constInvariantDensity p α) =
      fun p : Γ → ℝ ↦ p α * Finset.univ.inf' Finset.univ_nonempty fun β ↦ Real.exp (1 - p β) := by
    ext p
    rw [constInvariantDensity_apply]
  rw [hfn]
  refine (continuous_apply α).mul (continuous_finset_inf' _ fun β ↦ ?_)
  exact Real.continuous_exp.comp (continuous_const.sub (continuous_apply β))

/-- The maximum-posterior local entropy expression
$p \mapsto 1 - \max_{\alpha \in \Gamma} p(\alpha)$ is continuous on $\mathbb{R}^\Gamma$. -/
theorem continuous_one_sub_sup {Γ : Type*} [Fintype Γ] [Nonempty Γ] :
    Continuous (fun p : Γ → ℝ ↦ 1 - Finset.univ.sup' Finset.univ_nonempty p) := by
  refine continuous_const.sub (continuous_finset_sup' (fun β (p : Γ → ℝ) ↦ p β) fun β ↦ ?_)
  exact continuous_apply β

/-- On the probability simplex
$\{p \in \mathbb{R}^\Gamma \mid p \ge 0,\ \sum_\alpha p(\alpha) = 1\}$,
the constant-density local entropy
$p \mapsto \mathcal{H}(p, \rho_{\mathrm{const}}(p))$ is continuous. -/
theorem continuousOn_pointwiseLocalEntropy_constInvariantDensity {Γ : Type*} [Fintype Γ]
    [Nonempty Γ] :
    ContinuousOn (fun p : Γ → ℝ ↦ pointwiseLocalEntropy p (constInvariantDensity p))
      {p : Γ → ℝ | (∀ α, 0 ≤ p α) ∧ ∑ α, p α = 1} :=
  continuous_one_sub_sup.continuousOn.congr fun _ hp ↦
    pointwiseLocalEntropy_constInvariantDensity hp.1 hp.2

/-! ### Section 2: Worked Two-Class Linear Density Example -/

/-- Two-class linear probability densities on $[0, 1]$ from Section 2 (`fig:why_example`):
$f_0(x) = 2(1 - x)$ and $f_1(x) = 2x$. -/
def linearDensity (α : Fin 2) (x : ℝ) : ℝ :=
  if α = 0 then 2 * (1 - x) else 2 * x

lemma linearDensity_def (α : Fin 2) (x : ℝ) :
    linearDensity α x = if α = 0 then 2 * (1 - x) else 2 * x := by
  simp only [linearDensity]

@[simp]
lemma linearDensity_apply_zero (x : ℝ) :
    linearDensity 0 x = 2 * (1 - x) := by
  simp [linearDensity_def]

@[simp]
lemma linearDensity_apply_one (x : ℝ) :
    linearDensity 1 x = 2 * x := by
  simp [linearDensity_def]

/-- Relative probability of class $0$ for `linearDensity` is $p(x, 0) = 1 - x$. -/
theorem relClassProb_linearDensity_zero (x : ℝ) :
    relClassProb linearDensity x 0 = 1 - x := by
  rw [relClassProb_def, Fin.sum_univ_two]
  simp only [linearDensity_apply_zero, linearDensity_apply_one]
  ring

/-- Relative probability of class $1$ for `linearDensity` is $p(x, 1) = x$. -/
theorem relClassProb_linearDensity_one (x : ℝ) :
    relClassProb linearDensity x 1 = x := by
  rw [relClassProb_def, Fin.sum_univ_two]
  simp only [linearDensity_apply_zero, linearDensity_apply_one]
  ring

/-- For the two-class linear problem on $[0, 1]$ with densities $2(1 - x)$ and $2x$ and
uniform mixture density $1$ on $[0, 1]$, the normalized classificability limit equals $3/4$. -/
theorem normClassificabilityLimit_linearDensity :
    normClassificabilityLimit (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ ↦ 1)
      (relClassProb linearDensity) = 3 / 4 := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∀ α : Fin 2, 0 ≤ relClassProb linearDensity x α) ∧
        ∑ α : Fin 2, relClassProb linearDensity x α = 1 := by
    intro x hx
    rw [Set.mem_Icc] at hx
    refine ⟨fun α ↦ ?_, ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
      · rw [relClassProb_linearDensity_zero]; linarith
      · rw [relClassProb_linearDensity_one]; linarith
    · rw [Fin.sum_univ_two, relClassProb_linearDensity_zero, relClassProb_linearDensity_one]
      ring
  have hsup : ∀ x : ℝ,
      Finset.univ.sup' Finset.univ_nonempty (relClassProb linearDensity x) = max (1 - x) x := by
    intro x
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦ ?_
      rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
      · rw [relClassProb_linearDensity_zero]; exact le_max_left _ _
      · rw [relClassProb_linearDensity_one]; exact le_max_right _ _
    · apply max_le
      · conv_lhs => rw [← relClassProb_linearDensity_zero x]
        exact Finset.le_sup' (relClassProb linearDensity x) (Finset.mem_univ (0 : Fin 2))
      · conv_lhs => rw [← relClassProb_linearDensity_one x]
        exact Finset.le_sup' (relClassProb linearDensity x) (Finset.mem_univ (1 : Fin 2))
  have hμ_univ : μ.real Set.univ = 1 := by
    simp [μ, Measure.real, Real.volume_Icc]
  have hf_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ :=
    integrable_const (1 : ℝ)
  have hsup_cont : Continuous (fun x : ℝ ↦ max (1 - x) x) :=
    (continuous_const.sub continuous_id).max continuous_id
  have hf_one : ∫ x, (1 : ℝ) ∂μ = 1 := by
    rw [integral_const, hμ_univ, smul_eq_mul, mul_one]
  rw [normClassificabilityLimit_def]
  have hae : (fun x ↦ pointwiseLocalEntropy (relClassProb linearDensity x)
      (constInvariantDensity (relClassProb linearDensity x)) * 1) =ᵐ[μ]
      fun x ↦ (1 : ℝ) - max (1 - x) x := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [pointwiseLocalEntropy_constInvariantDensity (hprob x hx).1 (hprob x hx).2, hsup, mul_one]
  rw [integral_congr_ae hae, integral_sub hf_int hsup_cont.integrableOn_Icc, hf_one]
  have hint_id : ∀ a b : ℝ, ∫ x in a..b, x = b ^ 2 / 2 - a ^ 2 / 2 := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).div_const 2)
      (continuous_id'.intervalIntegrable a b)
  have hint_max : ∫ x, max (1 - x) x ∂μ = 3 / 4 := by
    have h1 : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), max (1 - x) x = 3 / 8 := by
      have hcongr : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), max (1 - x) x =
          ∫ x in (0 : ℝ)..(1 / 2 : ℝ), ((1 : ℝ) - x) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact max_eq_left (by linarith [hx.2])
      rw [hcongr, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, hint_id]
      norm_num
    have h2 : ∫ x in (1 / 2 : ℝ)..(1 : ℝ), max (1 - x) x = 3 / 8 := by
      have hcongr : ∫ x in (1 / 2 : ℝ)..(1 : ℝ), max (1 - x) x =
          ∫ x in (1 / 2 : ℝ)..(1 : ℝ), x := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact max_eq_right (by linarith [hx.1])
      rw [hcongr, hint_id]
      norm_num
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (f := fun x : ℝ ↦ max (1 - x) x) (μ := volume)
      (hsup_cont.intervalIntegrable 0 (1 / 2)) (hsup_cont.intervalIntegrable (1 / 2) 1)
    dsimp only [μ]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc (X := ℝ) (μ := volume),
      (intervalIntegral.integral_of_le (f := fun x : ℝ ↦ max (1 - x) x) (μ := volume)
        (zero_le_one : (0 : ℝ) ≤ 1)).symm, ← hsplit, h1, h2]
    norm_num
  linarith

/-! ### Section 6: Classification Model-Space Resolution Cardinality -/

/-- Model-space resolution cardinality $N = \prod_{d=1}^D r_d$ is monotone in the per-dimension
resolutions $r_d$. -/
theorem modelSpaceSize_mono {D : ℕ} {r₁ r₂ : Fin D → ℕ} (hr : ∀ d, r₁ d ≤ r₂ d) :
    modelSpaceSize r₁ ≤ modelSpaceSize r₂ := by
  rw [modelSpaceSize_def, modelSpaceSize_def]
  exact Finset.prod_le_prod fun d _ ↦ hr d

/-- If every dimension has resolution at least $m$, the classification model space has at least
$m^D$ potential cells. -/
theorem pow_le_modelSpaceSize {D : ℕ} (m : ℕ) {r : Fin D → ℕ} (hr : ∀ d, m ≤ r d) :
    m ^ D ≤ modelSpaceSize r := by
  calc m ^ D = modelSpaceSize (fun _ : Fin D ↦ m) := by
        rw [modelSpaceSize_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ modelSpaceSize r := modelSpaceSize_mono hr

end

end Papers.arxiv_2502_08041
