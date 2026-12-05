module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, John Paul Strachan, Christian
   Ebenbauer, "A Poisson Jump-driven SDE Approach to Distributed Gradient Descent with Sparse
   Communication", arXiv:2511.06379 (v1), https://arxiv.org/abs/2511.06379v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpStability
public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpLyapunov

/-!
# Square-Integrable Mean-Square Practical Exponential Stability (`def:gpues-ms`)

Formalizes global practical uniform exponential stability in mean square (`IsGPUESMSWith`,
`IsGPUESMS`, `def:gpues-ms`, explicitly requiring `AEStronglyMeasurable` and `Integrable`
squared error to eliminate the Bochner-integral default-`0` vacuity defect), first-moment Jensen
decay (`IsGPUESMSWith.integral_norm_sub_le`), refutation lemmas, and the repaired multi-channel
and single-channel Lyapunov stability criteria (`isGPUESMS_multi_of_lyapunov`,
`isGPUESMS_multi_of_lyapunov_unit`, `isGPUESMS_of_lyapunov`,
`lemma:gpues-ms-lyapunov-like-theorem`) with repaired ultimate bound
$\gamma = c_2 \gamma' / (c_1 c_3)$.

## Main declarations

- `Papers.arxiv_2511_06379.IsGPUESMSWith`, `isGPUESMSWith_iff`,
  `IsGPUESMSWith.aestronglyMeasurable`, `IsGPUESMSWith.integrable_sq_norm`,
  `IsGPUESMSWith.integral_sq_norm_le`, `IsGPUESMSWith.mono`,
  `IsGPUESMSWith.integral_norm_sub_le`: square-integrable GPUESMS predicate and properties.
- `Papers.arxiv_2511_06379.IsGPUESMS`, `isGPUESMS_iff`, `IsGPUESMSWith.isGPUESMS`,
  `not_isGPUESMSWith_of_not_integrable`, `not_isGPUESMSWith_of_not_aestronglyMeasurable`:
  existential GPUESMS predicate and refutation criteria.
- `Papers.arxiv_2511_06379.isGPUESMS_multi_of_lyapunov`, `isGPUESMS_multi_of_lyapunov_unit`,
  `isGPUESMS_of_lyapunov`: repaired Lyapunov criteria (`lemma:gpues-ms-lyapunov-like-theorem`).

## Source correspondence

`def.gpues-ms.tex` and `lemma.gpues-ms-lyapunov-like-theorem.tex` in
`src/` (`arXiv:2511.06379v1`). All results hold under the standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); see `Papers/arxiv_2511_06379/README.md`
(`## Formalization Notes`, Note 4) for $\gamma = c_2 \gamma' / (c_1 c_3)$.
-/

public section

noncomputable section

open Filter MeasureTheory Finset
open ProbabilityTheory hiding IsGPUESMSWith isGPUESMSWith_def isGPUESMSWith_iff
  IsGPUESMSWith.mono IsGPUESMS isGPUESMS_iff IsGPUESMSWith.isGPUESMS
  IsGPUESMSWith.integral_norm_sub_le isGPUESMS_multi_of_lyapunov
  isGPUESMS_multi_of_lyapunov_unit isGPUESMS_multi_of_lyapunov_zero isGPUESMS_of_lyapunov
  isGPUESMS_of_lyapunov_unit isGPUESMS_of_lyapunov_zero
open scoped NNReal

namespace Papers.arxiv_2511_06379

/-! ### Square-Integrable Mean-Square Exponential Stability (`def:gpues-ms`) -/

section GPUESMS

/-- Global practical uniform exponential stability in mean square (`def:gpues-ms`): `xStar` is
globally practically uniformly exponentially stable in mean square with constants `α > 0`, `β > 0`,
and `γ ≥ 0` if for all `0 ≤ t₀ ≤ t` and `x₀ ∈ E`, `X t₀ x₀ t` is `AEStronglyMeasurable` under
`P`, `ω ↦ ‖X t₀ x₀ t ω - xStar‖ ^ 2` is `Integrable` under `P`, and
`∫ ω, ‖X t₀ x₀ t ω - xStar‖ ^ 2 ∂P ≤`
`α * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + γ`.
Conjoining measurability and square-integrability eliminates the Bochner-integral default-`0`
vacuity defect. -/
def IsGPUESMSWith {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → E → ℝ≥0 → Ω → E) (xStar : E) (α β γ : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 ≤ γ ∧
    ∀ (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0), t₀ ≤ t →
      AEStronglyMeasurable (fun ω ↦ X t₀ x₀ t ω) P ∧
        Integrable (fun ω ↦ ‖X t₀ x₀ t ω - xStar‖ ^ 2) P ∧
        (∫ ω, ‖X t₀ x₀ t ω - xStar‖ ^ 2 ∂P) ≤
          α * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + γ

/-- Unfolding characterization of `Papers.arxiv_2511_06379.IsGPUESMSWith`. -/
theorem isGPUESMSWith_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → E → ℝ≥0 → Ω → E) (xStar : E) (α β γ : ℝ) :
    IsGPUESMSWith P X xStar α β γ ↔
      0 < α ∧ 0 < β ∧ 0 ≤ γ ∧
        ∀ (t₀ : ℝ≥0) (x₀ : E) (t : ℝ≥0), t₀ ≤ t →
          AEStronglyMeasurable (fun ω ↦ X t₀ x₀ t ω) P ∧
            Integrable (fun ω ↦ ‖X t₀ x₀ t ω - xStar‖ ^ 2) P ∧
            (∫ ω, ‖X t₀ x₀ t ω - xStar‖ ^ 2 ∂P) ≤
              α * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + γ :=
  Iff.rfl

/-- Almost-everywhere strong measurability extracted from `IsGPUESMSWith`. -/
theorem IsGPUESMSWith.aestronglyMeasurable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {X : ℝ≥0 → E → ℝ≥0 → Ω → E} {xStar : E}
    {α β γ : ℝ} (h : IsGPUESMSWith P X xStar α β γ) {t₀ t : ℝ≥0} (ht₀t : t₀ ≤ t) (x₀ : E) :
    AEStronglyMeasurable (fun ω ↦ X t₀ x₀ t ω) P :=
  (((isGPUESMSWith_iff P X xStar α β γ).mp h).2.2.2 t₀ x₀ t ht₀t).1

/-- Square-norm integrability extracted from `IsGPUESMSWith`. -/
theorem IsGPUESMSWith.integrable_sq_norm {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {X : ℝ≥0 → E → ℝ≥0 → Ω → E} {xStar : E}
    {α β γ : ℝ} (h : IsGPUESMSWith P X xStar α β γ) {t₀ t : ℝ≥0} (ht₀t : t₀ ≤ t) (x₀ : E) :
    Integrable (fun ω ↦ ‖X t₀ x₀ t ω - xStar‖ ^ 2) P :=
  (((isGPUESMSWith_iff P X xStar α β γ).mp h).2.2.2 t₀ x₀ t ht₀t).2.1

/-- Mean-square exponential decay bound extracted from `IsGPUESMSWith`. -/
theorem IsGPUESMSWith.integral_sq_norm_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {X : ℝ≥0 → E → ℝ≥0 → Ω → E} {xStar : E}
    {α β γ : ℝ} (h : IsGPUESMSWith P X xStar α β γ) {t₀ t : ℝ≥0} (ht₀t : t₀ ≤ t) (x₀ : E) :
    (∫ ω, ‖X t₀ x₀ t ω - xStar‖ ^ 2 ∂P) ≤
      α * ‖x₀ - xStar‖ ^ 2 * Real.exp (-β * ((t : ℝ) - (t₀ : ℝ))) + γ :=
  (((isGPUESMSWith_iff P X xStar α β γ).mp h).2.2.2 t₀ x₀ t ht₀t).2.2

private lemma IsGPUESMSWith.toProbabilityTheory {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {X : ℝ≥0 → E → ℝ≥0 → Ω → E} {xStar : E}
    {α β γ : ℝ} (h : IsGPUESMSWith P X xStar α β γ) :
    ProbabilityTheory.IsGPUESMSWith P X xStar α β γ := by
  have h' := (isGPUESMSWith_iff P X xStar α β γ).mp h
  exact (ProbabilityTheory.isGPUESMSWith_iff P X xStar α β γ).mpr
    ⟨h'.1, h'.2.1, h'.2.2.1, fun t₀ x₀ t ht₀t ↦ (h'.2.2.2 t₀ x₀ t ht₀t).2.2⟩

/-- Monotonicity of `IsGPUESMSWith` in the overshoot constant `α`, decay rate `β`, and
ultimate residual bound `γ`. -/
theorem IsGPUESMSWith.mono {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {P : Measure Ω} {X : ℝ≥0 → E → ℝ≥0 → Ω → E} {xStar : E} {α β γ α' β' γ' : ℝ}
    (h : IsGPUESMSWith P X xStar α β γ) (hα : α ≤ α') (hβ_pos : 0 < β') (hβ : β' ≤ β)
    (hγ : γ ≤ γ') :
    IsGPUESMSWith P X xStar α' β' γ' := by
  have hpt := (ProbabilityTheory.isGPUESMSWith_iff P X xStar α' β' γ').mp
    (h.toProbabilityTheory.mono hα hβ_pos hβ hγ)
  exact (isGPUESMSWith_iff P X xStar α' β' γ').mpr
    ⟨hpt.1, hpt.2.1, hpt.2.2.1, fun t₀ x₀ t ht₀t ↦
      ⟨h.aestronglyMeasurable ht₀t x₀, h.integrable_sq_norm ht₀t x₀, hpt.2.2.2 t₀ x₀ t ht₀t⟩⟩

/-- Existence of constants `(α, β, γ)` witnessing global practical uniform exponential stability
in mean square (`def:gpues-ms`) for `X` around `xStar`. -/
def IsGPUESMS {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → E → ℝ≥0 → Ω → E) (xStar : E) : Prop :=
  ∃ α β γ, IsGPUESMSWith P X xStar α β γ

/-- Unfolding characterization of `Papers.arxiv_2511_06379.IsGPUESMS`. -/
theorem isGPUESMS_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℝ≥0 → E → ℝ≥0 → Ω → E) (xStar : E) :
    IsGPUESMS P X xStar ↔ ∃ α β γ, IsGPUESMSWith P X xStar α β γ :=
  Iff.rfl

/-- Converting explicit constants into `IsGPUESMS`. -/
theorem IsGPUESMSWith.isGPUESMS {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {P : Measure Ω} {X : ℝ≥0 → E → ℝ≥0 → Ω → E} {xStar : E} {α β γ : ℝ}
    (h : IsGPUESMSWith P X xStar α β γ) :
    IsGPUESMS P X xStar :=
  ⟨α, β, γ, h⟩

/-- First-moment exponential bound deduced from `IsGPUESMSWith` via Jensen's inequality, requiring
no external measurability or integrability hypotheses. -/
theorem IsGPUESMSWith.integral_norm_sub_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → E → ℝ≥0 → Ω → E} {xStar : E} {α β γ : ℝ}
    (h : IsGPUESMSWith P X xStar α β γ) {t₀ t : ℝ≥0} (ht₀t : t₀ ≤ t) (x₀ : E) :
    ∫ ω, ‖X t₀ x₀ t ω - xStar‖ ∂P ≤
      Real.sqrt α * ‖x₀ - xStar‖ * Real.exp (-(β / 2) * ((t : ℝ) - (t₀ : ℝ))) + Real.sqrt γ :=
  h.toProbabilityTheory.integral_norm_sub_le
    (h.aestronglyMeasurable ht₀t x₀) (h.integrable_sq_norm ht₀t x₀) ht₀t

/-- Non-integrability of the squared error at any `t₀ ≤ t` refutes `IsGPUESMSWith`. -/
theorem not_isGPUESMSWith_of_not_integrable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {X : ℝ≥0 → E → ℝ≥0 → Ω → E} {xStar : E}
    {α β γ : ℝ} {t₀ t : ℝ≥0} (ht₀t : t₀ ≤ t) (x₀ : E)
    (hnot : ¬ Integrable (fun ω ↦ ‖X t₀ x₀ t ω - xStar‖ ^ 2) P) :
    ¬ IsGPUESMSWith P X xStar α β γ :=
  fun h ↦ hnot (h.integrable_sq_norm ht₀t x₀)

/-- Failure of `AEStronglyMeasurable` at any `t₀ ≤ t` refutes `IsGPUESMSWith`. -/
theorem not_isGPUESMSWith_of_not_aestronglyMeasurable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {X : ℝ≥0 → E → ℝ≥0 → Ω → E} {xStar : E}
    {α β γ : ℝ} {t₀ t : ℝ≥0} (ht₀t : t₀ ≤ t) (x₀ : E)
    (hnot : ¬ AEStronglyMeasurable (fun ω ↦ X t₀ x₀ t ω) P) :
    ¬ IsGPUESMSWith P X xStar α β γ :=
  fun h ↦ hnot (h.aestronglyMeasurable ht₀t x₀)

/-- Multi-channel non-autonomous Lyapunov stability theorem
(`lemma:gpues-ms-lyapunov-like-theorem`) producing `IsGPUESMSWith` with repaired ultimate bound
`γ = (c₂ * γ') / (c₁ * c₃)`. -/
theorem isGPUESMS_multi_of_lyapunov {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (xStar : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KD : ℝ≥0} (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {c₁ c₂ c₃ γ' : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hγ' : 0 ≤ γ')
    (hV_lower : ∀ x, c₁ * ‖x - xStar‖ ^ 2 ≤ V x)
    (hV_upper : ∀ x, V x ≤ c₂ * ‖x - xStar‖ ^ 2)
    (hGen : ∀ (s : ℝ) (x : E), 0 ≤ s →
      multiPoissonJumpGenerator f g r V s x ≤ -c₃ * ‖x - xStar‖ ^ 2 + γ') :
    IsGPUESMSWith P (multiPoissonJumpSDEFlow f g N) xStar (c₂ / c₁) (c₃ / c₂)
      ((c₂ * γ') / (c₁ * c₃)) := by
  have hpt := (ProbabilityTheory.isGPUESMSWith_iff P (multiPoissonJumpSDEFlow f g N) xStar
    (c₂ / c₁) (c₃ / c₂) ((c₂ * γ') / (c₁ * c₃))).mp
    (ProbabilityTheory.isGPUESMS_multi_of_lyapunov hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero
      hN xStar V hV hV_grad hc₁ hc₂ hc₃ hγ' hV_lower hV_upper hGen)
  refine (isGPUESMSWith_iff P (multiPoissonJumpSDEFlow f g N) xStar (c₂ / c₁) (c₃ / c₂)
    ((c₂ * γ') / (c₁ * c₃))).mpr ⟨hpt.1, hpt.2.1, hpt.2.2.1, fun t₀ x₀ t ht₀t ↦ ?_⟩
  have hasm := aestronglyMeasurable_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont
    hN t₀ x₀ t
  have hmem := memLp_two_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero
    hN t₀ x₀ t
  have hint : Integrable (fun ω ↦ ‖multiPoissonJumpSDEFlow f g N t₀ x₀ t ω - xStar‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hasm.sub aestronglyMeasurable_const)).mp
      (hmem.sub (memLp_const xStar))
  exact ⟨hasm, hint, hpt.2.2.2 t₀ x₀ t ht₀t⟩

/-- Multi-channel Lyapunov stability theorem with unit quadratic weights `c₁ = c₂ = 1`. -/
theorem isGPUESMS_multi_of_lyapunov_unit {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} {Lg Bg : ℝ≥0}
    (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    (hg_lip : ∀ k t x y, ‖g k t x - g k t y‖ ≤ Lg * ‖x - y‖)
    (hg_zero : ∀ k t, ‖g k t 0‖ ≤ Bg)
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r)
    (xStar : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KD : ℝ≥0} (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {c₃ γ' : ℝ} (hc₃ : 0 < c₃) (hγ' : 0 ≤ γ')
    (hV_lower : ∀ x, ‖x - xStar‖ ^ 2 ≤ V x)
    (hV_upper : ∀ x, V x ≤ ‖x - xStar‖ ^ 2)
    (hGen : ∀ (s : ℝ) (x : E), 0 ≤ s →
      multiPoissonJumpGenerator f g r V s x ≤ -c₃ * ‖x - xStar‖ ^ 2 + γ') :
    IsGPUESMSWith P (multiPoissonJumpSDEFlow f g N) xStar 1 c₃ (γ' / c₃) := by
  simpa using isGPUESMS_multi_of_lyapunov hf_cont hf_lip hf_zero hg_cont hg_lip hg_zero hN
    xStar V hV hV_grad one_pos one_pos hc₃ hγ' (fun x ↦ by simpa using hV_lower x)
    (fun x ↦ by simpa using hV_upper x) hGen

/-- Single-channel autonomous Lyapunov stability theorem (`lemma:gpues-ms-lyapunov-like-theorem`)
producing `IsGPUESMSWith` with repaired ultimate bound `γ = (c₂ * γ') / (c₁ * c₃)`. -/
theorem isGPUESMS_of_lyapunov {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : E → E} {Lf Lg : ℝ≥0}
    (hf_cont : Continuous f) (hf_lip : ∀ x y, ‖f x - f y‖ ≤ Lf * ‖x - y‖)
    (hg_cont : Continuous g) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsFilteredPoissonProcess ℱ P N r)
    (xStar : E) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    {KD : ℝ≥0} (hV_grad : ∀ x, ‖fderiv ℝ V x‖ ≤ KD * (1 + ‖x‖))
    {c₁ c₂ c₃ γ' : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hγ' : 0 ≤ γ')
    (hV_lower : ∀ x, c₁ * ‖x - xStar‖ ^ 2 ≤ V x)
    (hV_upper : ∀ x, V x ≤ c₂ * ‖x - xStar‖ ^ 2)
    (hGen : ∀ x : E, poissonJumpGenerator f g r V x ≤ -c₃ * ‖x - xStar‖ ^ 2 + γ') :
    IsGPUESMSWith P (poissonJumpSDEFlow f g N) xStar (c₂ / c₁) (c₃ / c₂)
      ((c₂ * γ') / (c₁ * c₃)) := by
  have hpt := (ProbabilityTheory.isGPUESMSWith_iff P (poissonJumpSDEFlow f g N) xStar
    (c₂ / c₁) (c₃ / c₂) ((c₂ * γ') / (c₁ * c₃))).mp
    (ProbabilityTheory.isGPUESMS_of_lyapunov hf_cont hf_lip hg_cont hg_lip hN xStar V hV
      hV_grad hc₁ hc₂ hc₃ hγ' hV_lower hV_upper hGen)
  refine (isGPUESMSWith_iff P (poissonJumpSDEFlow f g N) xStar (c₂ / c₁) (c₃ / c₂)
    ((c₂ * γ') / (c₁ * c₃))).mpr ⟨hpt.1, hpt.2.1, hpt.2.2.1, fun t₀ x₀ t ht₀t ↦ ?_⟩
  have heq : (fun ω ↦ poissonJumpSDEFlow f g N t₀ x₀ t ω) =
      multiPoissonJumpSDEFlow (fun _ x ↦ f x) (fun (_ : Unit) _ x ↦ g x) (fun _ : Unit ↦ N)
        t₀ x₀ t :=
    funext fun ω ↦ poissonJumpSDEFlow_def f g N t₀ x₀ t ω
  have hasm : AEStronglyMeasurable (fun ω ↦ poissonJumpSDEFlow f g N t₀ x₀ t ω) P := by
    rw [heq]
    exact aestronglyMeasurable_multiPoissonJumpSDEFlow (f := fun _ x ↦ f x)
      (g := fun (_ : Unit) _ x ↦ g x) (N := fun _ : Unit ↦ N) (r := fun _ : Unit ↦ r)
      (hf_cont.comp continuous_snd) (fun _ x y ↦ hf_lip x y) (Bf := ‖f 0‖₊) (fun _ ↦ le_rfl)
      (fun _ ↦ hg_cont.comp continuous_snd) hN.isFilteredIndepPoisson t₀ x₀ t
  have hmem := memLp_two_poissonJumpSDEFlow hf_cont hf_lip hg_cont hg_lip hN t₀ x₀ t
  have hint : Integrable (fun ω ↦ ‖poissonJumpSDEFlow f g N t₀ x₀ t ω - xStar‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hasm.sub aestronglyMeasurable_const)).mp
      (hmem.sub (memLp_const xStar))
  exact ⟨hasm, hint, hpt.2.2.2 t₀ x₀ t ht₀t⟩

end GPUESMS

end Papers.arxiv_2511_06379
