module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zelin Zhao, Zongyi Li, Kimia Hassibi,
   Kamyar Azizzadenesheli, Junchi Yan, H. Jane Bae, Di Zhou, Anima Anandkumar, "Physics-informed
   Neural-operator Predictive Control for Drag Reduction in Turbulent Flows", arXiv:2510.03360
   (v1), https://arxiv.org/abs/2510.03360. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03360.PolicyGradientMDP
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Stage Policy Gradient and Value-Derivative Series

This module defines the local stage policy-gradient operator `stagePolicyGrad` and the Neumann
series representation `stateValueGradSeries` of the parameter Fréchet derivative
$D_\theta V^{\mu_\theta}(x)$, and proves their joint continuity, uniform norm bounds, absolute
summability, and Bellman fixed-point identity
from Appendix B of Z. Zhao et al., *Physics-informed Neural-operator Predictive Control for Drag
Reduction in Turbulent Flows*, `arXiv:2510.03360v1`, under standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2510_03360.stagePolicyGrad`: local stage policy-gradient operator
  $(D_a Q^{\mu_\theta}(x, \mu_\theta(x))) \circ (D_\theta \mu_\theta(x))$
  in $\mathcal{L}(\Theta, \mathbb{R})$.
* `Papers.arxiv_2510_03360.stateValueGradSeries`: infinite-horizon Neumann-series
  representation of the state-value parameter Fréchet derivative $D_\theta V^{\mu_\theta}(x)$.

## Main Results

* `Papers.arxiv_2510_03360.stagePolicyGrad_continuous_param` and
  `Papers.arxiv_2510_03360.norm_stagePolicyGrad_le`: joint continuity and operator-norm bound
  for `stagePolicyGrad`.
* `Papers.arxiv_2510_03360.summable_stateValueGradSeries`,
  `Papers.arxiv_2510_03360.norm_stateValueGradSeries_le`, and
  `Papers.arxiv_2510_03360.stateValueGradSeries_continuous`: summability, bound, and continuity
  of `stateValueGradSeries`.
* `Papers.arxiv_2510_03360.stateValueGradSeries_bellman_eq`: Bellman fixed-point equation for
  `stateValueGradSeries`.
-/

public section

namespace Papers.arxiv_2510_03360

open MeasureTheory Filter
open scoped Topology ENNReal Gradient

/-! ### Internal Parametric and Bochner Integration Helpers -/

private theorem abs_of_nonneg_le' {x B : ℝ} (h0 : 0 ≤ x) (hB : x ≤ B) : |x| ≤ B :=
  (abs_of_nonneg h0).symm ▸ hB

private theorem continuous_at_param {P Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    [TopologicalSpace Z] {μ : P → Y → Z} (hμ : Continuous (Function.uncurry μ)) (θ : P) :
    Continuous (μ θ) :=
  hμ.comp ((continuous_const (y := θ)).prodMk continuous_id)

private theorem integrable_of_cont_bdd {Y E : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] (μ : Measure Y) [IsFiniteMeasure μ]
    (C : ℝ) {f : Y → E} (hf_cont : Continuous f) (hf_bdd : ∀ y, ‖f y‖ ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall hf_bdd)

private theorem integrable_smul_of_cont_bdd {Y E : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Y) [IsFiniteMeasure μ] (B C : ℝ) {w : Y → ℝ} {g : Y → E}
    (hw_cont : Continuous w) (hw_bdd : ∀ y, |w y| ≤ B)
    (hg_cont : Continuous g) (hg_bdd : ∀ y, ‖g y‖ ≤ C) :
    Integrable (fun y ↦ w y • g y) μ :=
  integrable_of_cont_bdd μ (B * C) (hw_cont.smul hg_cont) fun y ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hw_bdd y) (hg_bdd y) (norm_nonneg _) ((abs_nonneg _).trans (hw_bdd y))

private theorem continuous_integral_of_cont_bdd {P Y E : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Y) [IsFiniteMeasure μ] (C : ℝ) {F : P → Y → E}
    (hF_cont : Continuous (Function.uncurry F)) (hF_bdd : ∀ q y, ‖F q y‖ ≤ C) :
    Continuous (fun q ↦ ∫ y, F q y ∂μ) :=
  continuous_of_dominated (fun q ↦ (hF_cont.comp
      ((continuous_const (y := q)).prodMk continuous_id)).aestronglyMeasurable)
    (fun q ↦ Filter.Eventually.of_forall (hF_bdd q)) (integrable_const C)
    (Filter.Eventually.of_forall fun _ ↦ hF_cont.comp (continuous_id.prodMk continuous_const))

private theorem norm_integral_smul_le_of_mass_one {Y E : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Y) [IsFiniteMeasure μ] {w : Y → ℝ} {g : Y → E} {b C : ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ y, 0 ≤ w y) (hw_mass : ∫ y, w y ∂μ = 1)
    (hw_bdd : ∀ y, w y ≤ b) (hg_cont : Continuous g) (hg_bdd : ∀ y, ‖g y‖ ≤ C) :
    ‖∫ y, w y • g y ∂μ‖ ≤ C := by
  have hy₀ : Nonempty Y := by
    by_contra! h; simp only [integral_of_isEmpty, zero_ne_one] at hw_mass
  obtain ⟨y₀⟩ := hy₀
  have hC : 0 ≤ C := (norm_nonneg (g y₀)).trans (hg_bdd y₀)
  calc
    ‖∫ y, w y • g y ∂μ‖ ≤ ∫ y, ‖w y • g y‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ y, w y * ‖g y‖ ∂μ := by
      congr 1 with y; rw [norm_smul, Real.norm_of_nonneg (hw_nn y)]
    _ ≤ ∫ y, w y * C ∂μ := by
      refine integral_mono
        (integrable_of_cont_bdd μ (b * C) (hw_cont.mul hg_cont.norm) fun y ↦ ?_)
        (integrable_of_cont_bdd μ (b * C) (hw_cont.mul continuous_const) fun y ↦ ?_)
        fun y ↦ mul_le_mul_of_nonneg_left (hg_bdd y) (hw_nn y)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn y), abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul (hw_bdd y) (hg_bdd y) (norm_nonneg _) ((hw_nn y).trans (hw_bdd y))
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn y), abs_of_nonneg hC]
        exact mul_le_mul (hw_bdd y) le_rfl hC ((hw_nn y).trans (hw_bdd y))
    _ = C := by rw [integral_mul_const, hw_mass, one_mul]

private theorem summable_integral_norm_of_le_geom {Y E : Type*}
    [MeasurableSpace Y] [NormedAddCommGroup E]
    (μ : Measure Y) [IsFiniteMeasure μ] (C : ℝ) {F : ℕ → Y → E} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hF : ∀ k y, ‖F k y‖ ≤ C * γ ^ k) :
    Summable (fun k : ℕ ↦ ∫ y, ‖F k y‖ ∂μ) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (C * μ.real Set.univ))
  calc
    (∫ y, ‖F k y‖ ∂μ) ≤ ‖∫ y, ‖F k y‖ ∂μ‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
    _ ≤ (C * γ ^ k) * μ.real Set.univ :=
      norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun y ↦
        (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hF k y))
    _ = C * μ.real Set.univ * γ ^ k := by ring

/-! ### Stage Policy-Gradient Operator and Value-Derivative Series -/

section CoreDefs

variable {X A Θ : Type*} [MeasurableSpace X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Local stage policy-gradient continuous linear functional
`(fderiv ℝ (actionValue ν p r γ (μ θ) x) (μ θ x)).comp (fderiv ℝ (fun θ' ↦ μ θ' x) θ)`. -/
noncomputable def stagePolicyGrad
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ)
    (μ : Θ → X → A) (θ : Θ) (x : X) : Θ →L[ℝ] ℝ :=
  (fderiv ℝ (actionValue ν p r γ (μ θ) x) (μ θ x)).comp (fderiv ℝ (fun θ' ↦ μ θ' x) θ)

/-- Unapplied structural unfolding of `stagePolicyGrad` in its state argument. -/
theorem stagePolicyGrad_def
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ)
    (μ : Θ → X → A) (θ : Θ) :
    stagePolicyGrad ν p r γ μ θ =
      fun x ↦ (fderiv ℝ (actionValue ν p r γ (μ θ) x) (μ θ x)).comp
        (fderiv ℝ (fun θ' ↦ μ θ' x) θ) := by rfl

/-- Pointwise evaluation of `stagePolicyGrad`. -/
@[simp, grind =]
theorem stagePolicyGrad_apply
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ)
    (μ : Θ → X → A) (θ : Θ) (x : X) :
    stagePolicyGrad ν p r γ μ θ x =
      (fderiv ℝ (actionValue ν p r γ (μ θ) x) (μ θ x)).comp
        (fderiv ℝ (fun θ' ↦ μ θ' x) θ) := by rfl

/-- Infinite-horizon Neumann-series operator representing the parameter Fréchet derivative
of `stateValue` at `(θ, x)`. -/
noncomputable def stateValueGradSeries
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ)
    (μ : Θ → X → A) (θ : Θ) (x : X) : Θ →L[ℝ] ℝ :=
  stagePolicyGrad ν p r γ μ θ x +
    ∑' k : ℕ, γ ^ (k + 1) •
      ∫ x', stepTransitionDensity ν p (μ θ) k x x' • stagePolicyGrad ν p r γ μ θ x' ∂ν

/-- Unapplied structural unfolding of `stateValueGradSeries` in its state argument. -/
theorem stateValueGradSeries_def
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ)
    (μ : Θ → X → A) (θ : Θ) :
    stateValueGradSeries ν p r γ μ θ =
      fun x ↦ stagePolicyGrad ν p r γ μ θ x +
        ∑' k : ℕ, γ ^ (k + 1) •
          ∫ x', stepTransitionDensity ν p (μ θ) k x x' •
            stagePolicyGrad ν p r γ μ θ x' ∂ν := by rfl

/-- Pointwise evaluation of `stateValueGradSeries`. -/
@[simp, grind =]
theorem stateValueGradSeries_apply
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ)
    (μ : Θ → X → A) (θ : Θ) (x : X) :
    stateValueGradSeries ν p r γ μ θ x =
      stagePolicyGrad ν p r γ μ θ x +
        ∑' k : ℕ, γ ^ (k + 1) •
          ∫ x', stepTransitionDensity ν p (μ θ) k x x' •
            stagePolicyGrad ν p r γ μ θ x' ∂ν := by rfl

end CoreDefs

/-! ### Continuity, Summability, Bounds, and Bellman Equation for `stateValueGradSeries` -/

section SeriesProperties

variable {X A Θ : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Joint continuity of `(θ, x) ↦ stagePolicyGrad ν p r γ μ θ x` on `Θ × X`. -/
theorem stagePolicyGrad_continuous_param (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ μ θ' q.2) q.1)) :
    Continuous (fun q : Θ × X ↦ stagePolicyGrad ν p r γ μ q.1 q.2) := by
  have h_eq : (fun q : Θ × X ↦ stagePolicyGrad ν p r γ μ q.1 q.2) =
      fun q : Θ × X ↦ (fderiv ℝ (actionValue ν p r γ (μ q.1) q.2) (μ q.1 q.2)).comp
        (fderiv ℝ (fun θ' ↦ μ θ' q.2) q.1) :=
    funext fun q ↦ stagePolicyGrad_apply ν p r γ μ q.1 q.2
  rw [h_eq]
  exact ((continuous_fderiv_actionValue_param ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
    hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont).comp
      (continuous_fst.prodMk (continuous_snd.prodMk hμ_cont))).clm_comp hμ_fderiv_cont

/-- Statewise continuity of `stagePolicyGrad ν p r γ μ θ` at a fixed parameter `θ`. -/
theorem stagePolicyGrad_continuous (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ μ θ' q.2) q.1)) (θ : Θ) :
    Continuous (stagePolicyGrad ν p r γ μ θ) :=
  (stagePolicyGrad_continuous_param ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
    hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
    hμ_fderiv_cont).comp ((continuous_const (y := θ)).prodMk continuous_id)

/-- Operator-norm bound on `stagePolicyGrad ν p r γ μ θ x` when `‖D_θ μ_θ(x)‖ ≤ M`. -/
theorem norm_stagePolicyGrad_le (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M : ℝ} {θ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_bdd : ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M) (x : X) :
    ‖stagePolicyGrad ν p r γ μ θ x‖ ≤
      (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M := by
  have hQ := norm_fderiv_actionValue_le ν hγ₀ hγ₁ hp_cont hr_cont (continuous_at_param hμ_cont θ)
    hp_nonneg hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff
    hr_fderiv_bdd x (μ θ x)
  rw [stagePolicyGrad_apply]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hQ (hμ_bdd x) (norm_nonneg _) ((norm_nonneg _).trans hQ))

/-- Uniform operator-norm bound on the $k$-step expected stage policy gradient. -/
theorem norm_integral_step_stagePolicyGrad_le (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M : ℝ} {θ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ μ θ' q.2) q.1))
    (hμ_bdd : ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M) (k : ℕ) (x : X) :
    ‖∫ x', stepTransitionDensity ν p (μ θ) k x x' • stagePolicyGrad ν p r γ μ θ x' ∂ν‖ ≤
      (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M := by
  have hπ_cont := continuous_at_param hμ_cont θ
  exact norm_integral_smul_le_of_mass_one ν
    ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).comp
      ((continuous_const (y := x)).prodMk continuous_id))
    (stepTransitionDensity_nonneg ν (μ θ) hp_nonneg k x)
    (integral_stepTransitionDensity ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k x)
    (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k x)
    (stagePolicyGrad_continuous ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass hp_bdd
      hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hμ_fderiv_cont θ)
    (norm_stagePolicyGrad_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass hp_bdd
      hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_bdd hμ_bdd)

/-- Absolute summability of the discounted multi-step transition series in
`stateValueGradSeries`. -/
theorem summable_stateValueGradSeries (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M : ℝ} {θ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ μ θ' q.2) q.1))
    (hμ_bdd : ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M) (x : X) :
    Summable (fun k : ℕ ↦ γ ^ (k + 1) •
      ∫ x', stepTransitionDensity ν p (μ θ) k x x' • stagePolicyGrad ν p r γ μ θ x' ∂ν) := by
  set K := (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (K * γ)) fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ₀ (k + 1)), pow_succ]
  exact (mul_le_mul_of_nonneg_left
    (norm_integral_step_stagePolicyGrad_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
      hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd
      hμ_fderiv_cont hμ_bdd k x)
    (mul_nonneg (pow_nonneg hγ₀ k) hγ₀)).trans_eq (by ring)

/-- Uniform operator-norm bound on `stateValueGradSeries ν p r γ μ θ x`. -/
theorem norm_stateValueGradSeries_le (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M : ℝ} {θ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ μ θ' q.2) q.1))
    (hμ_bdd : ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M) (x : X) :
    ‖stateValueGradSeries ν p r γ μ θ x‖ ≤
      (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M / (1 - γ) := by
  set K := (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M
  have h_term : ∀ k : ℕ,
      ‖γ ^ (k + 1) • ∫ x', stepTransitionDensity ν p (μ θ) k x x' •
        stagePolicyGrad ν p r γ μ θ x' ∂ν‖ ≤ K * γ * γ ^ k := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ₀ (k + 1)), pow_succ]
    exact (mul_le_mul_of_nonneg_left
      (norm_integral_step_stagePolicyGrad_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
        hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd
        hμ_fderiv_cont hμ_bdd k x)
      (mul_nonneg (pow_nonneg hγ₀ k) hγ₀)).trans_eq (by ring)
  have h_maj := (summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (K * γ)
  have h_nsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term h_maj
  rw [stateValueGradSeries_apply]
  calc
    ‖stagePolicyGrad ν p r γ μ θ x +
        ∑' k : ℕ, γ ^ (k + 1) •
          ∫ x', stepTransitionDensity ν p (μ θ) k x x' • stagePolicyGrad ν p r γ μ θ x' ∂ν‖
        ≤ K + ∑' k : ℕ, K * γ * γ ^ k :=
      (norm_add_le _ _).trans (add_le_add
        (norm_stagePolicyGrad_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass hp_bdd
          hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_bdd hμ_bdd x)
        ((norm_tsum_le_tsum_norm h_nsum).trans (h_nsum.tsum_le_tsum h_term h_maj)))
    _ = K / (1 - γ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ₁]
      field_simp [(sub_pos.mpr hγ₁).ne']; ring

/-- Continuity of `stateValueGradSeries ν p r γ μ θ` on `X`. -/
theorem stateValueGradSeries_continuous (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M : ℝ} {θ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ μ θ' q.2) q.1))
    (hμ_bdd : ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M) :
    Continuous (stateValueGradSeries ν p r γ μ θ) := by
  rcases isEmpty_or_nonempty X with hX | hne
  · exact continuous_iff_continuousAt.mpr fun x ↦ hX.elim x
  · obtain ⟨_⟩ := hne
    set K := (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M
    have hπ_cont := continuous_at_param hμ_cont θ
    have hG_cont := stagePolicyGrad_continuous ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
      hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
      hμ_fderiv_cont θ
    have hG_bdd := norm_stagePolicyGrad_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
      hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_bdd hμ_bdd
    rw [stateValueGradSeries_def]
    refine hG_cont.add (continuous_tsum (fun k ↦ Continuous.const_smul ?_ (γ ^ (k + 1)))
      ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (K * γ)) fun k x ↦ ?_)
    · refine continuous_integral_of_cont_bdd ν (b * K)
        ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).smul
          (hG_cont.comp continuous_snd)) fun x x' ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (stepTransitionDensity_nonneg ν (μ θ) hp_nonneg k x x')]
      exact mul_le_mul (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k x x')
        (hG_bdd x') (norm_nonneg _)
        ((stepTransitionDensity_nonneg ν (μ θ) hp_nonneg k x x').trans
          (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k x x'))
    · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ₀ (k + 1)), pow_succ]
      exact (mul_le_mul_of_nonneg_left
        (norm_integral_step_stagePolicyGrad_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
          hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
          hr_fderiv_bdd hμ_fderiv_cont hμ_bdd k x)
        (mul_nonneg (pow_nonneg hγ₀ k) hγ₀)).trans_eq (by ring)

/-- Bellman fixed-point identity for `stateValueGradSeries`. -/
theorem stateValueGradSeries_bellman_eq (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M : ℝ} {θ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ μ θ' q.2) q.1))
    (hμ_bdd : ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M) (x : X) :
    stateValueGradSeries ν p r γ μ θ x =
      stagePolicyGrad ν p r γ μ θ x +
        γ • ∫ x', p x' x (μ θ x) • stateValueGradSeries ν p r γ μ θ x' ∂ν := by
  set K := (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M
  have hπ_cont := continuous_at_param hμ_cont θ
  have hp_x_cont : Continuous (fun y : X ↦ p y x (μ θ x)) :=
    hp_cont.comp (continuous_id.prodMk ((continuous_const (y := x)).prodMk continuous_const))
  have hp_x_bdd : ∀ y, |p y x (μ θ x)| ≤ b :=
    fun y ↦ abs_of_nonneg_le' (hp_nonneg y x (μ θ x)) (hp_bdd y x (μ θ x))
  have hG_cont := stagePolicyGrad_continuous ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
    hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
    hμ_fderiv_cont θ
  have hG_bdd := norm_stagePolicyGrad_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
    hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_bdd hμ_bdd
  have h_sum := summable_stateValueGradSeries ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
    hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
    hr_fderiv_bdd hμ_fderiv_cont hμ_bdd x
  rw [stateValueGradSeries_apply, h_sum.tsum_eq_zero_add]
  congr 1
  simp only [Nat.zero_add, pow_one, stepTransitionDensity_zero]
  have h_step : ∀ k : ℕ,
      (∫ x', stepTransitionDensity ν p (μ θ) (k + 1) x x' • stagePolicyGrad ν p r γ μ θ x' ∂ν) =
      ∫ y, p y x (μ θ x) •
        (∫ x', stepTransitionDensity ν p (μ θ) k y x' • stagePolicyGrad ν p r γ μ θ x' ∂ν) ∂ν := by
    intro k
    have h_smul : ∀ x' : X,
        (∫ y, p y x (μ θ x) * stepTransitionDensity ν p (μ θ) k y x' ∂ν) •
          stagePolicyGrad ν p r γ μ θ x' =
        ∫ y, (p y x (μ θ x) * stepTransitionDensity ν p (μ θ) k y x') •
          stagePolicyGrad ν p r γ μ θ x' ∂ν :=
      fun x' ↦ (integral_smul_const (𝕜 := ℝ)
        (fun y ↦ p y x (μ θ x) * stepTransitionDensity ν p (μ θ) k y x')
        (stagePolicyGrad ν p r γ μ θ x')).symm
    simp_rw [stepTransitionDensity_succ, h_smul, mul_smul]
    have h_swap : Integrable (Function.uncurry fun x' y ↦
        p y x (μ θ x) • (stepTransitionDensity ν p (μ θ) k y x' •
          stagePolicyGrad ν p r γ μ θ x')) (ν.prod ν) :=
      integrable_of_cont_bdd (ν.prod ν) (b * (b * K))
        ((hp_x_cont.comp continuous_snd).smul
          (((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).comp
            (continuous_snd.prodMk continuous_fst)).smul (hG_cont.comp continuous_fst)))
        fun q ↦ by
        rw [Function.uncurry_apply_pair, norm_smul, norm_smul,
          Real.norm_of_nonneg (hp_nonneg q.2 x (μ θ x)),
          Real.norm_of_nonneg (stepTransitionDensity_nonneg ν (μ θ) hp_nonneg k q.2 q.1)]
        exact mul_le_mul (hp_bdd q.2 x (μ θ x))
          (mul_le_mul (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k
            q.2 q.1) (hG_bdd q.1) (norm_nonneg _)
            ((stepTransitionDensity_nonneg ν (μ θ) hp_nonneg k q.2 q.1).trans
              (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k q.2 q.1)))
          (mul_nonneg (stepTransitionDensity_nonneg ν (μ θ) hp_nonneg k q.2 q.1) (norm_nonneg _))
          ((hp_nonneg q.2 x (μ θ x)).trans (hp_bdd q.2 x (μ θ x)))
    rw [integral_integral_swap h_swap]
    simp_rw [integral_smul]
  have h_pow : ∀ k : ℕ, γ ^ (k + 1 + 1) = γ * γ ^ (k + 1) := fun k ↦ pow_succ' γ (k + 1)
  have h_rhs_pull : ∀ k : ℕ,
      γ ^ (k + 1 + 1) • ∫ x', stepTransitionDensity ν p (μ θ) (k + 1) x x' •
        stagePolicyGrad ν p r γ μ θ x' ∂ν =
      γ • ∫ y, p y x (μ θ x) • (γ ^ (k + 1) •
        ∫ x', stepTransitionDensity ν p (μ θ) k y x' •
          stagePolicyGrad ν p r γ μ θ x' ∂ν) ∂ν := by
    intro k
    rw [h_step k, h_pow k, mul_smul]
    congr 1
    rw [← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ smul_comm _ _ _)
  simp_rw [h_rhs_pull, tsum_const_smul'' γ, ← smul_add]
  congr 1
  have hI_cont : ∀ k : ℕ, Continuous (fun y ↦
      ∫ x', stepTransitionDensity ν p (μ θ) k y x' • stagePolicyGrad ν p r γ μ θ x' ∂ν) := by
    intro k
    refine continuous_integral_of_cont_bdd ν (b * K)
      ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).smul
        (hG_cont.comp continuous_snd)) fun y x' ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (stepTransitionDensity_nonneg ν (μ θ) hp_nonneg k y x')]
    exact mul_le_mul (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k y x')
      (hG_bdd x') (norm_nonneg _)
      ((stepTransitionDensity_nonneg ν (μ θ) hp_nonneg k y x').trans
        (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k y x'))
  have hF_bdd : ∀ k y, ‖p y x (μ θ x) • (γ ^ (k + 1) •
      ∫ x', stepTransitionDensity ν p (μ θ) k y x' • stagePolicyGrad ν p r γ μ θ x' ∂ν)‖ ≤
      (b * K * γ) * γ ^ k := fun k y ↦ by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hp_nonneg y x (μ θ x)),
      Real.norm_of_nonneg (pow_nonneg hγ₀ (k + 1)), pow_succ]
    exact (mul_le_mul (hp_bdd y x (μ θ x))
      (mul_le_mul_of_nonneg_left
        (norm_integral_step_stagePolicyGrad_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
          hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
          hr_fderiv_bdd hμ_fderiv_cont hμ_bdd k y) (mul_nonneg (pow_nonneg hγ₀ k) hγ₀))
      (mul_nonneg (mul_nonneg (pow_nonneg hγ₀ k) hγ₀) (norm_nonneg _))
      ((hp_nonneg y x (μ θ x)).trans (hp_bdd y x (μ θ x)))).trans_eq (by ring)
  have hF_int : ∀ k : ℕ, Integrable (fun y ↦ p y x (μ θ x) • (γ ^ (k + 1) •
      ∫ x', stepTransitionDensity ν p (μ θ) k y x' • stagePolicyGrad ν p r γ μ θ x' ∂ν)) ν :=
    fun k ↦ integrable_of_cont_bdd ν ((b * K * γ) * γ ^ k)
      (show Continuous _ from hp_x_cont.smul
        ((continuous_const (y := γ ^ (k + 1))).smul (hI_cont k))) (hF_bdd k)
  have h1_int := integrable_smul_of_cont_bdd ν b K hp_x_cont hp_x_bdd hG_cont hG_bdd
  have hS_cont := stateValueGradSeries_continuous ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
    hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
    hr_fderiv_bdd hμ_fderiv_cont hμ_bdd
  have hS_bdd := norm_stateValueGradSeries_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
    hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
    hr_fderiv_bdd hμ_fderiv_cont hμ_bdd
  have h2_int : Integrable (fun y ↦ ∑' k : ℕ, p y x (μ θ x) • (γ ^ (k + 1) •
      ∫ x', stepTransitionDensity ν p (μ θ) k y x' •
        stagePolicyGrad ν p r γ μ θ x' ∂ν)) ν := by
    have h_eq : (fun y ↦ ∑' k : ℕ, p y x (μ θ x) • (γ ^ (k + 1) •
        ∫ x', stepTransitionDensity ν p (μ θ) k y x' • stagePolicyGrad ν p r γ μ θ x' ∂ν)) =
        fun y ↦ p y x (μ θ x) • (stateValueGradSeries ν p r γ μ θ y -
          stagePolicyGrad ν p r γ μ θ y) := funext fun y ↦ by
      rw [tsum_const_smul'' (p y x (μ θ x)), stateValueGradSeries_apply, add_sub_cancel_left]
    exact h_eq ▸ integrable_smul_of_cont_bdd ν b (K / (1 - γ) + K) hp_x_cont hp_x_bdd
      (hS_cont.sub hG_cont) fun y ↦ (norm_sub_le _ _).trans (add_le_add (hS_bdd y) (hG_bdd y))
  have h_sum_int :
      (∑' k : ℕ, ∫ y, p y x (μ θ x) • (γ ^ (k + 1) •
        ∫ x', stepTransitionDensity ν p (μ θ) k y x' •
          stagePolicyGrad ν p r γ μ θ x' ∂ν) ∂ν) =
      ∫ y, ∑' k : ℕ, p y x (μ θ x) • (γ ^ (k + 1) •
        ∫ x', stepTransitionDensity ν p (μ θ) k y x' •
          stagePolicyGrad ν p r γ μ θ x' ∂ν) ∂ν :=
    integral_tsum_of_summable_integral_norm hF_int
      (summable_integral_norm_of_le_geom ν (b * K * γ) hγ₀ hγ₁ hF_bdd)
  calc
    (∫ x', p x' x (μ θ x) • stagePolicyGrad ν p r γ μ θ x' ∂ν) +
        ∑' k : ℕ, ∫ y, p y x (μ θ x) • (γ ^ (k + 1) •
          ∫ x', stepTransitionDensity ν p (μ θ) k y x' •
            stagePolicyGrad ν p r γ μ θ x' ∂ν) ∂ν
        = (∫ y, p y x (μ θ x) • stagePolicyGrad ν p r γ μ θ y ∂ν) +
            ∫ y, ∑' k : ℕ, p y x (μ θ x) • (γ ^ (k + 1) •
              ∫ x', stepTransitionDensity ν p (μ θ) k y x' •
                stagePolicyGrad ν p r γ μ θ x' ∂ν) ∂ν :=
          congrArg _ h_sum_int
    _ = ∫ y, p y x (μ θ x) • stagePolicyGrad ν p r γ μ θ y +
          ∑' k : ℕ, p y x (μ θ x) • (γ ^ (k + 1) •
            ∫ x', stepTransitionDensity ν p (μ θ) k y x' •
              stagePolicyGrad ν p r γ μ θ x' ∂ν) ∂ν :=
          (integral_add h1_int h2_int).symm
    _ = ∫ x', p x' x (μ θ x) • stateValueGradSeries ν p r γ μ θ x' ∂ν := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [tsum_const_smul'' (p y x (μ θ x)), ← smul_add, ← stateValueGradSeries_apply]

end SeriesProperties

end Papers.arxiv_2510_03360

end
