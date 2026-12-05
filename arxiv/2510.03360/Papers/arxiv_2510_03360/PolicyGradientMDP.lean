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

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Function-Space Markov Decision Processes and Bellman Q-Derivatives

This module formalizes the continuous-state, Banach-action Markov decision process (MDP)
foundations for deterministic policy gradients in Appendix B ("Theoretical results of DDPG")
of Z. Zhao et al., *Physics-informed Neural-operator Predictive Control for Drag Reduction in
Turbulent Flows*, `arXiv:2510.03360v1`. All results are proved under standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2510_03360.stepTransitionDensity`: multi-step Markov transition density
  $p(x \to x', t, \pi)$ with respect to $\nu$ (`k` indexing `k + 1` transitions).
* `Papers.arxiv_2510_03360.marginalStateDensity`: $t$-step marginal state density $d_t^\pi(x')$
  from initial density $p_1$.
* `Papers.arxiv_2510_03360.discountedOccupancyDensity` and
  `Papers.arxiv_2510_03360.occupancyMeasure`: unnormalized discounted state occupancy density
  $\rho^\pi(x') = \sum_{t=0}^\infty \gamma^t d_t^\pi(x')$ and its associated measure on $X$.
* `Papers.arxiv_2510_03360.policyTransitionOp`, `Papers.arxiv_2510_03360.finiteHorizonValue`,
  `Papers.arxiv_2510_03360.stateValue`, `Papers.arxiv_2510_03360.actionValue`, and
  `Papers.arxiv_2510_03360.performanceObjective`: Markov transition operator $P^\pi$,
  finite-horizon value $V_n^\pi$, state value $V^\pi$, state-action value $Q^\pi$, and objective
  $J(\pi)$.

## Main Results

* Continuity, nonnegativity, uniform bound $\le b$, unit total mass, and forward
  Chapman–Kolmogorov recursion for `stepTransitionDensity` and `marginalStateDensity`.
* Summability, continuity, bound $\le b / (1 - \gamma)$, total mass $(1 - \gamma)^{-1}$,
  Bellman flow equation, and Bochner integral identity for `discountedOccupancyDensity` and
  `occupancyMeasure`.
* Uniform geometric convergence of `finiteHorizonValue` to `stateValue`, joint continuity of
  $(\theta, x) \mapsto V^{\mu_\theta}(x)$, Bellman equations $V^\pi(x) = Q^\pi(x, \pi(x))$, and
  occupancy-measure representations of $J(\pi)$.
* Existence, Leibniz integral formula, norm bound, and joint parameter-state-action continuity of
  the action Fréchet derivative $D_a Q^{\mu_\theta}(x, a)$.
-/

public section

namespace Papers.arxiv_2510_03360

open MeasureTheory Filter
open scoped Topology ENNReal

/-! ### Internal Parametric Integration Helpers -/

private theorem abs_of_nonneg_le {x B : ℝ} (h0 : 0 ≤ x) (hB : x ≤ B) : |x| ≤ B :=
  (abs_of_nonneg h0).symm ▸ hB

private theorem abs_mul_le {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B :=
  abs_mul x y ▸ mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

private theorem integrable_of_continuous_bdd {Y E : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] (μ : Measure Y) [IsFiniteMeasure μ]
    {f : Y → E} {C : ℝ} (hf_cont : Continuous f) (hf_bdd : ∀ y, ‖f y‖ ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall hf_bdd)

private theorem continuous_integral_of_continuous_bdd {P Y E : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Y) [IsFiniteMeasure μ] {F : P → Y → E} {C : ℝ}
    (hF_cont : Continuous (Function.uncurry F)) (hF_bdd : ∀ q y, ‖F q y‖ ≤ C) :
    Continuous (fun q ↦ ∫ y, F q y ∂μ) :=
  continuous_of_dominated (fun q ↦ (hF_cont.comp
      ((continuous_const (y := q)).prodMk continuous_id)).aestronglyMeasurable)
    (fun q ↦ Filter.Eventually.of_forall (hF_bdd q)) (integrable_const C)
    (Filter.Eventually.of_forall fun _ ↦ hF_cont.comp (continuous_id.prodMk continuous_const))

private theorem integral_mul_le_of_mass_one {Y : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {w g : Y → ℝ} {b C : ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ y, 0 ≤ w y) (hw_mass : ∫ y, w y ∂μ = 1)
    (hw_bdd : ∀ y, w y ≤ b) (hg_cont : Continuous g) (hg_abs : ∀ y, |g y| ≤ C) :
    ∫ y, w y * g y ∂μ ≤ C := by
  have hy₀ : Nonempty Y := by
    by_contra! h; simp only [integral_of_isEmpty, zero_ne_one] at hw_mass
  obtain ⟨y₀⟩ := hy₀
  have hC : 0 ≤ C := (abs_nonneg (g y₀)).trans (hg_abs y₀)
  have h1 : Integrable (fun y ↦ w y * g y) μ :=
    integrable_of_continuous_bdd μ (hw_cont.mul hg_cont) fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_mul_le (abs_of_nonneg_le (hw_nn y) (hw_bdd y)) (hg_abs y)
  have h2 : Integrable (fun y ↦ w y * C) μ :=
    integrable_of_continuous_bdd μ (hw_cont.mul continuous_const) fun y ↦ by
      rw [Real.norm_eq_abs]
      exact abs_mul_le (abs_of_nonneg_le (hw_nn y) (hw_bdd y)) (abs_of_nonneg_le hC le_rfl)
  calc
    ∫ y, w y * g y ∂μ ≤ ∫ y, w y * C ∂μ :=
      integral_mono h1 h2 fun y ↦ mul_le_mul_of_nonneg_left (le_abs_self (g y) |>.trans
        (hg_abs y)) (hw_nn y)
    _ = C := by rw [integral_mul_const, hw_mass, one_mul]

/-! ### Core MDP Definitions and Structural API Lemmas -/

section CoreDefs

variable {X A : Type*} [MeasurableSpace X]

/-- Multi-step transition density under deterministic policy `π` (`k` indexes `k + 1` steps). -/
noncomputable def stepTransitionDensity
    (ν : Measure X) (p : X → X → A → ℝ) (π : X → A) : ℕ → X → X → ℝ
  | 0, x, x' => p x' x (π x)
  | k + 1, x, x' => ∫ y, p y x (π x) * stepTransitionDensity ν p π k y x' ∂ν

/-- Unapplied structural unfolding of `stepTransitionDensity`. -/
theorem stepTransitionDensity_def (ν : Measure X) (p : X → X → A → ℝ) (π : X → A) (k : ℕ) :
    stepTransitionDensity ν p π k =
      match k with
      | 0 => fun x x' ↦ p x' x (π x)
      | k + 1 => fun x x' ↦ ∫ y, p y x (π x) * stepTransitionDensity ν p π k y x' ∂ν := by
  cases k <;> rfl

/-- Single-step (`k = 0`) transition density under policy `π`. -/
@[simp, grind =]
theorem stepTransitionDensity_zero (ν : Measure X) (p : X → X → A → ℝ) (π : X → A) (x x' : X) :
    stepTransitionDensity ν p π 0 x x' = p x' x (π x) := by rfl

/-- Backward Chapman–Kolmogorov recursion for `stepTransitionDensity`. -/
@[simp, grind =]
theorem stepTransitionDensity_succ
    (ν : Measure X) (p : X → X → A → ℝ) (π : X → A) (k : ℕ) (x x' : X) :
    stepTransitionDensity ν p π (k + 1) x x' =
      ∫ y, p y x (π x) * stepTransitionDensity ν p π k y x' ∂ν := by rfl

/-- Nonnegativity of `stepTransitionDensity` for all `k : ℕ`. -/
theorem stepTransitionDensity_nonneg (ν : Measure X) {p : X → X → A → ℝ} (π : X → A)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (k : ℕ) (x x' : X) :
    0 ≤ stepTransitionDensity ν p π k x x' := by
  induction k generalizing x x' with
  | zero => exact hp_nonneg x' x (π x)
  | succ k ih => exact integral_nonneg fun y ↦ mul_nonneg (hp_nonneg y x (π x)) (ih y x')

/-- Marginal state density after `t` transitions from initial density `p₁` under policy `π`. -/
noncomputable def marginalStateDensity
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (π : X → A) : ℕ → X → ℝ
  | 0, x' => p₁ x'
  | k + 1, x' => ∫ x, p₁ x * stepTransitionDensity ν p π k x x' ∂ν

/-- Unapplied structural unfolding of `marginalStateDensity`. -/
theorem marginalStateDensity_def
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (π : X → A) (t : ℕ) :
    marginalStateDensity ν p₁ p π t =
      match t with
      | 0 => p₁
      | k + 1 => fun x' ↦ ∫ x, p₁ x * stepTransitionDensity ν p π k x x' ∂ν := by
  cases t <;> rfl

/-- Initial (`t = 0`) marginal state density equals `p₁`. -/
@[simp, grind =]
theorem marginalStateDensity_zero
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (π : X → A) (x' : X) :
    marginalStateDensity ν p₁ p π 0 x' = p₁ x' := by rfl

/-- Positive-step (`t = k + 1`) marginal state density as the integral against `p₁`. -/
@[simp, grind =]
theorem marginalStateDensity_succ
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (π : X → A) (k : ℕ) (x' : X) :
    marginalStateDensity ν p₁ p π (k + 1) x' =
      ∫ x, p₁ x * stepTransitionDensity ν p π k x x' ∂ν := by rfl

/-- Nonnegativity of `marginalStateDensity` at all time steps `t`. -/
theorem marginalStateDensity_nonneg (ν : Measure X) {p₁ : X → ℝ} {p : X → X → A → ℝ} (π : X → A)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (t : ℕ) (x' : X) :
    0 ≤ marginalStateDensity ν p₁ p π t x' := by
  cases t with
  | zero => exact hp₁_nonneg x'
  | succ k => exact integral_nonneg fun x ↦
      mul_nonneg (hp₁_nonneg x) (stepTransitionDensity_nonneg ν π hp_nonneg k x x')

/-- Unnormalized discounted state occupancy density `∑' t, γ ^ t * d_t^π(x')`. -/
noncomputable def discountedOccupancyDensity
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (γ : ℝ) (π : X → A) (x' : X) : ℝ :=
  ∑' t : ℕ, γ ^ t * marginalStateDensity ν p₁ p π t x'

/-- Unapplied structural unfolding of `discountedOccupancyDensity`. -/
theorem discountedOccupancyDensity_def
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (γ : ℝ) (π : X → A) :
    discountedOccupancyDensity ν p₁ p γ π =
      fun x' ↦ ∑' t : ℕ, γ ^ t * marginalStateDensity ν p₁ p π t x' := by rfl

/-- Pointwise evaluation of `discountedOccupancyDensity`. -/
@[simp, grind =]
theorem discountedOccupancyDensity_apply
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (γ : ℝ) (π : X → A) (x' : X) :
    discountedOccupancyDensity ν p₁ p γ π x' =
      ∑' t : ℕ, γ ^ t * marginalStateDensity ν p₁ p π t x' := by rfl

/-- Nonnegativity of `discountedOccupancyDensity`. -/
theorem discountedOccupancyDensity_nonneg
    (ν : Measure X) {p₁ : X → ℝ} {p : X → X → A → ℝ} (π : X → A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (x' : X) :
    0 ≤ discountedOccupancyDensity ν p₁ p γ π x' :=
  tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ₀ t)
    (marginalStateDensity_nonneg ν π hp₁_nonneg hp_nonneg t x')

/-- Discounted state occupancy measure on `X` with density `discountedOccupancyDensity`
with respect to `ν`. -/
noncomputable def occupancyMeasure
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (γ : ℝ) (π : X → A) : Measure X :=
  ν.withDensity (fun x ↦ ENNReal.ofReal (discountedOccupancyDensity ν p₁ p γ π x))

/-- Structural unfolding of `occupancyMeasure` as a `withDensity` measure. -/
theorem occupancyMeasure_def
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (γ : ℝ) (π : X → A) :
    occupancyMeasure ν p₁ p γ π =
      ν.withDensity (fun x ↦ ENNReal.ofReal (discountedOccupancyDensity ν p₁ p γ π x)) := by rfl

/-- Evaluation of `occupancyMeasure` on a measurable set `s`. -/
@[simp, grind =]
theorem occupancyMeasure_apply
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (γ : ℝ) (π : X → A)
    {s : Set X} (hs : MeasurableSet s) :
    occupancyMeasure ν p₁ p γ π s =
      ∫⁻ x in s, ENNReal.ofReal (discountedOccupancyDensity ν p₁ p γ π x) ∂ν :=
  withDensity_apply _ hs

/-- Single-step Markov transition expectation operator
`(P^π f)(x) = ∫ x', p x' x (π x) * f x' ∂ν`. -/
noncomputable def policyTransitionOp
    (ν : Measure X) (p : X → X → A → ℝ) (π : X → A) (f : X → ℝ) (x : X) : ℝ :=
  ∫ x', p x' x (π x) * f x' ∂ν

/-- Unapplied structural unfolding of `policyTransitionOp`. -/
theorem policyTransitionOp_def (ν : Measure X) (p : X → X → A → ℝ) (π : X → A) (f : X → ℝ) :
    policyTransitionOp ν p π f = fun x ↦ ∫ x', p x' x (π x) * f x' ∂ν := by rfl

/-- Pointwise evaluation of `policyTransitionOp`. -/
@[simp, grind =]
theorem policyTransitionOp_apply
    (ν : Measure X) (p : X → X → A → ℝ) (π : X → A) (f : X → ℝ) (x : X) :
    policyTransitionOp ν p π f x = ∫ x', p x' x (π x) * f x' ∂ν := by rfl

/-- `n`-step finite-horizon discounted value function under deterministic policy `π`. -/
noncomputable def finiteHorizonValue
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) (π : X → A) : ℕ → X → ℝ
  | 0, _ => 0
  | n + 1, x => r x (π x) + γ * ∫ x', p x' x (π x) * finiteHorizonValue ν p r γ π n x' ∂ν

/-- Unapplied structural unfolding of `finiteHorizonValue`. -/
theorem finiteHorizonValue_def
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) (π : X → A) (n : ℕ) :
    finiteHorizonValue ν p r γ π n =
      match n with
      | 0 => fun _ ↦ 0
      | n + 1 =>
          fun x ↦ r x (π x) + γ * ∫ x', p x' x (π x) * finiteHorizonValue ν p r γ π n x' ∂ν := by
  cases n <;> rfl

/-- Zero-horizon (`n = 0`) value vanishes identically. -/
@[simp, grind =]
theorem finiteHorizonValue_zero
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) (π : X → A) (x : X) :
    finiteHorizonValue ν p r γ π 0 x = 0 := by rfl

/-- Dynamic-programming Bellman backup for `finiteHorizonValue` at horizon `n + 1`. -/
@[simp, grind =]
theorem finiteHorizonValue_succ
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) (π : X → A) (n : ℕ) (x : X) :
    finiteHorizonValue ν p r γ π (n + 1) x =
      r x (π x) + γ * ∫ x', p x' x (π x) * finiteHorizonValue ν p r γ π n x' ∂ν := by rfl

/-- Infinite-horizon discounted state value function `V^π(x)`. -/
noncomputable def stateValue
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) (π : X → A) (x : X) : ℝ :=
  ∑' t : ℕ, γ ^ t * ((policyTransitionOp ν p π)^[t] (fun y ↦ r y (π y)) x)

/-- Unapplied structural unfolding of `stateValue`. -/
theorem stateValue_def
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) (π : X → A) :
    stateValue ν p r γ π =
      fun x ↦ ∑' t : ℕ, γ ^ t * ((policyTransitionOp ν p π)^[t] (fun y ↦ r y (π y)) x) := by rfl

/-- Pointwise evaluation of `stateValue`. -/
@[simp, grind =]
theorem stateValue_apply
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) (π : X → A) (x : X) :
    stateValue ν p r γ π x =
      ∑' t : ℕ, γ ^ t * ((policyTransitionOp ν p π)^[t] (fun y ↦ r y (π y)) x) := by rfl

/-- Infinite-horizon state-action value function `Q^π(x, a)`. -/
noncomputable def actionValue
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) (π : X → A) (x : X) (a : A) : ℝ :=
  r x a + γ * ∫ x', p x' x a * stateValue ν p r γ π x' ∂ν

/-- Unapplied structural unfolding of `actionValue` in its action argument. -/
theorem actionValue_def
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) (π : X → A) (x : X) :
    actionValue ν p r γ π x =
      fun a ↦ r x a + γ * ∫ x', p x' x a * stateValue ν p r γ π x' ∂ν := by rfl

/-- Pointwise evaluation of `actionValue`. -/
@[simp, grind =]
theorem actionValue_apply
    (ν : Measure X) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) (π : X → A) (x : X) (a : A) :
    actionValue ν p r γ π x a = r x a + γ * ∫ x', p x' x a * stateValue ν p r γ π x' ∂ν := by rfl

/-- Expected discounted return `J(π) = ∫ x, p₁ x * stateValue ν p r γ π x ∂ν`. -/
noncomputable def performanceObjective
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) (π : X → A) : ℝ :=
  ∫ x, p₁ x * stateValue ν p r γ π x ∂ν

/-- Unapplied structural unfolding of `performanceObjective` as a functional of `π`. -/
theorem performanceObjective_def
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) :
    performanceObjective ν p₁ p r γ = fun π ↦ ∫ x, p₁ x * stateValue ν p r γ π x ∂ν := by rfl

/-- Evaluation of `performanceObjective` at a policy `π`. -/
@[simp, grind =]
theorem performanceObjective_apply
    (ν : Measure X) (p₁ : X → ℝ) (p : X → X → A → ℝ) (r : X → A → ℝ) (γ : ℝ) (π : X → A) :
    performanceObjective ν p₁ p r γ π = ∫ x, p₁ x * stateValue ν p r γ π x ∂ν := by rfl

end CoreDefs

/-! ### Transition Densities, Occupancy Measure, and Bellman Value Identities -/

section AnalyticMDP

variable {X A : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace A]

private theorem stepTransitionDensity_cont_and_le (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {π : X → A} {b : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (k : ℕ) :
    Continuous (Function.uncurry (stepTransitionDensity ν p π k)) ∧
      ∀ x x', stepTransitionDensity ν p π k x x' ≤ b := by
  have hpπ : Continuous (fun q : X × X ↦ p q.1 q.2 (π q.2)) :=
    hp_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk (hπ_cont.comp continuous_snd)))
  induction k with
  | zero =>
    refine ⟨?_, fun x x' ↦ hp_bdd x' x (π x)⟩
    exact hpπ.comp (continuous_snd.prodMk continuous_fst)
  | succ k ih =>
    refine ⟨?_, fun x x' ↦ ?_⟩
    · have h_eq : Function.uncurry (stepTransitionDensity ν p π (k + 1)) =
          fun q : X × X ↦ ∫ y, p y q.1 (π q.1) * stepTransitionDensity ν p π k y q.2 ∂ν := by
        ext ⟨x, x'⟩; simp
      rw [h_eq]
      refine continuous_integral_of_continuous_bdd (C := b * b) ν
        ((hpπ.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).mul
          (ih.1.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))) fun q y ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_mul_le (abs_of_nonneg_le (hp_nonneg y q.1 (π q.1)) (hp_bdd y q.1 (π q.1)))
        (abs_of_nonneg_le (stepTransitionDensity_nonneg ν π hp_nonneg k y q.2) (ih.2 y q.2))
    · exact integral_mul_le_of_mass_one ν (hpπ.comp (continuous_id.prodMk continuous_const))
        (fun y ↦ hp_nonneg y x (π x)) (hp_mass x (π x)) (fun y ↦ hp_bdd y x (π x))
        (ih.1.comp (continuous_id.prodMk continuous_const)) fun y ↦
          abs_of_nonneg_le (stepTransitionDensity_nonneg ν π hp_nonneg k y x') (ih.2 y x')

/-- Joint continuity of `(x, x') ↦ stepTransitionDensity ν p π k x x'` for every `k : ℕ`. -/
theorem stepTransitionDensity_continuous (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {π : X → A} {b : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (k : ℕ) :
    Continuous (Function.uncurry (stepTransitionDensity ν p π k)) :=
  (stepTransitionDensity_cont_and_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).1

/-- Uniform density bound `stepTransitionDensity ν p π k x x' ≤ b` independent of `k`. -/
theorem stepTransitionDensity_le (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {π : X → A} {b : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (k : ℕ) (x x' : X) :
    stepTransitionDensity ν p π k x x' ≤ b :=
  (stepTransitionDensity_cont_and_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).2 x x'

/-- Total probability mass `∫ x', stepTransitionDensity ν p π k x x' ∂ν = 1` for every `k`. -/
theorem integral_stepTransitionDensity (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {π : X → A} {b : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (k : ℕ) (x : X) :
    ∫ x', stepTransitionDensity ν p π k x x' ∂ν = 1 := by
  induction k generalizing x with
  | zero => exact hp_mass x (π x)
  | succ k ih =>
    simp only [stepTransitionDensity_succ]
    have h_swap : Integrable
        (Function.uncurry fun x' y ↦ p y x (π x) * stepTransitionDensity ν p π k y x')
        (ν.prod ν) :=
      integrable_of_continuous_bdd (ν.prod ν)
        ((hp_cont.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_const))).mul
          ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).comp
            (continuous_snd.prodMk continuous_fst))) fun q ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
        exact abs_mul_le (abs_of_nonneg_le (hp_nonneg q.2 x (π x)) (hp_bdd q.2 x (π x)))
          (abs_of_nonneg_le (stepTransitionDensity_nonneg ν π hp_nonneg k q.2 q.1)
            (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k q.2 q.1))
    rw [integral_integral_swap h_swap]
    simp_rw [integral_const_mul, ih, mul_one]
    exact hp_mass x (π x)

/-- Forward Chapman–Kolmogorov identity for `stepTransitionDensity`. -/
theorem stepTransitionDensity_succ_right (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {π : X → A} {b : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (k : ℕ) (x x' : X) :
    stepTransitionDensity ν p π (k + 1) x x' =
      ∫ y, stepTransitionDensity ν p π k x y * p x' y (π y) ∂ν := by
  induction k generalizing x x' with
  | zero => simp only [Nat.zero_add, stepTransitionDensity_succ, stepTransitionDensity_zero]
  | succ k ih =>
    rw [stepTransitionDensity_succ]
    simp_rw [ih _ x', ← integral_const_mul]
    have h_swap : Integrable (Function.uncurry fun z y ↦
        p z x (π x) * (stepTransitionDensity ν p π k z y * p x' y (π y))) (ν.prod ν) :=
      integrable_of_continuous_bdd (ν.prod ν)
        ((hp_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_const))).mul
          ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).mul
            (hp_cont.comp (continuous_const.prodMk
              (continuous_snd.prodMk (hπ_cont.comp continuous_snd)))))) fun q ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
        exact abs_mul_le (abs_of_nonneg_le (hp_nonneg q.1 x (π x)) (hp_bdd q.1 x (π x)))
          (abs_mul_le (abs_of_nonneg_le (stepTransitionDensity_nonneg ν π hp_nonneg k q.1 q.2)
            (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k q.1 q.2))
            (abs_of_nonneg_le (hp_nonneg x' q.2 (π q.2)) (hp_bdd x' q.2 (π q.2))))
    rw [integral_integral_swap h_swap]
    simp_rw [← mul_assoc, integral_mul_const, ← stepTransitionDensity_succ]

/-- Continuity of `marginalStateDensity ν p₁ p π t` for all `t : ℕ`. -/
theorem marginalStateDensity_continuous (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {π : X → A} {b : ℝ} (hp₁_cont : Continuous p₁)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_bdd : ∀ x, p₁ x ≤ b)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (t : ℕ) :
    Continuous (marginalStateDensity ν p₁ p π t) := by
  rcases isEmpty_or_nonempty X with hX | _
  · exact continuous_iff_continuousAt.mpr fun x ↦ hX.elim x
  · cases t with
    | zero => exact hp₁_cont
    | succ k =>
      have h_eq : marginalStateDensity ν p₁ p π (k + 1) =
          fun x' ↦ ∫ x, p₁ x * stepTransitionDensity ν p π k x x' ∂ν := by
        ext x'; simp
      rw [h_eq]
      refine continuous_integral_of_continuous_bdd (C := b * b) ν
        ((hp₁_cont.comp continuous_snd).mul
          ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).comp
            (continuous_snd.prodMk continuous_fst))) fun x' x ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_mul_le (abs_of_nonneg_le (hp₁_nonneg x) (hp₁_bdd x))
        (abs_of_nonneg_le (stepTransitionDensity_nonneg ν π hp_nonneg k x x')
          (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k x x'))

/-- Uniform upper bound `marginalStateDensity ν p₁ p π t x' ≤ b` for all `t : ℕ`. -/
theorem marginalStateDensity_le (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {π : X → A} {b : ℝ} (hp₁_cont : Continuous p₁)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1) (hp₁_bdd : ∀ x, p₁ x ≤ b)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (t : ℕ) (x' : X) :
    marginalStateDensity ν p₁ p π t x' ≤ b := by
  cases t with
  | zero => exact hp₁_bdd x'
  | succ k =>
    exact integral_mul_le_of_mass_one ν hp₁_cont hp₁_nonneg hp₁_mass hp₁_bdd
      ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).comp
        (continuous_id.prodMk continuous_const)) fun x ↦
      abs_of_nonneg_le (stepTransitionDensity_nonneg ν π hp_nonneg k x x')
        (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k x x')

/-- Total probability mass `∫ x', marginalStateDensity ν p₁ p π t x' ∂ν = 1` for all `t : ℕ`. -/
theorem integral_marginalStateDensity (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {π : X → A} {b : ℝ} (hp₁_cont : Continuous p₁)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1) (hp₁_bdd : ∀ x, p₁ x ≤ b)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (t : ℕ) :
    ∫ x', marginalStateDensity ν p₁ p π t x' ∂ν = 1 := by
  cases t with
  | zero => exact hp₁_mass
  | succ k =>
    simp only [marginalStateDensity_succ]
    have h_swap : Integrable
        (Function.uncurry fun x' x ↦ p₁ x * stepTransitionDensity ν p π k x x') (ν.prod ν) :=
      integrable_of_continuous_bdd (ν.prod ν)
        ((hp₁_cont.comp continuous_snd).mul
          ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).comp
            (continuous_snd.prodMk continuous_fst))) fun q ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
        exact abs_mul_le (abs_of_nonneg_le (hp₁_nonneg q.2) (hp₁_bdd q.2))
          (abs_of_nonneg_le (stepTransitionDensity_nonneg ν π hp_nonneg k q.2 q.1)
            (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k q.2 q.1))
    rw [integral_integral_swap h_swap]
    simp_rw [integral_const_mul,
      integral_stepTransitionDensity ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k, mul_one]
    exact hp₁_mass

/-- One-step forward evolution identity for `marginalStateDensity`. -/
theorem marginalStateDensity_succ_eq_integral (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {π : X → A} {b : ℝ} (hp₁_cont : Continuous p₁)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_bdd : ∀ x, p₁ x ≤ b)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (t : ℕ) (x' : X) :
    marginalStateDensity ν p₁ p π (t + 1) x' =
      ∫ y, marginalStateDensity ν p₁ p π t y * p x' y (π y) ∂ν := by
  cases t with
  | zero => simp only [Nat.zero_add, marginalStateDensity_succ, marginalStateDensity_zero,
      stepTransitionDensity_zero]
  | succ k =>
    rw [marginalStateDensity_succ]
    simp_rw [stepTransitionDensity_succ_right ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k _ x',
      ← integral_const_mul]
    have h_swap : Integrable (Function.uncurry fun x y ↦
        p₁ x * (stepTransitionDensity ν p π k x y * p x' y (π y))) (ν.prod ν) :=
      integrable_of_continuous_bdd (ν.prod ν)
        ((hp₁_cont.comp continuous_fst).mul
          ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).mul
            (hp_cont.comp (continuous_const.prodMk
              (continuous_snd.prodMk (hπ_cont.comp continuous_snd)))))) fun q ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
        exact abs_mul_le (abs_of_nonneg_le (hp₁_nonneg q.1) (hp₁_bdd q.1))
          (abs_mul_le (abs_of_nonneg_le (stepTransitionDensity_nonneg ν π hp_nonneg k q.1 q.2)
            (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k q.1 q.2))
            (abs_of_nonneg_le (hp_nonneg x' q.2 (π q.2)) (hp_bdd x' q.2 (π q.2))))
    rw [integral_integral_swap h_swap]
    simp_rw [← mul_assoc, integral_mul_const, ← marginalStateDensity_succ]

/-- Summability of the discounted marginal state density series at every state `x'`. -/
theorem summable_discountedOccupancy (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {π : X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_cont : Continuous p₁) (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hπ_cont : Continuous π) (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1)
    (hp₁_bdd : ∀ x, p₁ x ≤ b) (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a)
    (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1) (hp_bdd : ∀ x' x a, p x' x a ≤ b) (x' : X) :
    Summable (fun t : ℕ ↦ γ ^ t * marginalStateDensity ν p₁ p π t x') :=
  Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t)
      (marginalStateDensity_nonneg ν π hp₁_nonneg hp_nonneg t x'))
    (fun t ↦ mul_le_mul_of_nonneg_left
      (marginalStateDensity_le ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass hp₁_bdd
        hp_nonneg hp_mass hp_bdd t x') (pow_nonneg hγ₀ t))
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right b)

/-- Uniform upper bound `discountedOccupancyDensity ν p₁ p γ π x' ≤ b / (1 - γ)`. -/
theorem discountedOccupancyDensity_le (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {π : X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_cont : Continuous p₁) (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hπ_cont : Continuous π) (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1)
    (hp₁_bdd : ∀ x, p₁ x ≤ b) (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a)
    (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1) (hp_bdd : ∀ x' x a, p x' x a ≤ b) (x' : X) :
    discountedOccupancyDensity ν p₁ p γ π x' ≤ b / (1 - γ) := by
  simp only [discountedOccupancyDensity_apply]
  have h1 := summable_discountedOccupancy ν hγ₀ hγ₁ hp₁_cont hp_cont hπ_cont hp₁_nonneg
    hp₁_mass hp₁_bdd hp_nonneg hp_mass hp_bdd x'
  calc
    ∑' t : ℕ, γ ^ t * marginalStateDensity ν p₁ p π t x' ≤ ∑' t : ℕ, γ ^ t * b :=
      h1.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left
        (marginalStateDensity_le ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass hp₁_bdd
          hp_nonneg hp_mass hp_bdd t x') (pow_nonneg hγ₀ t))
        ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right b)
    _ = b / (1 - γ) := by rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁]; ring

/-- Continuity of `discountedOccupancyDensity ν p₁ p γ π` by the Weierstrass M-test. -/
theorem discountedOccupancyDensity_continuous (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {π : X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_cont : Continuous p₁) (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hπ_cont : Continuous π) (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1)
    (hp₁_bdd : ∀ x, p₁ x ≤ b) (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a)
    (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1) (hp_bdd : ∀ x' x a, p x' x a ≤ b) :
    Continuous (discountedOccupancyDensity ν p₁ p γ π) := by
  rw [discountedOccupancyDensity_def]
  refine continuous_tsum
    (fun t ↦ continuous_const.mul (marginalStateDensity_continuous ν hp₁_cont hp_cont hπ_cont
      hp₁_nonneg hp₁_bdd hp_nonneg hp_mass hp_bdd t))
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right b) fun t x' ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ₀ t)
    (marginalStateDensity_nonneg ν π hp₁_nonneg hp_nonneg t x'))]
  exact mul_le_mul_of_nonneg_left (marginalStateDensity_le ν hp₁_cont hp_cont hπ_cont
    hp₁_nonneg hp₁_mass hp₁_bdd hp_nonneg hp_mass hp_bdd t x') (pow_nonneg hγ₀ t)

/-- Total mass `∫ x', discountedOccupancyDensity ν p₁ p γ π x' ∂ν = (1 - γ)⁻¹`. -/
theorem integral_discountedOccupancyDensity (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {π : X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_cont : Continuous p₁) (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hπ_cont : Continuous π) (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1)
    (hp₁_bdd : ∀ x, p₁ x ≤ b) (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a)
    (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1) (hp_bdd : ∀ x' x a, p x' x a ≤ b) :
    ∫ x', discountedOccupancyDensity ν p₁ p γ π x' ∂ν = (1 - γ)⁻¹ := by
  simp only [discountedOccupancyDensity_apply]
  have h_int : ∀ t : ℕ, Integrable (fun x' ↦ γ ^ t * marginalStateDensity ν p₁ p π t x') ν :=
    fun t ↦ integrable_of_continuous_bdd ν
      (continuous_const.mul (marginalStateDensity_continuous ν hp₁_cont hp_cont hπ_cont
        hp₁_nonneg hp₁_bdd hp_nonneg hp_mass hp_bdd t)) fun x' ↦ by
      rw [Real.norm_eq_abs]
      exact abs_mul_le (abs_of_nonneg_le (pow_nonneg hγ₀ t) le_rfl)
        (abs_of_nonneg_le (marginalStateDensity_nonneg ν π hp₁_nonneg hp_nonneg t x')
          (marginalStateDensity_le ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass hp₁_bdd
            hp_nonneg hp_mass hp_bdd t x'))
  have h_norm : ∀ t : ℕ, (∫ x', ‖γ ^ t * marginalStateDensity ν p₁ p π t x'‖ ∂ν) = γ ^ t := by
    intro t
    have h_eq : (fun x' ↦ ‖γ ^ t * marginalStateDensity ν p₁ p π t x'‖) =
        fun x' ↦ γ ^ t * marginalStateDensity ν p₁ p π t x' := funext fun x' ↦
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ₀ t)
        (marginalStateDensity_nonneg ν π hp₁_nonneg hp_nonneg t x'))
    rw [h_eq, integral_const_mul, integral_marginalStateDensity ν hp₁_cont hp_cont hπ_cont
      hp₁_nonneg hp₁_mass hp₁_bdd hp_nonneg hp_mass hp_bdd t, mul_one]
  rw [← integral_tsum_of_summable_integral_norm h_int]
  · simp_rw [integral_const_mul, integral_marginalStateDensity ν hp₁_cont hp_cont hπ_cont
      hp₁_nonneg hp₁_mass hp₁_bdd hp_nonneg hp_mass hp_bdd, mul_one]
    exact tsum_geometric_of_lt_one hγ₀ hγ₁
  · simp_rw [h_norm]; exact summable_geometric_of_lt_one hγ₀ hγ₁

/-- Forward Bellman occupancy flow equation for `discountedOccupancyDensity`. -/
theorem discountedOccupancyDensity_bellman_eq (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {π : X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_cont : Continuous p₁) (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hπ_cont : Continuous π) (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1)
    (hp₁_bdd : ∀ x, p₁ x ≤ b) (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a)
    (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1) (hp_bdd : ∀ x' x a, p x' x a ≤ b) (x' : X) :
    discountedOccupancyDensity ν p₁ p γ π x' =
      p₁ x' + γ * ∫ x, discountedOccupancyDensity ν p₁ p γ π x * p x' x (π x) ∂ν := by
  have hpπ_cont : Continuous (fun x : X ↦ p x' x (π x)) :=
    hp_cont.comp (continuous_const.prodMk (continuous_id.prodMk hπ_cont))
  have h_sum := summable_discountedOccupancy ν hγ₀ hγ₁ hp₁_cont hp_cont hπ_cont hp₁_nonneg
    hp₁_mass hp₁_bdd hp_nonneg hp_mass hp_bdd x'
  rw [discountedOccupancyDensity_apply, h_sum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, marginalStateDensity_zero]
  congr 1
  simp_rw [pow_succ', mul_assoc, marginalStateDensity_succ_eq_integral ν hp₁_cont hp_cont
    hπ_cont hp₁_nonneg hp₁_bdd hp_nonneg hp_mass hp_bdd, tsum_mul_left]
  congr 1
  simp_rw [← integral_const_mul, ← mul_assoc]
  have hF_int : ∀ t : ℕ, Integrable
      (fun x ↦ γ ^ t * marginalStateDensity ν p₁ p π t x * p x' x (π x)) ν :=
    fun t ↦ integrable_of_continuous_bdd ν
      ((continuous_const.mul (marginalStateDensity_continuous ν hp₁_cont hp_cont hπ_cont
        hp₁_nonneg hp₁_bdd hp_nonneg hp_mass hp_bdd t)).mul hpπ_cont) fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_mul_le (abs_mul_le (abs_of_nonneg_le (pow_nonneg hγ₀ t) le_rfl)
        (abs_of_nonneg_le (marginalStateDensity_nonneg ν π hp₁_nonneg hp_nonneg t x)
          (marginalStateDensity_le ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass hp₁_bdd
            hp_nonneg hp_mass hp_bdd t x)))
        (abs_of_nonneg_le (hp_nonneg x' x (π x)) (hp_bdd x' x (π x)))
  have hF_sum : Summable fun t : ℕ ↦
      ∫ x, ‖γ ^ t * marginalStateDensity ν p₁ p π t x * p x' x (π x)‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_) ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right b)
    have h_eq : (fun x ↦ ‖γ ^ t * marginalStateDensity ν p₁ p π t x * p x' x (π x)‖) =
        fun x ↦ γ ^ t * (marginalStateDensity ν p₁ p π t x * p x' x (π x)) := funext fun x ↦ by
      rw [mul_assoc]; exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ₀ t)
        (mul_nonneg (marginalStateDensity_nonneg ν π hp₁_nonneg hp_nonneg t x)
          (hp_nonneg x' x (π x))))
    rw [h_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_mul_le_of_mass_one ν
        (marginalStateDensity_continuous ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_bdd
          hp_nonneg hp_mass hp_bdd t)
        (marginalStateDensity_nonneg ν π hp₁_nonneg hp_nonneg t)
        (integral_marginalStateDensity ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass hp₁_bdd
          hp_nonneg hp_mass hp_bdd t)
        (marginalStateDensity_le ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass hp₁_bdd
          hp_nonneg hp_mass hp_bdd t)
        hpπ_cont fun x ↦ abs_of_nonneg_le (hp_nonneg x' x (π x)) (hp_bdd x' x (π x)))
      (pow_nonneg hγ₀ t)
  rw [integral_tsum_of_summable_integral_norm hF_int hF_sum]
  congr 1 with x
  rw [tsum_mul_right, discountedOccupancyDensity_apply]

/-- Bochner integral against `occupancyMeasure` equals the `discountedOccupancyDensity`-weighted
integral against `ν` for any normed-space-valued integrand `f : X → E`. -/
theorem integral_occupancyMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure X) [IsFiniteMeasure ν] {p₁ : X → ℝ} {p : X → X → A → ℝ} {π : X → A}
    {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hp₁_cont : Continuous p₁)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1) (hp₁_bdd : ∀ x, p₁ x ≤ b)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (f : X → E) :
    ∫ x, f x ∂(occupancyMeasure ν p₁ p γ π) =
      ∫ x, discountedOccupancyDensity ν p₁ p γ π x • f x ∂ν := by
  rw [occupancyMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (discountedOccupancyDensity_continuous ν hγ₀ hγ₁ hp₁_cont hp_cont hπ_cont hp₁_nonneg
      hp₁_mass hp₁_bdd hp_nonneg hp_mass hp_bdd).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1 with x
  rw [ENNReal.toReal_ofReal (discountedOccupancyDensity_nonneg ν π hγ₀ hp₁_nonneg hp_nonneg x)]

/-- Continuity of `policyTransitionOp ν p π f` for bounded continuous `f`. -/
theorem policyTransitionOp_continuous (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {π : X → A} {f : X → ℝ} {b C : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_bdd : ∀ x' x a, p x' x a ≤ b)
    (hf_cont : Continuous f) (hf_bdd : ∀ x, |f x| ≤ C) :
    Continuous (policyTransitionOp ν p π f) := by
  rw [policyTransitionOp_def]
  refine continuous_integral_of_continuous_bdd (C := b * C) ν
    ((hp_cont.comp (continuous_snd.prodMk
      (continuous_fst.prodMk (hπ_cont.comp continuous_fst)))).mul
      (hf_cont.comp continuous_snd)) fun x x' ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_mul_le (abs_of_nonneg_le (hp_nonneg x' x (π x)) (hp_bdd x' x (π x))) (hf_bdd x')

/-- Contraction in supremum norm `|policyTransitionOp ν p π f x| ≤ C` when `|f| ≤ C`. -/
theorem abs_policyTransitionOp_le (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {π : X → A} {f : X → ℝ} {b C : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hf_cont : Continuous f) (hf_bdd : ∀ x, |f x| ≤ C)
    (x : X) : |policyTransitionOp ν p π f x| ≤ C := by
  calc
    |policyTransitionOp ν p π f x| ≤ ∫ x', |p x' x (π x) * f x'| ∂ν :=
      abs_integral_le_integral_abs
    _ = ∫ x', p x' x (π x) * |f x'| ∂ν := by
      congr 1 with x'; rw [abs_mul, abs_of_nonneg (hp_nonneg x' x (π x))]
    _ ≤ C := integral_mul_le_of_mass_one ν
      (hp_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
      (fun x' ↦ hp_nonneg x' x (π x)) (hp_mass x (π x)) (fun x' ↦ hp_bdd x' x (π x))
      hf_cont.abs fun x' ↦ (abs_abs (f x')).symm ▸ hf_bdd x'

private theorem policyTransitionOp_iterate_cont_and_bdd (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {π : X → A} {f : X → ℝ} {b C : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hf_cont : Continuous f) (hf_bdd : ∀ x, |f x| ≤ C)
    (t : ℕ) : Continuous ((policyTransitionOp ν p π)^[t] f) ∧
      ∀ x, |(policyTransitionOp ν p π)^[t] f x| ≤ C := by
  induction t with
  | zero => exact ⟨hf_cont, hf_bdd⟩
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨policyTransitionOp_continuous ν hp_cont hπ_cont hp_nonneg hp_bdd ih.1 ih.2,
      abs_policyTransitionOp_le ν hp_cont hp_nonneg hp_mass hp_bdd ih.1 ih.2⟩

/-- Integral kernel representation of `(policyTransitionOp ν p π)^[t + 1] f`. -/
theorem policyTransitionOp_iterate_succ (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {π : X → A} {f : X → ℝ} {b C : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hf_cont : Continuous f) (hf_bdd : ∀ x, |f x| ≤ C)
    (t : ℕ) (x : X) :
    (policyTransitionOp ν p π)^[t + 1] f x =
      ∫ x', stepTransitionDensity ν p π t x x' * f x' ∂ν := by
  induction t generalizing x with
  | zero => simp only [Nat.zero_add, Function.iterate_one, policyTransitionOp_apply,
      stepTransitionDensity_zero]
  | succ t ih =>
    rw [Function.iterate_succ_apply', policyTransitionOp_apply]
    simp_rw [ih, ← integral_const_mul]
    have h_swap : Integrable (Function.uncurry fun y x' ↦
        p y x (π x) * (stepTransitionDensity ν p π t y x' * f x')) (ν.prod ν) :=
      integrable_of_continuous_bdd (ν.prod ν)
        ((hp_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_const))).mul
          ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd t).mul
            (hf_cont.comp continuous_snd))) fun q ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
        exact abs_mul_le (abs_of_nonneg_le (hp_nonneg q.1 x (π x)) (hp_bdd q.1 x (π x)))
          (abs_mul_le (abs_of_nonneg_le (stepTransitionDensity_nonneg ν π hp_nonneg t q.1 q.2)
            (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd t q.1 q.2))
            (hf_bdd q.2))
    rw [integral_integral_swap h_swap]
    simp_rw [← mul_assoc, integral_mul_const, ← stepTransitionDensity_succ]

/-- Expansion of `finiteHorizonValue` as the partial sum of discounted `policyTransitionOp`
iterates. -/
theorem finiteHorizonValue_eq_sum (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) (n : ℕ) (x : X) :
    finiteHorizonValue ν p r γ π n x =
      ∑ t ∈ Finset.range n, γ ^ t * ((policyTransitionOp ν p π)^[t] (fun y ↦ r y (π y)) x) := by
  have hrπ_cont : Continuous (fun y ↦ r y (π y)) := hr_cont.comp (continuous_id.prodMk hπ_cont)
  have hrπ_bdd : ∀ y, |r y (π y)| ≤ b := fun y ↦ hr_bdd y (π y)
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [finiteHorizonValue_succ]
    simp_rw [ih, Finset.mul_sum]
    have h_term_int : ∀ t ∈ Finset.range n, Integrable
        (fun x' ↦ p x' x (π x) *
          (γ ^ t * ((policyTransitionOp ν p π)^[t] (fun y ↦ r y (π y)) x'))) ν := by
      intro t _
      have ht := policyTransitionOp_iterate_cont_and_bdd ν hp_cont hπ_cont hp_nonneg hp_mass
        hp_bdd hrπ_cont hrπ_bdd t
      refine integrable_of_continuous_bdd (C := b * (|γ| ^ t * b)) ν
        ((hp_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).mul
          (continuous_const.mul ht.1)) fun x' ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_mul_le (abs_of_nonneg_le (hp_nonneg x' x (π x)) (hp_bdd x' x (π x)))
        (abs_mul_le (abs_pow γ t ▸ le_rfl) (ht.2 x'))
    rw [integral_finsetSum _ h_term_int]
    have h_sum_eq :
        (∑ t ∈ Finset.range n, ∫ x', p x' x (π x) *
          (γ ^ t * ((policyTransitionOp ν p π)^[t] (fun y ↦ r y (π y)) x')) ∂ν) =
        ∑ t ∈ Finset.range n, γ ^ t *
          ((policyTransitionOp ν p π)^[t + 1] (fun y ↦ r y (π y)) x) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp_rw [mul_left_comm (p _ x (π x)) (γ ^ t), integral_const_mul]
      rw [Function.iterate_succ_apply', policyTransitionOp_apply]
    rw [h_sum_eq, Finset.mul_sum, Finset.sum_range_succ', pow_zero, one_mul,
      Function.iterate_zero_apply, add_comm]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ', mul_assoc]

private theorem abs_finiteHorizonValue_le_sum_abs (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) (n : ℕ) (x : X) :
    |finiteHorizonValue ν p r γ π n x| ≤ ∑ t ∈ Finset.range n, |γ| ^ t * b := by
  rw [finiteHorizonValue_eq_sum ν hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd hr_bdd]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    ((policyTransitionOp_iterate_cont_and_bdd ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd
      (hr_cont.comp (continuous_id.prodMk hπ_cont)) (fun y ↦ hr_bdd y (π y)) t).2 x)
    (pow_nonneg (abs_nonneg γ) t)

/-- Joint continuity of `(θ, x) ↦ finiteHorizonValue ν p r γ (μ θ) n x` on `Θ × X`. -/
theorem finiteHorizonValue_continuous_param {Θ : Type*}
    [TopologicalSpace Θ] [FirstCountableTopology Θ] (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) (n : ℕ) :
    Continuous (fun q : Θ × X ↦ finiteHorizonValue ν p r γ (μ q.1) n q.2) := by
  induction n with
  | zero => simp only [finiteHorizonValue_zero]; exact continuous_const
  | succ n ih =>
    have h_eq : (fun q : Θ × X ↦ finiteHorizonValue ν p r γ (μ q.1) (n + 1) q.2) =
        fun q : Θ × X ↦ r q.2 (μ q.1 q.2) +
          γ * ∫ x', p x' q.2 (μ q.1 q.2) * finiteHorizonValue ν p r γ (μ q.1) n x' ∂ν := by
      ext q; simp
    rw [h_eq]
    refine (hr_cont.comp (continuous_snd.prodMk hμ_cont)).add (continuous_const.mul ?_)
    refine continuous_integral_of_continuous_bdd
      (C := b * ∑ t ∈ Finset.range n, |γ| ^ t * b) ν
      ((hp_cont.comp (continuous_snd.prodMk ((continuous_snd.comp continuous_fst).prodMk
        (hμ_cont.comp continuous_fst)))).mul
        (ih.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))) fun q x' ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_mul_le (abs_of_nonneg_le (hp_nonneg x' q.2 (μ q.1 q.2)) (hp_bdd x' q.2 (μ q.1 q.2)))
      (abs_finiteHorizonValue_le_sum_abs ν hp_cont hr_cont
        (hμ_cont.comp (continuous_const.prodMk continuous_id)) hp_nonneg hp_mass hp_bdd hr_bdd
        n x')

/-- Continuity of `finiteHorizonValue ν p r γ π n` on `X`. -/
theorem finiteHorizonValue_continuous (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) (n : ℕ) :
    Continuous (finiteHorizonValue ν p r γ π n) :=
  (finiteHorizonValue_continuous_param (Θ := Unit) (μ := fun _ ↦ π) ν hp_cont hr_cont
    (hπ_cont.comp continuous_snd) hp_nonneg hp_mass hp_bdd hr_bdd n).comp
      ((continuous_const (y := ())).prodMk continuous_id)

/-- Uniform bound `|finiteHorizonValue ν p r γ π n x| ≤ b / (1 - γ)` for all `n` and `x`. -/
theorem abs_finiteHorizonValue_le (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) (n : ℕ) (x : X) :
    |finiteHorizonValue ν p r γ π n x| ≤ b / (1 - γ) := by
  have hb : 0 ≤ b := (abs_nonneg (r x (π x))).trans (hr_bdd x (π x))
  calc
    |finiteHorizonValue ν p r γ π n x| ≤ ∑ t ∈ Finset.range n, γ ^ t * b := by
      simpa only [abs_of_nonneg hγ₀] using abs_finiteHorizonValue_le_sum_abs (γ := γ) ν hp_cont
        hr_cont hπ_cont hp_nonneg hp_mass hp_bdd hr_bdd n x
    _ ≤ ∑' t : ℕ, γ ^ t * b :=
      ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right b).sum_le_tsum (Finset.range n)
        fun t _ ↦ mul_nonneg (pow_nonneg hγ₀ t) hb
    _ = b / (1 - γ) := by rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁]; ring

/-- Absolute summability of the infinite-horizon discounted return series defining
`stateValue`. -/
theorem summable_stateValue (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) (x : X) :
    Summable (fun t : ℕ ↦ γ ^ t * ((policyTransitionOp ν p π)^[t] (fun y ↦ r y (π y)) x)) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right b) fun t ↦ by
    rw [Real.norm_eq_abs]
    exact abs_mul_le (abs_of_nonneg_le (pow_nonneg hγ₀ t) le_rfl)
      ((policyTransitionOp_iterate_cont_and_bdd ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd
        (hr_cont.comp (continuous_id.prodMk hπ_cont)) (fun y ↦ hr_bdd y (π y)) t).2 x)

/-- Uniform geometric error bound `|stateValue - finiteHorizonValue| ≤ b * γ ^ n / (1 - γ)`. -/
theorem abs_stateValue_sub_finiteHorizonValue_le (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) (n : ℕ) (x : X) :
    |stateValue ν p r γ π x - finiteHorizonValue ν p r γ π n x| ≤ b * γ ^ n / (1 - γ) := by
  have h_sum := summable_stateValue ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass
    hp_bdd hr_bdd x
  rw [stateValue_apply,
    finiteHorizonValue_eq_sum ν hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd hr_bdd,
    ← h_sum.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have h_tail_bdd : ∀ t : ℕ,
      ‖γ ^ (t + n) * ((policyTransitionOp ν p π)^[t + n] (fun y ↦ r y (π y)) x)‖ ≤
        (b * γ ^ n) * γ ^ t := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ (t + n)), pow_add]
    calc
      γ ^ t * γ ^ n * |(policyTransitionOp ν p π)^[t + n] (fun y ↦ r y (π y)) x|
          ≤ γ ^ t * γ ^ n * b := mul_le_mul_of_nonneg_left
        ((policyTransitionOp_iterate_cont_and_bdd ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd
          (hr_cont.comp (continuous_id.prodMk hπ_cont)) (fun y ↦ hr_bdd y (π y)) (t + n)).2 x)
        (mul_nonneg (pow_nonneg hγ₀ t) (pow_nonneg hγ₀ n))
      _ = (b * γ ^ n) * γ ^ t := by ring
  calc
    |∑' t : ℕ, γ ^ (t + n) * ((policyTransitionOp ν p π)^[t + n] (fun y ↦ r y (π y)) x)|
        ≤ ∑' t : ℕ, (b * γ ^ n) * γ ^ t := by
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm ((summable_nat_add_iff n).2 h_sum).norm).trans
        (((summable_nat_add_iff n).2 h_sum).norm.tsum_le_tsum h_tail_bdd
          ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (b * γ ^ n)))
    _ = b * γ ^ n / (1 - γ) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ₁]; ring

/-- Uniform bound `|stateValue ν p r γ π x| ≤ b / (1 - γ)` for all states `x`. -/
theorem abs_stateValue_le (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) (x : X) :
    |stateValue ν p r γ π x| ≤ b / (1 - γ) := by
  simpa using abs_stateValue_sub_finiteHorizonValue_le ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont
    hp_nonneg hp_mass hp_bdd hr_bdd 0 x

/-- Joint continuity of `(θ, x) ↦ stateValue ν p r γ (μ θ) x` on `Θ × X`. -/
theorem stateValue_continuous_param {Θ : Type*}
    [TopologicalSpace Θ] [FirstCountableTopology Θ] (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) :
    Continuous (fun q : Θ × X ↦ stateValue ν p r γ (μ q.1) q.2) := by
  have h_unif : TendstoUniformly
      (fun n (q : Θ × X) ↦ finiteHorizonValue ν p r γ (μ q.1) n q.2)
      (fun q : Θ × X ↦ stateValue ν p r γ (μ q.1) q.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h_lim : Tendsto (fun n : ℕ ↦ b * γ ^ n / (1 - γ)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = b * 0 / (1 - γ) := by ring
      rw [h0]; exact ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).const_mul b).div_const _
    filter_upwards [(tendsto_order.1 h_lim).2 ε hε] with n hn q
    rw [Real.dist_eq]
    exact (abs_stateValue_sub_finiteHorizonValue_le ν hγ₀ hγ₁ hp_cont hr_cont
      (hμ_cont.comp (continuous_const.prodMk continuous_id)) hp_nonneg hp_mass hp_bdd hr_bdd
      n q.2).trans_lt hn
  exact h_unif.continuous (Frequently.of_forall fun n ↦
    finiteHorizonValue_continuous_param ν hp_cont hr_cont hμ_cont hp_nonneg hp_mass
      hp_bdd hr_bdd n)

/-- Continuity of `stateValue ν p r γ π` on `X`. -/
theorem stateValue_continuous (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) :
    Continuous (stateValue ν p r γ π) :=
  (stateValue_continuous_param (Θ := Unit) (μ := fun _ ↦ π) ν hγ₀ hγ₁ hp_cont hr_cont
    (hπ_cont.comp continuous_snd) hp_nonneg hp_mass hp_bdd hr_bdd).comp
      ((continuous_const (y := ())).prodMk continuous_id)

/-- Bellman fixed-point equation `V^π(x) = r(x, π(x)) + γ ∫ p(x' | x, π(x)) V^π(x') dν(x')`. -/
theorem stateValue_bellman_eq (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) (x : X) :
    stateValue ν p r γ π x =
      r x (π x) + γ * ∫ x', p x' x (π x) * stateValue ν p r γ π x' ∂ν := by
  have h_sum := summable_stateValue ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass
    hp_bdd hr_bdd x
  have h_lhs : Tendsto (fun n ↦ finiteHorizonValue ν p r γ π (n + 1) x)
      atTop (𝓝 (stateValue ν p r γ π x)) := by
    simpa only [Function.comp_def, ← finiteHorizonValue_eq_sum ν hp_cont hr_cont hπ_cont
      hp_nonneg hp_mass hp_bdd hr_bdd, stateValue_apply] using
      h_sum.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have h_int_lim : Tendsto
      (fun n ↦ ∫ x', p x' x (π x) * finiteHorizonValue ν p r γ π n x' ∂ν)
      atTop (𝓝 (∫ x', p x' x (π x) * stateValue ν p r γ π x' ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ b * (b / (1 - γ)))
      (fun n ↦ ((hp_cont.comp (continuous_id.prodMk (continuous_const.prodMk
        continuous_const))).mul (finiteHorizonValue_continuous ν hp_cont hr_cont hπ_cont
        hp_nonneg hp_mass hp_bdd hr_bdd n)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Filter.Eventually.of_forall fun x' ↦ ?_)
      (Filter.Eventually.of_forall fun x' ↦ Tendsto.const_mul _ ?_)
    · rw [Real.norm_eq_abs]
      exact abs_mul_le (abs_of_nonneg_le (hp_nonneg x' x (π x)) (hp_bdd x' x (π x)))
        (abs_finiteHorizonValue_le ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass
          hp_bdd hr_bdd n x')
    · simpa only [← finiteHorizonValue_eq_sum ν hp_cont hr_cont hπ_cont hp_nonneg hp_mass
        hp_bdd hr_bdd, stateValue_apply] using
        (summable_stateValue ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass
          hp_bdd hr_bdd x').tendsto_sum_tsum_nat
  have h_rhs : Tendsto (fun n ↦ finiteHorizonValue ν p r γ π (n + 1) x)
      atTop (𝓝 (r x (π x) + γ * ∫ x', p x' x (π x) * stateValue ν p r γ π x' ∂ν)) := by
    simp_rw [finiteHorizonValue_succ]; exact tendsto_const_nhds.add (h_int_lim.const_mul γ)
  exact tendsto_nhds_unique h_lhs h_rhs

/-- Consistency identity `V^π(x) = Q^π(x, π(x))` relating `stateValue` and `actionValue`. -/
theorem stateValue_eq_actionValue (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) (x : X) :
    stateValue ν p r γ π x = actionValue ν p r γ π x (π x) :=
  stateValue_bellman_eq ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd hr_bdd x

/-- Representation of `performanceObjective` as the integral of reward against
`discountedOccupancyDensity`. -/
theorem performanceObjective_eq_integral_occupancy (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hp₁_cont : Continuous p₁)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1) (hp₁_bdd : ∀ x, p₁ x ≤ b)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) :
    performanceObjective ν p₁ p r γ π =
      ∫ x, discountedOccupancyDensity ν p₁ p γ π x * r x (π x) ∂ν := by
  have hrπ_cont : Continuous (fun y ↦ r y (π y)) := hr_cont.comp (continuous_id.prodMk hπ_cont)
  have hrπ_bdd : ∀ y, |r y (π y)| ≤ b := fun y ↦ hr_bdd y (π y)
  rw [performanceObjective_apply]
  simp_rw [stateValue_apply, ← tsum_mul_left]
  have hF1_int : ∀ t : ℕ, Integrable
      (fun x ↦ p₁ x * (γ ^ t * ((policyTransitionOp ν p π)^[t] (fun y ↦ r y (π y)) x))) ν := by
    intro t
    have ht := policyTransitionOp_iterate_cont_and_bdd ν hp_cont hπ_cont hp_nonneg hp_mass
      hp_bdd hrπ_cont hrπ_bdd t
    exact integrable_of_continuous_bdd ν (hp₁_cont.mul (continuous_const.mul ht.1)) fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_mul_le (abs_of_nonneg_le (hp₁_nonneg x) (hp₁_bdd x))
        (abs_mul_le (abs_of_nonneg_le (pow_nonneg hγ₀ t) le_rfl) (ht.2 x))
  have hF1_sum : Summable fun t : ℕ ↦
      ∫ x, ‖p₁ x * (γ ^ t * ((policyTransitionOp ν p π)^[t] (fun y ↦ r y (π y)) x))‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_) ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right b)
    have ht := policyTransitionOp_iterate_cont_and_bdd ν hp_cont hπ_cont hp_nonneg hp_mass
      hp_bdd hrπ_cont hrπ_bdd t
    have h_eq : (fun x ↦ ‖p₁ x * (γ ^ t *
        ((policyTransitionOp ν p π)^[t] (fun y ↦ r y (π y)) x))‖) =
        fun x ↦ γ ^ t * (p₁ x * |(policyTransitionOp ν p π)^[t] (fun y ↦ r y (π y)) x|) :=
      funext fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp₁_nonneg x),
          abs_of_nonneg (pow_nonneg hγ₀ t)]; ring
    rw [h_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_mul_le_of_mass_one (C := b) ν hp₁_cont hp₁_nonneg
      hp₁_mass hp₁_bdd ht.1.abs fun x ↦ by rw [abs_abs]; exact ht.2 x) (pow_nonneg hγ₀ t)
  rw [← integral_tsum_of_summable_integral_norm hF1_int hF1_sum]
  have h_step_eq : ∀ t : ℕ,
      (∫ x, p₁ x * (γ ^ t * ((policyTransitionOp ν p π)^[t] (fun y ↦ r y (π y)) x)) ∂ν) =
      ∫ x', γ ^ t * marginalStateDensity ν p₁ p π t x' * r x' (π x') ∂ν := by
    intro t
    simp_rw [mul_left_comm (p₁ _) (γ ^ t), integral_const_mul, mul_assoc (γ ^ t),
      integral_const_mul]
    congr 1
    cases t with
    | zero => simp only [Function.iterate_zero_apply, marginalStateDensity_zero]
    | succ k =>
      simp_rw [policyTransitionOp_iterate_succ ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd
        hrπ_cont hrπ_bdd k, ← integral_const_mul]
      have h_swap : Integrable (Function.uncurry fun x x' ↦
          p₁ x * (stepTransitionDensity ν p π k x x' * r x' (π x'))) (ν.prod ν) :=
        integrable_of_continuous_bdd (ν.prod ν)
          ((hp₁_cont.comp continuous_fst).mul
            ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).mul
              (hrπ_cont.comp continuous_snd))) fun q ↦ by
          rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
          exact abs_mul_le (abs_of_nonneg_le (hp₁_nonneg q.1) (hp₁_bdd q.1))
            (abs_mul_le (abs_of_nonneg_le (stepTransitionDensity_nonneg ν π hp_nonneg k q.1 q.2)
              (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k q.1 q.2))
              (hrπ_bdd q.2))
      rw [integral_integral_swap h_swap]
      simp_rw [← mul_assoc, integral_mul_const, ← marginalStateDensity_succ]
  simp_rw [h_step_eq]
  have hF2_int : ∀ t : ℕ, Integrable
      (fun x' ↦ γ ^ t * marginalStateDensity ν p₁ p π t x' * r x' (π x')) ν :=
    fun t ↦ integrable_of_continuous_bdd ν
      ((continuous_const.mul (marginalStateDensity_continuous ν hp₁_cont hp_cont hπ_cont
        hp₁_nonneg hp₁_bdd hp_nonneg hp_mass hp_bdd t)).mul hrπ_cont) fun x' ↦ by
      rw [Real.norm_eq_abs]
      exact abs_mul_le (abs_mul_le (abs_of_nonneg_le (pow_nonneg hγ₀ t) le_rfl)
        (abs_of_nonneg_le (marginalStateDensity_nonneg ν π hp₁_nonneg hp_nonneg t x')
          (marginalStateDensity_le ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass hp₁_bdd
            hp_nonneg hp_mass hp_bdd t x'))) (hrπ_bdd x')
  have hF2_sum : Summable fun t : ℕ ↦
      ∫ x', ‖γ ^ t * marginalStateDensity ν p₁ p π t x' * r x' (π x')‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_) ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right b)
    have h_eq : (fun x' ↦ ‖γ ^ t * marginalStateDensity ν p₁ p π t x' * r x' (π x')‖) =
        fun x' ↦ γ ^ t * (marginalStateDensity ν p₁ p π t x' * |r x' (π x')|) :=
      funext fun x' ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t),
          abs_of_nonneg (marginalStateDensity_nonneg ν π hp₁_nonneg hp_nonneg t x'), mul_assoc]
    rw [h_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_mul_le_of_mass_one (C := b) ν
        (marginalStateDensity_continuous ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_bdd
          hp_nonneg hp_mass hp_bdd t)
        (marginalStateDensity_nonneg ν π hp₁_nonneg hp_nonneg t)
        (integral_marginalStateDensity ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass hp₁_bdd
          hp_nonneg hp_mass hp_bdd t)
        (marginalStateDensity_le ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass hp₁_bdd
          hp_nonneg hp_mass hp_bdd t)
        hrπ_cont.abs fun x' ↦ by rw [abs_abs]; exact hrπ_bdd x') (pow_nonneg hγ₀ t)
  rw [integral_tsum_of_summable_integral_norm hF2_int hF2_sum]
  congr 1 with x'
  rw [tsum_mul_right, discountedOccupancyDensity_apply]

/-- Expectation representation `J(π) = ∫ x, r(x, π(x)) d(occupancyMeasure ν p₁ p γ π)(x)`. -/
theorem performanceObjective_eq_expectation_occupancyMeasure (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hp₁_cont : Continuous p₁)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1) (hp₁_bdd : ∀ x, p₁ x ≤ b)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b) :
    performanceObjective ν p₁ p r γ π =
      ∫ x, r x (π x) ∂(occupancyMeasure ν p₁ p γ π) := by
  rw [integral_occupancyMeasure ν hγ₀ hγ₁ hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass hp₁_bdd
    hp_nonneg hp_mass hp_bdd]
  simp_rw [smul_eq_mul]
  exact performanceObjective_eq_integral_occupancy ν hγ₀ hγ₁ hp₁_cont hp_cont hr_cont hπ_cont
    hp₁_nonneg hp₁_mass hp₁_bdd hp_nonneg hp_mass hp_bdd hr_bdd

end AnalyticMDP

/-! ### Fréchet Derivative, Bound, and Joint Continuity of Action Value -/

section ActionDerivative

variable {X A : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]

private theorem hasFDerivAt_bellmanBackup (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {v : X → ℝ} {γ b M L : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_bdd : ∀ x' x a, p x' x a ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L)
    (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hv_cont : Continuous v) (hv_bdd : ∀ x', |v x'| ≤ M) (x : X) (a : A) :
    HasFDerivAt (fun a' ↦ r x a' + γ * ∫ x', p x' x a' * v x' ∂ν)
      (fderiv ℝ (r x) a + γ • ∫ x', v x' • fderiv ℝ (p x' x) a ∂ν) a := by
  have hM : 0 ≤ M := (abs_nonneg (v x)).trans (hv_bdd x)
  have h_int_deriv : HasFDerivAt (fun a' ↦ ∫ x', p x' x a' * v x' ∂ν)
      (∫ x', v x' • fderiv ℝ (p x' x) a ∂ν) a := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun a' x' ↦ v x' • fderiv ℝ (p x' x) a') (bound := fun _ ↦ M * L)
      (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun _ ↦
        ((hp_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).mul
          hv_cont).aestronglyMeasurable)
      (integrable_of_continuous_bdd ν
        ((hp_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).mul
          hv_cont) fun x' ↦ by
        rw [Real.norm_eq_abs]
        exact abs_mul_le (abs_of_nonneg_le (hp_nonneg x' x a) (hp_bdd x' x a)) (hv_bdd x'))
      ((hv_cont.smul (hp_fderiv_cont.comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x' a' _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hv_bdd x') (hp_fderiv_bdd x' x a') (norm_nonneg _) hM)
      (integrable_const (M * L)) (Filter.Eventually.of_forall fun x' a' _ ↦ ?_)
    have h_eq : (fun a'' ↦ p x' x a'' * v x') = fun a'' ↦ v x' * p x' x a'' :=
      funext fun _ ↦ mul_comm _ _
    rw [h_eq]
    exact (hp_diff x' x a').hasFDerivAt.const_mul (v x')
  exact (hr_diff x a).hasFDerivAt.add (h_int_deriv.const_mul γ)

/-- Action Fréchet derivative of the `n`-step finite-horizon state-action backup. -/
theorem hasFDerivAt_finiteHorizonActionValue (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b L : ℝ}
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L)
    (hr_diff : ∀ x, Differentiable ℝ (r x)) (n : ℕ) (x : X) (a : A) :
    HasFDerivAt (fun a' ↦ r x a' + γ * ∫ x', p x' x a' * finiteHorizonValue ν p r γ π n x' ∂ν)
      (fderiv ℝ (r x) a +
        γ • ∫ x', finiteHorizonValue ν p r γ π n x' • fderiv ℝ (p x' x) a ∂ν) a :=
  hasFDerivAt_bellmanBackup ν hp_cont hp_nonneg hp_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd
    hr_diff (finiteHorizonValue_continuous ν hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd
      hr_bdd n)
    (abs_finiteHorizonValue_le_sum_abs ν hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd
      hr_bdd n) x a

/-- Existence and Leibniz integral formula for the Fréchet derivative of `actionValue` wrt `a`. -/
theorem hasFDerivAt_actionValue (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b L : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L)
    (hr_diff : ∀ x, Differentiable ℝ (r x)) (x : X) (a : A) :
    HasFDerivAt (actionValue ν p r γ π x)
      (fderiv ℝ (r x) a + γ • ∫ x', stateValue ν p r γ π x' • fderiv ℝ (p x' x) a ∂ν) a := by
  rw [actionValue_def]
  exact hasFDerivAt_bellmanBackup ν hp_cont hp_nonneg hp_bdd hp_diff hp_fderiv_cont
    hp_fderiv_bdd hr_diff
    (stateValue_continuous ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd hr_bdd)
    (abs_stateValue_le ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd hr_bdd) x a

/-- Differentiability of `actionValue ν p r γ π x : A → ℝ` at every state `x`. -/
theorem differentiable_actionValue (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b L : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L)
    (hr_diff : ∀ x, Differentiable ℝ (r x)) (x : X) :
    Differentiable ℝ (actionValue ν p r γ π x) :=
  fun a ↦ (hasFDerivAt_actionValue ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd
    hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff x a).differentiableAt

/-- Explicit formula for `fderiv ℝ (actionValue ν p r γ π x) a`. -/
theorem fderiv_actionValue (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b L : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L)
    (hr_diff : ∀ x, Differentiable ℝ (r x)) (x : X) (a : A) :
    fderiv ℝ (actionValue ν p r γ π x) a =
      fderiv ℝ (r x) a + γ • ∫ x', stateValue ν p r γ π x' • fderiv ℝ (p x' x) a ∂ν :=
  (hasFDerivAt_actionValue ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd
    hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff x a).fderiv

/-- Uniform operator-norm bound on `fderiv ℝ (actionValue ν p r γ π x) a`. -/
theorem norm_fderiv_actionValue_le (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {π : X → A} {γ b L : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hπ_cont : Continuous π)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L)
    (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L) (x : X) (a : A) :
    ‖fderiv ℝ (actionValue ν p r γ π x) a‖ ≤
      L + γ * ν.real Set.univ * (b / (1 - γ)) * L := by
  have hb : 0 ≤ b := (abs_nonneg (r x a)).trans (hr_bdd x a)
  have hM : 0 ≤ b / (1 - γ) := div_nonneg hb (sub_pos.mpr hγ₁).le
  rw [fderiv_actionValue ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd hr_bdd
    hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff x a]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hγ₀]
  have h_int_le : ‖∫ x', stateValue ν p r γ π x' • fderiv ℝ (p x' x) a ∂ν‖ ≤
      (b / (1 - γ) * L) * ν.real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x' ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul
        (abs_stateValue_le ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass hp_bdd hr_bdd x')
        (hp_fderiv_bdd x' x a) (norm_nonneg _) hM)
  calc
    ‖fderiv ℝ (r x) a‖ + γ * ‖∫ x', stateValue ν p r γ π x' • fderiv ℝ (p x' x) a ∂ν‖
        ≤ L + γ * ((b / (1 - γ) * L) * ν.real Set.univ) :=
      add_le_add (hr_fderiv_bdd x a) (mul_le_mul_of_nonneg_left h_int_le hγ₀)
    _ = L + γ * ν.real Set.univ * (b / (1 - γ)) * L := by ring

/-- Joint continuity of `(θ, x, a) ↦ fderiv ℝ (actionValue ν p r γ (μ θ) x) a` on `Θ × X × A`. -/
theorem continuous_fderiv_actionValue_param {Θ : Type*}
    [TopologicalSpace Θ] [FirstCountableTopology Θ] (ν : Measure X) [IsFiniteMeasure ν]
    {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L)
    (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2)) :
    Continuous (fun q : Θ × X × A ↦ fderiv ℝ (actionValue ν p r γ (μ q.1) q.2.1) q.2.2) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact continuous_iff_continuousAt.mpr fun q ↦ hX.elim q.2.1
  · obtain ⟨x₀⟩ := hX
    have hM : 0 ≤ b / (1 - γ) :=
      div_nonneg ((abs_nonneg (r x₀ 0)).trans (hr_bdd x₀ 0)) (sub_pos.mpr hγ₁).le
    have h_eq : (fun q : Θ × X × A ↦ fderiv ℝ (actionValue ν p r γ (μ q.1) q.2.1) q.2.2) =
        fun q : Θ × X × A ↦ fderiv ℝ (r q.2.1) q.2.2 +
          γ • ∫ x', stateValue ν p r γ (μ q.1) x' • fderiv ℝ (p x' q.2.1) q.2.2 ∂ν :=
      funext fun q ↦ fderiv_actionValue ν hγ₀ hγ₁ hp_cont hr_cont
        (hμ_cont.comp (continuous_const.prodMk continuous_id)) hp_nonneg hp_mass hp_bdd hr_bdd
        hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff q.2.1 q.2.2
    rw [h_eq]
    refine (hr_fderiv_cont.comp continuous_snd).add (Continuous.const_smul ?_ γ)
    refine continuous_integral_of_continuous_bdd (C := b / (1 - γ) * L) ν
      (((stateValue_continuous_param ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
        hp_bdd hr_bdd).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).smul
        (hp_fderiv_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
      fun q x' ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul
      (abs_stateValue_le ν hγ₀ hγ₁ hp_cont hr_cont
        (hμ_cont.comp (continuous_const.prodMk continuous_id)) hp_nonneg hp_mass hp_bdd hr_bdd x')
      (hp_fderiv_bdd x' q.2.1 q.2.2) (norm_nonneg _) hM

end ActionDerivative

end Papers.arxiv_2510_03360

end
