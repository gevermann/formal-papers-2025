module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Yang, Bo Dai, Lin Xiao, Yuejie Chi,
   "Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for
   Sample-Efficient Online RL", arXiv:2506.22401 (v1), https://arxiv.org/abs/2506.22401.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Discounted Infinite-Horizon MDPs, Geometric-Horizon Sampling, and Primal-Dual VAC

This module formalizes the infinite-horizon discounted Markov decision process foundations,
geometric-horizon visitation sampler, Bellman consistency and optimality theory, primal-dual
Lagrangian reparameterization, and empirical Value-Incentivized Actor-Critic (VAC) algorithm from
`arXiv:2506.22401v1` under standard Lean axioms.

## Source correspondence

- `onlineRL_infinite.tex` §4 (`sec:onlineRL_infinite`, lines 5–98): `DiscountedMDP`, `eq:V`,
  `eq:Q`, visitation law, `eq:lp_opt`, `eq:Q2_Lagrangian`, `eq:max_Q_pi`, `eq:V_f`, `eq:loss`,
  `eq:max_Q_pi_sample`, Algorithm 2 (`alg:Q_opt`), and Algorithm 3 (`alg:sample`).
- `appendix_proof_RL_infinite.tex` (`eq:P^pi_f`, `eq:V_diff_t_infinite`, `eq:ell`, `eq:l`,
  `eq:l_f_Pf`, `eq:l_diff`, `eq:ineq_sum_X`, `eq:V_f-V`): Bellman operator, squared Bellman error,
  temporal-difference residual identities, empirical loss bound, and discounted value unrolling.
-/

public section
noncomputable section

namespace Papers.arxiv_2506_22401

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Discounted Infinite-Horizon MDPs and Geometric Stopping Law -/

/-- Infinite-horizon discounted Markov decision process `(S, A, P, r, γ)` with measurable spaces
`S` and `A`, Markov kernel `P : S × A → Δ(S)`, measurable reward `r : S × A → [0, 1]`, and
discount factor `γ ∈ [0, 1)`. -/
structure DiscountedMDP (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  /-- Stationary Markov transition kernel `P : S × A → Δ(S)`. -/
  P : Kernel (S × A) S
  /-- `P` is a Markov kernel. -/
  isMarkov : IsMarkovKernel P
  /-- Stationary reward function `r : S × A → [0, 1]`. -/
  r : S × A → ℝ
  /-- `r` is measurable. -/
  measurable_r : Measurable r
  /-- Rewards are nonnegative. -/
  r_nonneg : ∀ sa, 0 ≤ r sa
  /-- Rewards are bounded above by `1`. -/
  r_le_one : ∀ sa, r sa ≤ 1
  /-- Discount factor `γ ∈ [0, 1)`. -/
  γ : ℝ
  /-- Discount factor is nonnegative. -/
  γ_nonneg : 0 ≤ γ
  /-- Discount factor is strictly less than `1`. -/
  γ_lt_one : γ < 1

section BasicMDP
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

instance DiscountedMDP.instIsMarkovKernelP (M : DiscountedMDP S A) : IsMarkovKernel M.P :=
  M.isMarkov
theorem DiscountedMDP.one_sub_γ_pos (M : DiscountedMDP S A) : 0 < 1 - M.γ :=
  sub_pos.mpr M.γ_lt_one
theorem DiscountedMDP.one_sub_γ_ne_zero (M : DiscountedMDP S A) : 1 - M.γ ≠ 0 :=
  M.one_sub_γ_pos.ne'
theorem DiscountedMDP.abs_r_le_one (M : DiscountedMDP S A) (sa : S × A) : |M.r sa| ≤ 1 :=
  abs_le.mpr ⟨by linarith [M.r_nonneg sa], M.r_le_one sa⟩

private theorem DiscountedMDP.discount_weight_nonneg (M : DiscountedMDP S A) (h : ℕ) :
    0 ≤ (1 - M.γ) * M.γ ^ h := mul_nonneg M.one_sub_γ_pos.le (pow_nonneg M.γ_nonneg h)
private theorem DiscountedMDP.hasSum_discount_weights (M : DiscountedMDP S A) :
    HasSum (fun h : ℕ ↦ (1 - M.γ) * M.γ ^ h) 1 := by
  have hgeom := (hasSum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).mul_left (1 - M.γ)
  rwa [mul_inv_cancel₀ M.one_sub_γ_ne_zero] at hgeom
private theorem DiscountedMDP.tsum_ofReal_discount_weights (M : DiscountedMDP S A) :
    (∑' h : ℕ, ENNReal.ofReal ((1 - M.γ) * M.γ ^ h)) = 1 := by
  have hsum := M.hasSum_discount_weights
  rw [← ENNReal.ofReal_tsum_of_nonneg M.discount_weight_nonneg hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

/-- Geometric stopping-step law on `ℕ` assigning mass `(1 - γ) γ^h` to step `h`. -/
def geometricStopMeasure (M : DiscountedMDP S A) : Measure ℕ :=
  Measure.sum fun h : ℕ ↦ ENNReal.ofReal ((1 - M.γ) * M.γ ^ h) • Measure.dirac h
theorem geometricStopMeasure_def (M : DiscountedMDP S A) : geometricStopMeasure M =
    Measure.sum fun h : ℕ ↦ ENNReal.ofReal ((1 - M.γ) * M.γ ^ h) • Measure.dirac h := by rfl
instance instIsProbabilityMeasureGeometricStopMeasure (M : DiscountedMDP S A) :
    IsProbabilityMeasure (geometricStopMeasure M) where
  measure_univ := by
    rw [geometricStopMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp [M.tsum_ofReal_discount_weights]

/-- Expected number of transition steps `𝔼[h + 1]` under `geometricStopMeasure M` equals
`1 / (1 - γ)`. -/
theorem integral_geometricStopMeasure_add_one (M : DiscountedMDP S A) :
    ∫ h : ℕ, ((h : ℝ) + 1) ∂(geometricStopMeasure M) = 1 / (1 - M.γ) := by
  rw [geometricStopMeasure_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  have hnorm : ‖M.γ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg M.γ_nonneg]; exact M.γ_lt_one
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 := hasSum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one
  have hcomb : HasSum (fun h : ℕ ↦ (ENNReal.ofReal ((1 - M.γ) * M.γ ^ h)).toReal • ((h : ℝ) + 1))
      ((1 - M.γ) * (M.γ / (1 - M.γ) ^ 2 + (1 - M.γ)⁻¹)) := by
    refine ((h1.add h2).mul_left (1 - M.γ)).congr_fun fun h ↦ ?_
    rw [ENNReal.toReal_ofReal (M.discount_weight_nonneg h), smul_eq_mul]; ring
  rw [hcomb.tsum_eq]; have hne := M.one_sub_γ_ne_zero; field_simp; ring

/-- Pointwise temporal-difference residual `r(s, a) + γ f(s', a') - f'(s, a)` for transition
tuple `ξ = ((s, a), s')` and next action `a'`. -/
def discountedTDResidual (M : DiscountedMDP S A) (f f' : S × A → ℝ) (ξ : (S × A) × S) (a' : A) :
    ℝ := M.r ξ.1 + M.γ * f (ξ.2, a') - f' ξ.1
theorem discountedTDResidual_def (M : DiscountedMDP S A) (f f' : S × A → ℝ) :
    discountedTDResidual M f f' = fun ξ a' ↦ M.r ξ.1 + M.γ * f (ξ.2, a') - f' ξ.1 := by rfl
@[simp, grind =]
theorem discountedTDResidual_apply (M : DiscountedMDP S A) (f f' : S × A → ℝ) (ξ : (S × A) × S)
    (a' : A) : discountedTDResidual M f f' ξ a' = M.r ξ.1 + M.γ * f (ξ.2, a') - f' ξ.1 := by rfl

end BasicMDP

private theorem integrable_of_measurable_bounded {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) (hbdd : ∃ C, ∀ x, |g x| ≤ C) :
    Integrable g μ := by
  rcases hbdd with ⟨C, hC⟩
  exact Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-! ### 2. Stationary Policies, Transition Kernels, Visitation, and Geometric Sampler -/

/-- Stationary policy `π : S → A → ℝ` assigning measurably in `s` a simplex weight over `A`. -/
def IsStationaryPolicy {S A : Type*} [MeasurableSpace S] [Fintype A] (π : S → A → ℝ) : Prop :=
  (∀ a, Measurable (fun s ↦ π s a)) ∧ ∀ s, (univ : Finset A).IsSimplexWeightOn (π s)
theorem isStationaryPolicy_def {S A : Type*} [MeasurableSpace S] [Fintype A] (π : S → A → ℝ) :
    IsStationaryPolicy π =
      ((∀ a, Measurable (fun s ↦ π s a)) ∧ ∀ s, (univ : Finset A).IsSimplexWeightOn (π s)) := by
  rfl
@[grind =]
theorem isStationaryPolicy_iff {S A : Type*} [MeasurableSpace S] [Fintype A] {π : S → A → ℝ} :
    IsStationaryPolicy π ↔
      (∀ a, Measurable (fun s ↦ π s a)) ∧ ∀ s, (univ : Finset A).IsSimplexWeightOn (π s) := by rfl

/-- Space `Π = Δ(A)^S` of all measurable stationary policies. -/
@[expose]
def stationaryPolicySpace (S A : Type*) [MeasurableSpace S] [Fintype A] : Set (S → A → ℝ) :=
  {π | IsStationaryPolicy π}
theorem stationaryPolicySpace_def (S A : Type*) [MeasurableSpace S] [Fintype A] :
    stationaryPolicySpace S A = {π | IsStationaryPolicy π} := by rfl
@[simp, grind =]
theorem mem_stationaryPolicySpace_iff {S A : Type*} [MeasurableSpace S] [Fintype A]
    {π : S → A → ℝ} : π ∈ stationaryPolicySpace S A ↔ IsStationaryPolicy π := by rfl

section PolicyAndProxyV
variable {S A : Type*} [Fintype A]

/-- Proxy state value function `V^π_f(s) = ∑_a π(a | s) f(s, a)` for `f : S × A → ℝ` and `π`. -/
def discountedProxyV (f : S × A → ℝ) (π : S → A → ℝ) (s : S) : ℝ := ∑ a : A, π s a * f (s, a)
theorem discountedProxyV_def (f : S × A → ℝ) (π : S → A → ℝ) :
    discountedProxyV f π = fun s ↦ ∑ a : A, π s a * f (s, a) := by rfl
@[simp, grind =]
theorem discountedProxyV_apply (f : S × A → ℝ) (π : S → A → ℝ) (s : S) :
    discountedProxyV f π s = ∑ a : A, π s a * f (s, a) := by rfl

variable [MeasurableSpace S] {π : S → A → ℝ}

theorem IsStationaryPolicy.measurable (hπ : IsStationaryPolicy π) (a : A) :
    Measurable (fun s ↦ π s a) := (isStationaryPolicy_iff.mp hπ).1 a
theorem IsStationaryPolicy.isSimplexWeightOn (hπ : IsStationaryPolicy π) (s : S) :
    (univ : Finset A).IsSimplexWeightOn (π s) := (isStationaryPolicy_iff.mp hπ).2 s
theorem IsStationaryPolicy.nonneg (hπ : IsStationaryPolicy π) (s : S) (a : A) : 0 ≤ π s a :=
  (hπ.isSimplexWeightOn s).1 a (mem_univ a)
theorem IsStationaryPolicy.sum_eq_one (hπ : IsStationaryPolicy π) (s : S) : ∑ a : A, π s a = 1 :=
  (hπ.isSimplexWeightOn s).2
theorem IsStationaryPolicy.le_one (hπ : IsStationaryPolicy π) (s : S) (a : A) : π s a ≤ 1 := by
  rw [← hπ.sum_eq_one s]; exact single_le_sum (fun a' _ ↦ hπ.nonneg s a') (mem_univ a)

theorem abs_discountedProxyV_le {f : S × A → ℝ} (hπ : IsStationaryPolicy π) {C : ℝ} {s : S}
    (hC : ∀ a, |f (s, a)| ≤ C) : |discountedProxyV f π s| ≤ C := by
  calc
    |discountedProxyV f π s| ≤ ∑ a : A, |π s a * f (s, a)| := by
      rw [discountedProxyV_apply]; exact abs_sum_le_sum_abs _ _
    _ = ∑ a : A, π s a * |f (s, a)| :=
      sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg (hπ.nonneg s a)]
    _ ≤ ∑ a : A, π s a * C :=
      sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hC a) (hπ.nonneg s a)
    _ = C := by rw [← sum_mul, hπ.sum_eq_one s, one_mul]

/-- Initial-distribution proxy value `V^π_f(ρ) = ∫ s, V^π_f(s) ∂ρ`. -/
def discountedProxyVInit (ρ : Measure S) (f : S × A → ℝ) (π : S → A → ℝ) : ℝ :=
  ∫ s, discountedProxyV f π s ∂ρ
theorem discountedProxyVInit_def (ρ : Measure S) (f : S × A → ℝ) (π : S → A → ℝ) :
    discountedProxyVInit ρ f π = ∫ s, discountedProxyV f π s ∂ρ := by rfl
@[simp, grind =]
theorem discountedProxyVInit_apply (ρ : Measure S) (f : S × A → ℝ) (π : S → A → ℝ) :
    discountedProxyVInit ρ f π = ∫ s, (∑ a : A, π s a * f (s, a)) ∂ρ := by rfl

end PolicyAndProxyV

section KernelsAndSampler
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A]

private theorem measurable_stationaryStateAction_fun {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    Measurable (fun s : S ↦ ∑ a : A, ENNReal.ofReal (π s a) • Measure.dirac (s, a)) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have h_eq : (fun s : S ↦ (∑ a : A, ENNReal.ofReal (π s a) • Measure.dirac (s, a)) E) =
      fun s : S ↦ ∑ a : A, ENNReal.ofReal (π s a) * Measure.dirac (s, a) E := by
    ext s; simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [h_eq]
  refine Finset.measurable_sum univ fun a _ ↦ ((hπ.measurable a).ennreal_ofReal).mul ?_
  have h_dirac : (fun s : S ↦ Measure.dirac (s, a) E) =
      ((fun s : S ↦ (s, a)) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext s; rw [Measure.dirac_apply' (s, a) hE]; rfl
  rw [h_dirac]; exact measurable_const.indicator ((measurable_id.prodMk measurable_const) hE)

/-- Markov kernel `S → Δ(S × A)` pairing state `s` with policy-sampled action `a ~ π(· | s)`. -/
def stationaryStateActionKernel (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    Kernel S (S × A) where
  toFun s := ∑ a : A, ENNReal.ofReal (π s a) • Measure.dirac (s, a)
  measurable' := measurable_stationaryStateAction_fun hπ
@[simp, grind =]
theorem stationaryStateActionKernel_apply (π : S → A → ℝ) (hπ : IsStationaryPolicy π) (s : S) :
    stationaryStateActionKernel π hπ s =
      ∑ a : A, ENNReal.ofReal (π s a) • Measure.dirac (s, a) := by rfl
instance instIsMarkovKernelStationaryStateActionKernel (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) : IsMarkovKernel (stationaryStateActionKernel π hπ) where
  isProbabilityMeasure s := ⟨by
    simp [stationaryStateActionKernel_apply, sum_apply,
      ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hπ.nonneg s a), hπ.sum_eq_one s]⟩

/-- Induced homogeneous state-action transition kernel `stationaryStateActionKernel π hπ ∘ₖ M.P`.
-/
def saTransitionKernel (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    Kernel (S × A) (S × A) := stationaryStateActionKernel π hπ ∘ₖ M.P
theorem saTransitionKernel_def (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) :
    saTransitionKernel M π hπ = stationaryStateActionKernel π hπ ∘ₖ M.P := by rfl
instance instIsMarkovKernelSaTransitionKernel (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) : IsMarkovKernel (saTransitionKernel M π hπ) := by
  rw [saTransitionKernel_def]; infer_instance

private theorem isMarkovKernel_pow {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    [IsMarkovKernel κ] : ∀ n : ℕ, IsMarkovKernel (κ ^ n)
  | 0 => by change IsMarkovKernel Kernel.id; infer_instance
  | n + 1 => by rw [Kernel.pow_add, pow_one]; have := isMarkovKernel_pow κ n; infer_instance
instance instIsMarkovKernelSaTransitionKernelPow (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) (n : ℕ) : IsMarkovKernel ((saTransitionKernel M π hπ) ^ n) :=
  isMarkovKernel_pow (saTransitionKernel M π hπ) n

/-- Infinite-horizon state-action trajectory law on `ℕ → S × A` starting at `sa₀`. -/
def discountedTrajectoryLaw (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π)
    (sa₀ : S × A) : Measure (ℕ → S × A) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac sa₀) (saTransitionKernel M π hπ)
theorem discountedTrajectoryLaw_def (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) (sa₀ : S × A) : discountedTrajectoryLaw M π hπ sa₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac sa₀) (saTransitionKernel M π hπ) := by rfl
instance instIsProbabilityMeasureDiscountedTrajectoryLaw (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) (sa₀ : S × A) :
    IsProbabilityMeasure (discountedTrajectoryLaw M π hπ sa₀) := by
  rw [discountedTrajectoryLaw_def]; infer_instance

/-- Initial state-action measure on `S × A` induced by `s₀ ~ ρ` and `a₀ ~ π(· | s₀)`. -/
def initStateActionMeasure (ρ : Measure S) (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    Measure (S × A) := stationaryStateActionKernel π hπ ∘ₘ ρ
theorem initStateActionMeasure_def (ρ : Measure S) (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    initStateActionMeasure ρ π hπ = stationaryStateActionKernel π hπ ∘ₘ ρ := by rfl
instance instSFiniteInitStateActionMeasure (ρ : Measure S) [SFinite ρ] (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) : SFinite (initStateActionMeasure ρ π hπ) := by
  rw [initStateActionMeasure_def]; infer_instance
instance instIsFiniteMeasureInitStateActionMeasure (ρ : Measure S) [IsFiniteMeasure ρ]
    (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    IsFiniteMeasure (initStateActionMeasure ρ π hπ) := by
  rw [initStateActionMeasure_def]; infer_instance
instance instIsProbabilityMeasureInitStateActionMeasure (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    IsProbabilityMeasure (initStateActionMeasure ρ π hπ) := by
  rw [initStateActionMeasure_def]; infer_instance

/-- Discounted state-action visitation measure `d^π_ρ` on `S × A`. -/
def discountedVisitationMeasure (M : DiscountedMDP S A) (ρ : Measure S) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) : Measure (S × A) :=
  Measure.sum fun h : ℕ ↦ ENNReal.ofReal ((1 - M.γ) * M.γ ^ h) •
    (((saTransitionKernel M π hπ) ^ h) ∘ₘ initStateActionMeasure ρ π hπ)
theorem discountedVisitationMeasure_def (M : DiscountedMDP S A) (ρ : Measure S) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) : discountedVisitationMeasure M ρ π hπ = Measure.sum fun h : ℕ ↦
      ENNReal.ofReal ((1 - M.γ) * M.γ ^ h) •
        (((saTransitionKernel M π hπ) ^ h) ∘ₘ initStateActionMeasure ρ π hπ) := by rfl
instance instSFiniteDiscountedVisitationMeasure (M : DiscountedMDP S A) (ρ : Measure S)
    [SFinite ρ] (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    SFinite (discountedVisitationMeasure M ρ π hπ) := by
  rw [discountedVisitationMeasure_def]; infer_instance
instance instIsProbabilityMeasureDiscountedVisitationMeasure (M : DiscountedMDP S A)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    IsProbabilityMeasure (discountedVisitationMeasure M ρ π hπ) where
  measure_univ := by
    rw [discountedVisitationMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp [M.tsum_ofReal_discount_weights]

/-- Integral of any bounded measurable `g : S × A → ℝ` against `discountedVisitationMeasure`. -/
theorem integral_discountedVisitationMeasure (M : DiscountedMDP S A) (ρ : Measure S)
    [IsProbabilityMeasure ρ] (π : S → A → ℝ) (hπ : IsStationaryPolicy π) {g : S × A → ℝ}
    (hg : Measurable g) (hbdd : ∃ C, ∀ sa, |g sa| ≤ C) :
    ∫ sa, g sa ∂(discountedVisitationMeasure M ρ π hπ) = (1 - M.γ) * ∑' h : ℕ, M.γ ^ h *
      ∫ sa, g sa ∂(((saTransitionKernel M π hπ) ^ h) ∘ₘ initStateActionMeasure ρ π hπ) := by
  have hint_vis := integrable_of_measurable_bounded
    (discountedVisitationMeasure M ρ π hπ) hg hbdd
  rw [discountedVisitationMeasure_def, integral_sum_measure hint_vis]
  have hterm : ∀ h : ℕ,
      ∫ sa, g sa ∂(ENNReal.ofReal ((1 - M.γ) * M.γ ^ h) •
        (((saTransitionKernel M π hπ) ^ h) ∘ₘ initStateActionMeasure ρ π hπ)) =
        (1 - M.γ) * (M.γ ^ h *
          ∫ sa, g sa ∂(((saTransitionKernel M π hπ) ^ h) ∘ₘ initStateActionMeasure ρ π hπ)) := by
    intro h
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (M.discount_weight_nonneg h)]
    ring
  simp_rw [hterm]; rw [tsum_mul_left]

/-- Output law on `(S × A) × S` of the geometric-horizon sampler: sample stopping step
`h ~ geometricStopMeasure M`, roll out to step `h`, and draw `s_{h+1} ~ M.P (s_h, a_h)`. -/
def samplerOutputMeasure (M : DiscountedMDP S A) (ρ : Measure S) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) : Measure ((S × A) × S) :=
  (geometricStopMeasure M).bind fun h ↦
    ((TauCeti.Probability.markovChainLaw (initStateActionMeasure ρ π hπ)
      (saTransitionKernel M π hπ)).map (fun ω ↦ ω h)) ⊗ₘ M.P
theorem samplerOutputMeasure_def (M : DiscountedMDP S A) (ρ : Measure S) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) :
    samplerOutputMeasure M ρ π hπ = (geometricStopMeasure M).bind fun h ↦
      ((TauCeti.Probability.markovChainLaw (initStateActionMeasure ρ π hπ)
        (saTransitionKernel M π hπ)).map (fun ω ↦ ω h)) ⊗ₘ M.P := by rfl

/-- Geometric-horizon sampler law equals `(discountedVisitationMeasure M ρ π hπ) ⊗ₘ M.P`. -/
theorem samplerOutputMeasure_eq_compProd (M : DiscountedMDP S A) (ρ : Measure S) [SFinite ρ]
    (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    samplerOutputMeasure M ρ π hπ = (discountedVisitationMeasure M ρ π hπ) ⊗ₘ M.P := by
  let ν₀ := initStateActionMeasure ρ π hπ
  let κ := saTransitionKernel M π hπ
  let F : ℕ → Measure ((S × A) × S) := fun h ↦
    ((TauCeti.Probability.markovChainLaw ν₀ κ).map (fun ω ↦ ω h)) ⊗ₘ M.P
  ext E hE
  rw [samplerOutputMeasure_def, geometricStopMeasure_def,
    Measure.bind_apply hE (measurable_of_countable F).aemeasurable, lintegral_sum_measure,
    discountedVisitationMeasure_def, Measure.compProd_sum_left, Measure.sum_apply _ hE]
  refine tsum_congr fun h ↦ ?_
  rw [Measure.compProd_smul_left, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_countable _), smul_apply, smul_eq_mul]
  dsimp only [F]; rw [Measure.markovChainLaw_map_eval ν₀ κ h]; rfl

instance instIsProbabilityMeasureSamplerOutputMeasure (M : DiscountedMDP S A) (ρ : Measure S)
    [IsProbabilityMeasure ρ] (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    IsProbabilityMeasure (samplerOutputMeasure M ρ π hπ) := by
  rw [samplerOutputMeasure_eq_compProd]; infer_instance
theorem fst_samplerOutputMeasure (M : DiscountedMDP S A) (ρ : Measure S) [SFinite ρ]
    (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    (samplerOutputMeasure M ρ π hπ).fst = discountedVisitationMeasure M ρ π hπ := by
  rw [samplerOutputMeasure_eq_compProd, Measure.fst_compProd]

end KernelsAndSampler

/-! ### 3. Bellman Operators, Policy Value Functions, and Unrolling Identity -/

/-- Policy Bellman operator `(ℙ^π f)(s, a) = r(s, a) + γ ∫ s', V^π_f(s') ∂(P(s, a))`. -/
def discountedBellmanOp {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A]
    (M : DiscountedMDP S A) (π : S → A → ℝ) (f : S × A → ℝ) (sa : S × A) : ℝ :=
  M.r sa + M.γ * ∫ s', discountedProxyV f π s' ∂(M.P sa)
theorem discountedBellmanOp_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A]
    (M : DiscountedMDP S A) (π : S → A → ℝ) (f : S × A → ℝ) :
    discountedBellmanOp M π f =
      fun sa ↦ M.r sa + M.γ * ∫ s', discountedProxyV f π s' ∂(M.P sa) := by rfl
@[simp, grind =]
theorem discountedBellmanOp_apply {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] (M : DiscountedMDP S A) (π : S → A → ℝ) (f : S × A → ℝ) (sa : S × A) :
    discountedBellmanOp M π f sa = M.r sa + M.γ * ∫ s', discountedProxyV f π s' ∂(M.P sa) := by
  rfl

section ValueFunctions
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A]

theorem measurable_discountedProxyV {f : S × A → ℝ} {π : S → A → ℝ} (hf : Measurable f)
    (hπ : ∀ a, Measurable (fun s ↦ π s a)) : Measurable (discountedProxyV f π) := by
  rw [discountedProxyV_def]
  exact Finset.measurable_sum univ fun a _ ↦
    (hπ a).mul (hf.comp (measurable_id.prodMk measurable_const))

private theorem integrable_discountedProxyV (μ : Measure S) [IsFiniteMeasure μ] {f : S × A → ℝ}
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (hf : Measurable f)
    (hbdd : ∃ C, ∀ sa, |f sa| ≤ C) : Integrable (discountedProxyV f π) μ := by
  rcases hbdd with ⟨C, hC⟩
  exact integrable_of_measurable_bounded μ (measurable_discountedProxyV hf hπ.measurable)
    ⟨C, fun s ↦ abs_discountedProxyV_le hπ fun a ↦ hC (s, a)⟩

theorem integral_stationaryStateActionKernel {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    {g : S × A → ℝ} (hg : Measurable g) (s : S) :
    ∫ sa, g sa ∂(stationaryStateActionKernel π hπ s) = discountedProxyV g π s := by
  classical
  have h_int : ∀ a : A, Integrable g (ENNReal.ofReal (π s a) • Measure.dirac (s, a)) := fun a ↦
    (integrable_dirac' hg.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h_sum : ∀ I : Finset A,
      Integrable g (∑ a ∈ I, ENNReal.ofReal (π s a) • Measure.dirac (s, a)) ∧
        ∫ sa, g sa ∂(∑ a ∈ I, ENNReal.ofReal (π s a) • Measure.dirac (s, a)) =
          ∑ a ∈ I, π s a * g (s, a) := by
    refine Finset.induction ⟨integrable_zero_measure, by simp⟩ fun a J haJ ⟨hintJ, hvalJ⟩ ↦ ?_
    rw [Finset.sum_insert haJ, Finset.sum_insert haJ]
    refine ⟨(h_int a).add_measure hintJ, ?_⟩
    rw [integral_add_measure (h_int a) hintJ, hvalJ, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (hπ.nonneg s a), integral_dirac' g (s, a) hg.stronglyMeasurable]
  simpa [stationaryStateActionKernel_apply, discountedProxyV_apply] using (h_sum univ).2

theorem integral_initStateActionMeasure (ρ : Measure S) [IsFiniteMeasure ρ] {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) {g : S × A → ℝ} (hg : Measurable g)
    (hbdd : ∃ C, ∀ sa, |g sa| ≤ C) :
    ∫ sa, g sa ∂(initStateActionMeasure ρ π hπ) = discountedProxyVInit ρ g π := by
  have hint : Integrable g (initStateActionMeasure ρ π hπ) :=
    integrable_of_measurable_bounded _ hg hbdd
  rw [initStateActionMeasure_def] at hint ⊢
  rw [Measure.integral_bind (Kernel.aemeasurable _) hint, discountedProxyVInit_def]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (integral_stationaryStateActionKernel hπ hg))

theorem integral_saTransitionKernel (M : DiscountedMDP S A) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) {g : S × A → ℝ} (hg : Measurable g)
    (hbdd : ∃ C, ∀ sa, |g sa| ≤ C) (sa : S × A) :
    ∫ sa', g sa' ∂(saTransitionKernel M π hπ sa) = ∫ s', discountedProxyV g π s' ∂(M.P sa) := by
  have hint : Integrable g (saTransitionKernel M π hπ sa) :=
    integrable_of_measurable_bounded _ hg hbdd
  rw [saTransitionKernel_def] at hint ⊢
  rw [Kernel.integral_comp hint]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (integral_stationaryStateActionKernel hπ hg))

theorem measurable_discountedBellmanOp (M : DiscountedMDP S A) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) {f : S × A → ℝ} (hf : Measurable f) :
    Measurable (discountedBellmanOp M π f) := by
  rw [discountedBellmanOp_def]
  exact M.measurable_r.add (measurable_const.mul
    (measurable_discountedProxyV hf hπ.measurable).stronglyMeasurable.integral_kernel.measurable)

private theorem bellmanOp_contraction_le {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (M : DiscountedMDP S A) {f₁ f₂ : S × A → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hb₁ : ∃ C, ∀ sa, |f₁ sa| ≤ C) (hb₂ : ∃ C, ∀ sa, |f₂ sa| ≤ C)
    (hle : ∀ sa, f₁ sa - discountedBellmanOp M π f₁ sa ≤ f₂ sa - discountedBellmanOp M π f₂ sa) :
    ∀ sa, f₁ sa ≤ f₂ sa := by
  rcases hb₁ with ⟨C₁, hC₁⟩; rcases hb₂ with ⟨C₂, hC₂⟩
  let B₀ : ℝ := max C₁ 0 + max C₂ 0
  have h_init : ∀ sa, f₁ sa - f₂ sa ≤ B₀ := fun sa ↦ by
    linarith [(le_abs_self (f₁ sa)).trans ((hC₁ sa).trans (le_max_left C₁ (0 : ℝ))),
      (neg_le_abs (f₂ sa)).trans ((hC₂ sa).trans (le_max_left C₂ (0 : ℝ)))]
  have h_iter : ∀ k : ℕ, ∀ sa, f₁ sa - f₂ sa ≤ M.γ ^ k * B₀ := fun k ↦ by
    induction k with
    | zero => simpa using h_init
    | succ k ih =>
      intro sa
      have hpv : ∀ s', discountedProxyV f₁ π s' - discountedProxyV f₂ π s' ≤ M.γ ^ k * B₀ := by
        intro s'
        calc
          discountedProxyV f₁ π s' - discountedProxyV f₂ π s'
            = ∑ a : A, π s' a * (f₁ (s', a) - f₂ (s', a)) := by
              simp [discountedProxyV_apply, ← sum_sub_distrib, mul_sub]
          _ ≤ ∑ a : A, π s' a * (M.γ ^ k * B₀) :=
            sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (ih (s', a)) (hπ.nonneg s' a)
          _ = M.γ ^ k * B₀ := by rw [← sum_mul, hπ.sum_eq_one s', one_mul]
      have hint₁ := integrable_discountedProxyV (M.P sa) hπ hf₁ ⟨C₁, hC₁⟩
      have hint₂ := integrable_discountedProxyV (M.P sa) hπ hf₂ ⟨C₂, hC₂⟩
      have hint_diff : ∫ s', discountedProxyV f₁ π s' ∂(M.P sa) -
          ∫ s', discountedProxyV f₂ π s' ∂(M.P sa) ≤ M.γ ^ k * B₀ := by
        rw [← integral_sub hint₁ hint₂]
        exact (integral_mono (hint₁.sub hint₂) (integrable_const _) hpv).trans (by simp)
      have hbell := hle sa; simp only [discountedBellmanOp_apply] at hbell
      rw [pow_succ', mul_assoc]; linarith [mul_le_mul_of_nonneg_left hint_diff M.γ_nonneg]
  intro sa
  have htend : Filter.Tendsto (fun k : ℕ ↦ M.γ ^ k * B₀) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_nonneg M.γ_lt_one).mul_const B₀
  linarith [ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ h_iter k sa)]

private theorem bellmanOp_fixedPoint_unique {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (M : DiscountedMDP S A) {f₁ f₂ : S × A → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hb₁ : ∃ C, ∀ sa, |f₁ sa| ≤ C) (hb₂ : ∃ C, ∀ sa, |f₂ sa| ≤ C)
    (h₁ : ∀ sa, f₁ sa = discountedBellmanOp M π f₁ sa)
    (h₂ : ∀ sa, f₂ sa = discountedBellmanOp M π f₂ sa) : f₁ = f₂ := by
  ext sa; exact le_antisymm
    (bellmanOp_contraction_le hπ M hf₁ hf₂ hb₁ hb₂ (fun s ↦ by rw [← h₁ s, ← h₂ s]; simp) sa)
    (bellmanOp_contraction_le hπ M hf₂ hf₁ hb₂ hb₁ (fun s ↦ by rw [← h₁ s, ← h₂ s]; simp) sa)

/-- Policy action-value function `Q^π(s, a) = ∑_{t=0}^∞ γ^t ∫ r d((P^π)^t (s, a))`. -/
def discountedQVal (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π)
    (sa : S × A) : ℝ :=
  ∑' t : ℕ, M.γ ^ t * ∫ sa_t, M.r sa_t ∂(((saTransitionKernel M π hπ) ^ t) sa)
theorem discountedQVal_def (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    discountedQVal M π hπ = fun sa ↦
      ∑' t : ℕ, M.γ ^ t * ∫ sa_t, M.r sa_t ∂(((saTransitionKernel M π hπ) ^ t) sa) := by rfl
@[simp, grind =]
theorem discountedQVal_apply (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π)
    (sa : S × A) : discountedQVal M π hπ sa =
      ∑' t : ℕ, M.γ ^ t * ∫ sa_t, M.r sa_t ∂(((saTransitionKernel M π hπ) ^ t) sa) := by rfl

/-- Policy state-value function `V^π(s) = ∑_a π(a | s) Q^π(s, a)`. -/
def discountedVVal (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π) (s : S) :
    ℝ := discountedProxyV (discountedQVal M π hπ) π s
theorem discountedVVal_def (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π) :
    discountedVVal M π hπ = discountedProxyV (discountedQVal M π hπ) π := by rfl
@[simp, grind =]
theorem discountedVVal_apply (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π)
    (s : S) : discountedVVal M π hπ s = discountedProxyV (discountedQVal M π hπ) π s := by rfl

/-- Initial-distribution policy value `V^π(ρ) = ∫ s, V^π(s) ∂ρ`. -/
def discountedVInit (M : DiscountedMDP S A) (ρ : Measure S) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) : ℝ := ∫ s, discountedVVal M π hπ s ∂ρ
theorem discountedVInit_def (M : DiscountedMDP S A) (ρ : Measure S) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) : discountedVInit M ρ π hπ = ∫ s, discountedVVal M π hπ s ∂ρ := by
  rfl
@[simp, grind =]
theorem discountedVInit_apply (M : DiscountedMDP S A) (ρ : Measure S) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) : discountedVInit M ρ π hπ = ∫ s, discountedVVal M π hπ s ∂ρ := by
  rfl

/-- Totalized initial-state policy value `V^π(ρ)`, equal to `discountedVInit M ρ π hπ` when `π`
is a stationary policy and `0` otherwise. -/
def discountedPolicyVInit (M : DiscountedMDP S A) (ρ : Measure S) (π : S → A → ℝ) : ℝ := by
  classical
  exact if hπ : IsStationaryPolicy π then discountedVInit M ρ π hπ else 0
@[simp, grind =]
theorem discountedPolicyVInit_eq (M : DiscountedMDP S A) (ρ : Measure S) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) : discountedPolicyVInit M ρ π = discountedVInit M ρ π hπ := by
  classical
  dsimp only [discountedPolicyVInit]; split_ifs; rfl
theorem discountedPolicyVInit_of_not (M : DiscountedMDP S A) (ρ : Measure S) {π : S → A → ℝ}
    (hπ : ¬IsStationaryPolicy π) : discountedPolicyVInit M ρ π = 0 := by
  classical
  dsimp only [discountedPolicyVInit]; split_ifs; rfl

private theorem reward_step_bounds (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) (t : ℕ) (sa : S × A) :
    0 ≤ M.γ ^ t * ∫ sa_t, M.r sa_t ∂(((saTransitionKernel M π hπ) ^ t) sa) ∧
      M.γ ^ t * ∫ sa_t, M.r sa_t ∂(((saTransitionKernel M π hπ) ^ t) sa) ≤ M.γ ^ t := by
  let μ_t := ((saTransitionKernel M π hπ) ^ t) sa
  have hint := integrable_of_measurable_bounded μ_t M.measurable_r ⟨1, M.abs_r_le_one⟩
  exact ⟨mul_nonneg (pow_nonneg M.γ_nonneg t) (integral_nonneg M.r_nonneg),
    mul_le_of_le_one_right (pow_nonneg M.γ_nonneg t)
      ((integral_mono hint (integrable_const 1) M.r_le_one).trans (by simp))⟩

private theorem summable_discountedQVal_term (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) (sa : S × A) :
    Summable fun t : ℕ ↦ M.γ ^ t * ∫ sa_t, M.r sa_t ∂(((saTransitionKernel M π hπ) ^ t) sa) :=
  Summable.of_nonneg_of_le (fun t ↦ (reward_step_bounds M π hπ t sa).1)
    (fun t ↦ (reward_step_bounds M π hπ t sa).2)
    (hasSum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).summable

private theorem integral_discountedQVal_eq_tsum (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) (μ : Measure (S × A)) [IsFiniteMeasure μ] :
    ∫ sa, discountedQVal M π hπ sa ∂μ = ∑' t : ℕ,
      ∫ sa, (M.γ ^ t * ∫ sa_t, M.r sa_t ∂(((saTransitionKernel M π hπ) ^ t) sa)) ∂μ := by
  let G : ℕ → S × A → ℝ := fun t sa ↦
    M.γ ^ t * ∫ sa_t, M.r sa_t ∂(((saTransitionKernel M π hπ) ^ t) sa)
  have hG_int : ∀ t : ℕ, Integrable (G t) μ := fun t ↦
    integrable_of_measurable_bounded μ
      (measurable_const.mul (M.measurable_r.stronglyMeasurable.integral_kernel.measurable))
      ⟨M.γ ^ t, fun sa ↦ by
        rw [abs_of_nonneg (reward_step_bounds M π hπ t sa).1]
        exact (reward_step_bounds M π hπ t sa).2⟩
  have hG_sum : Summable (fun t : ℕ ↦ ∫ sa, ‖G t sa‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ (integral_mono (hG_int t).norm (integrable_const _) fun sa ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (reward_step_bounds M π hπ t sa).1]
        exact (reward_step_bounds M π hπ t sa).2).trans
        (by rw [integral_const, smul_eq_mul, mul_comm]))
      ((hasSum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).mul_right (μ.real Set.univ)).summable
  have hQ : discountedQVal M π hπ = fun sa ↦ ∑' t : ℕ, G t sa :=
    funext fun sa ↦ discountedQVal_apply M π hπ sa
  rw [hQ, ← integral_tsum_of_summable_integral_norm hG_int hG_sum]

theorem discountedQVal_nonneg (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π)
    (sa : S × A) : 0 ≤ discountedQVal M π hπ sa := by
  rw [discountedQVal_apply]; exact tsum_nonneg fun t ↦ (reward_step_bounds M π hπ t sa).1
theorem discountedQVal_le (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π)
    (sa : S × A) : discountedQVal M π hπ sa ≤ 1 / (1 - M.γ) := by
  rw [discountedQVal_apply, one_div, ← tsum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one]
  exact (summable_discountedQVal_term M π hπ sa).tsum_le_tsum
    (fun t ↦ (reward_step_bounds M π hπ t sa).2)
    (hasSum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).summable
theorem abs_discountedQVal_le (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π)
    (sa : S × A) : |discountedQVal M π hπ sa| ≤ 1 / (1 - M.γ) := by
  rw [abs_of_nonneg (discountedQVal_nonneg M π hπ sa)]; exact discountedQVal_le M π hπ sa
theorem measurable_discountedQVal (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) : Measurable (discountedQVal M π hπ) := by
  rw [discountedQVal_def]
  exact measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_sum (range N) fun t _ ↦
      measurable_const.mul (M.measurable_r.stronglyMeasurable.integral_kernel.measurable))
    (tendsto_pi_nhds.mpr fun sa ↦
      (summable_discountedQVal_term M π hπ sa).hasSum.tendsto_sum_nat)
theorem measurable_discountedVVal (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) : Measurable (discountedVVal M π hπ) := by
  rw [discountedVVal_def]
  exact measurable_discountedProxyV (measurable_discountedQVal M π hπ) hπ.measurable
theorem discountedVVal_nonneg (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π)
    (s : S) : 0 ≤ discountedVVal M π hπ s := by
  rw [discountedVVal_apply, discountedProxyV_apply]
  exact sum_nonneg fun a _ ↦ mul_nonneg (hπ.nonneg s a) (discountedQVal_nonneg M π hπ (s, a))
theorem discountedVVal_le (M : DiscountedMDP S A) (π : S → A → ℝ) (hπ : IsStationaryPolicy π)
    (s : S) : discountedVVal M π hπ s ≤ 1 / (1 - M.γ) := by
  rw [discountedVVal_apply, discountedProxyV_apply]
  calc
    ∑ a : A, π s a * discountedQVal M π hπ (s, a) ≤ ∑ a : A, π s a * (1 / (1 - M.γ)) :=
      sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (discountedQVal_le M π hπ (s, a)) (hπ.nonneg s a)
    _ = 1 / (1 - M.γ) := by rw [← sum_mul, hπ.sum_eq_one s, one_mul]

private theorem trajectory_return_integral (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) (μ₀ : Measure (S × A)) [IsProbabilityMeasure μ₀] :
    ∫ ω, (∑' t : ℕ, M.γ ^ t * M.r (ω t))
        ∂(TauCeti.Probability.markovChainLaw μ₀ (saTransitionKernel M π hπ)) =
      ∑' t : ℕ, M.γ ^ t * ∫ sa_t, M.r sa_t ∂(((saTransitionKernel M π hπ) ^ t) ∘ₘ μ₀) := by
  let μ_traj := TauCeti.Probability.markovChainLaw μ₀ (saTransitionKernel M π hπ)
  let F : ℕ → (ℕ → S × A) → ℝ := fun t ω ↦ M.γ ^ t * M.r (ω t)
  have hF_abs : ∀ t ω, |F t ω| ≤ M.γ ^ t := fun t ω ↦ by
    dsimp only [F]; rw [abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg t)]
    exact mul_le_of_le_one_right (pow_nonneg M.γ_nonneg t) (M.abs_r_le_one (ω t))
  have hF_int : ∀ t : ℕ, Integrable (F t) μ_traj := fun t ↦
    integrable_of_measurable_bounded μ_traj
      (measurable_const.mul (M.measurable_r.comp (measurable_pi_apply t))) ⟨M.γ ^ t, hF_abs t⟩
  have hF_sum : Summable (fun t : ℕ ↦ ∫ ω, ‖F t ω‖ ∂μ_traj) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ (integral_mono (hF_int t).norm (integrable_const _) fun ω ↦ by
        simpa [Real.norm_eq_abs] using hF_abs t ω).trans (by simp))
      (hasSum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).summable
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun t ↦ ?_
  have hmap := Measure.markovChainLaw_map_eval μ₀ (saTransitionKernel M π hπ) t
  rw [← hmap,
    integral_map (measurable_pi_apply t).aemeasurable M.measurable_r.aestronglyMeasurable,
    ← integral_const_mul]

/-- Trajectory expectation identity for `discountedQVal`. -/
theorem discountedQVal_eq_trajectory_integral (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) (sa : S × A) :
    discountedQVal M π hπ sa =
      ∫ ω, (∑' t : ℕ, M.γ ^ t * M.r (ω t)) ∂(discountedTrajectoryLaw M π hπ sa) := by
  rw [discountedTrajectoryLaw_def, trajectory_return_integral M π hπ (Measure.dirac sa),
    discountedQVal_apply]
  refine tsum_congr fun t ↦ ?_
  have hdir : (((saTransitionKernel M π hπ) ^ t) ∘ₘ Measure.dirac sa) =
      ((saTransitionKernel M π hπ) ^ t) sa := Measure.dirac_bind (Kernel.measurable _) sa
  rw [hdir]

/-- State trajectory expectation identity for `discountedVVal`. -/
theorem discountedVVal_eq_trajectory_integral (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) (s : S) :
    discountedVVal M π hπ s =
      ∫ ω, (∑' t : ℕ, M.γ ^ t * M.r (ω t))
        ∂(TauCeti.Probability.markovChainLaw (stationaryStateActionKernel π hπ s)
          (saTransitionKernel M π hπ)) := by
  let μ₀ := stationaryStateActionKernel π hπ s
  rw [trajectory_return_integral M π hπ μ₀]
  have hstep : ∀ t : ℕ, M.γ ^ t * ∫ sa_t, M.r sa_t ∂(((saTransitionKernel M π hπ) ^ t) ∘ₘ μ₀) =
      ∫ sa₀, (M.γ ^ t * ∫ sa_t, M.r sa_t ∂(((saTransitionKernel M π hπ) ^ t) sa₀)) ∂μ₀ := by
    intro t
    rw [integral_const_mul, Measure.integral_bind (Kernel.aemeasurable _)
      (integrable_of_measurable_bounded _ M.measurable_r ⟨1, M.abs_r_le_one⟩)]
  simp_rw [hstep]
  rw [← integral_discountedQVal_eq_tsum M π hπ μ₀,
    integral_stationaryStateActionKernel hπ (measurable_discountedQVal M π hπ) s,
    discountedVVal_apply]

/-- Bellman consistency equation `Q^π = ℙ^π Q^π`. -/
theorem discountedQVal_eq_bellmanOp (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) :
    discountedQVal M π hπ = discountedBellmanOp M π (discountedQVal M π hπ) := by
  ext sa
  let κ := saTransitionKernel M π hπ
  rw [discountedQVal_apply, (summable_discountedQVal_term M π hπ sa).tsum_eq_zero_add]
  have h0 : M.γ ^ 0 * ∫ sa_0, M.r sa_0 ∂((κ ^ 0) sa) = M.r sa := by
    change 1 * ∫ sa_0, M.r sa_0 ∂(Kernel.id sa) = M.r sa
    rw [one_mul, Kernel.id_apply, integral_dirac' M.r sa M.measurable_r.stronglyMeasurable]
  have hstep : ∀ t : ℕ, M.γ ^ (t + 1) * ∫ sa', M.r sa' ∂((κ ^ (t + 1)) sa) =
      M.γ * ∫ sa', (M.γ ^ t * ∫ sa_t, M.r sa_t ∂((κ ^ t) sa')) ∂(κ sa) := fun t ↦ by
    have hpow : (κ ^ (t + 1)) sa = ((κ ^ t) ∘ₖ κ) sa := by rw [Kernel.pow_add, pow_one]
    rw [hpow, Kernel.integral_comp
      (integrable_of_measurable_bounded _ M.measurable_r ⟨1, M.abs_r_le_one⟩),
      pow_succ', mul_assoc, ← integral_const_mul]
  have htsum :
      (∑' t : ℕ, M.γ ^ (t + 1) * ∫ sa', M.r sa' ∂((saTransitionKernel M π hπ ^ (t + 1)) sa)) =
        ∑' t : ℕ, M.γ * ∫ sa', (M.γ ^ t * ∫ sa_t, M.r sa_t ∂((κ ^ t) sa')) ∂(κ sa) :=
    tsum_congr hstep
  rw [h0, htsum, tsum_mul_left, ← integral_discountedQVal_eq_tsum M π hπ (κ sa),
    integral_saTransitionKernel M hπ (measurable_discountedQVal M π hπ)
      ⟨1 / (1 - M.γ), abs_discountedQVal_le M π hπ⟩ sa, discountedBellmanOp_apply]
theorem discountedQVal_eq_bellmanOp_apply (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) (sa : S × A) :
    discountedQVal M π hπ sa = discountedBellmanOp M π (discountedQVal M π hπ) sa :=
  congrFun (discountedQVal_eq_bellmanOp M π hπ) sa

omit [Fintype A] in
private theorem summable_pow_mul_integral (M : DiscountedMDP S A) {μ : Measure (S × A)}
    [IsProbabilityMeasure μ] (κ : Kernel (S × A) (S × A)) [∀ h, IsMarkovKernel (κ ^ h)]
    {φ : S × A → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ sa, |φ sa| ≤ B) :
    Summable fun h : ℕ ↦ M.γ ^ h * ∫ sa, φ sa ∂((κ ^ h) ∘ₘ μ) :=
  Summable.of_norm_bounded
    ((hasSum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).mul_left (max B 0)).summable fun h ↦ by
    have hB' : ∀ sa, |φ sa| ≤ max B 0 := fun sa ↦ (hB sa).trans (le_max_left B 0)
    have hint := integrable_of_measurable_bounded ((κ ^ h) ∘ₘ μ) hφ ⟨max B 0, hB'⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.γ_nonneg h), mul_comm (max B 0)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
      ((integral_mono hint.abs (integrable_const _) hB').trans (by simp)))
      (pow_nonneg M.γ_nonneg h)

/-- Discounted performance-difference and unrolling identity: for any probability distribution `ρ`
and bounded measurable `f : S × A → ℝ`,
`V^π_f(ρ) - V^π(ρ) = (1 / (1 - γ)) ∫ (f - ℙ^π f) d(discountedVisitationMeasure M ρ π hπ)`. -/
theorem discountedProxyVInit_sub_discountedVInit (M : DiscountedMDP S A) (ρ : Measure S)
    [IsProbabilityMeasure ρ] (π : S → A → ℝ) (hπ : IsStationaryPolicy π) {f : S × A → ℝ}
    (hf : Measurable f) (hbdd : ∃ C, ∀ sa, |f sa| ≤ C) :
    discountedProxyVInit ρ f π - discountedVInit M ρ π hπ = (1 / (1 - M.γ)) *
      ∫ sa, (f sa - discountedBellmanOp M π f sa) ∂(discountedVisitationMeasure M ρ π hπ) := by
  rcases hbdd with ⟨C, hC⟩
  let B : ℝ := max C 0
  have hB : ∀ sa, |f sa| ≤ B := fun sa ↦ (hC sa).trans (le_max_left C 0)
  have hbell_bdd : ∀ sa, |discountedBellmanOp M π f sa| ≤ 1 + M.γ * B := fun sa ↦ by
    have hint_pv := integrable_discountedProxyV (M.P sa) hπ hf ⟨B, hB⟩
    have hint_abs : |∫ s', discountedProxyV f π s' ∂(M.P sa)| ≤ B :=
      abs_integral_le_integral_abs.trans ((integral_mono hint_pv.abs (integrable_const B)
        fun s' ↦ abs_discountedProxyV_le hπ fun a ↦ hB (s', a)).trans (by simp))
    rw [discountedBellmanOp_apply]
    refine (abs_add_le _ _).trans (add_le_add (M.abs_r_le_one sa) ?_)
    rw [abs_mul, abs_of_nonneg M.γ_nonneg]; exact mul_le_mul_of_nonneg_left hint_abs M.γ_nonneg
  let g : S × A → ℝ := fun sa ↦ f sa - discountedBellmanOp M π f sa
  have hg_meas : Measurable g := hf.sub (measurable_discountedBellmanOp M hπ hf)
  have hg_bdd : ∃ K, ∀ sa, |g sa| ≤ K :=
    ⟨B + (1 + M.γ * B), fun sa ↦ (abs_sub _ _).trans (add_le_add (hB sa) (hbell_bdd sa))⟩
  rw [integral_discountedVisitationMeasure M ρ π hπ hg_meas hg_bdd, ← mul_assoc,
    one_div_mul_cancel M.one_sub_γ_ne_zero, one_mul]
  let ν₀ := initStateActionMeasure ρ π hπ
  let κ := saTransitionKernel M π hπ
  let u : ℕ → ℝ := fun h ↦ M.γ ^ h * ∫ sa, f sa ∂((κ ^ h) ∘ₘ ν₀)
  let w : ℕ → ℝ := fun h ↦ M.γ ^ h * ∫ sa, M.r sa ∂((κ ^ h) ∘ₘ ν₀)
  have hu_sum : Summable u := summable_pow_mul_integral M κ hf hB
  have hu_shift_sum : Summable (fun h ↦ u (h + 1)) := (summable_nat_add_iff 1).mpr hu_sum
  have hw_sum : Summable w := summable_pow_mul_integral M κ M.measurable_r M.abs_r_le_one
  have hterm_eq : ∀ h : ℕ,
      M.γ ^ h * ∫ sa, g sa ∂((κ ^ h) ∘ₘ ν₀) = (u h - u (h + 1)) - w h := fun h ↦ by
    let μ_h := (κ ^ h) ∘ₘ ν₀
    have hint_f := integrable_of_measurable_bounded μ_h hf ⟨B, hB⟩
    have hint_r := integrable_of_measurable_bounded μ_h M.measurable_r ⟨1, M.abs_r_le_one⟩
    have hint_bell := integrable_of_measurable_bounded μ_h
      (measurable_discountedBellmanOp M hπ hf) ⟨1 + M.γ * B, hbell_bdd⟩
    have h_next : κ ∘ₘ μ_h = (κ ^ (h + 1)) ∘ₘ ν₀ := by
      rw [Measure.comp_assoc, add_comm h 1, Kernel.pow_add, pow_one]
    have h_bind : ∫ sa, (∫ s', discountedProxyV f π s' ∂(M.P sa)) ∂μ_h =
        ∫ sa', f sa' ∂((κ ^ (h + 1)) ∘ₘ ν₀) := by
      rw [← h_next, Measure.integral_bind (Kernel.aemeasurable _)
        (integrable_of_measurable_bounded _ hf ⟨B, hB⟩)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun sa ↦
        (integral_saTransitionKernel M hπ hf ⟨B, hB⟩ sa).symm)
    have h_sub_int : Integrable (fun sa ↦ M.γ * ∫ s', discountedProxyV f π s' ∂(M.P sa)) μ_h := by
      have hfn : (fun sa ↦ M.γ * ∫ s', discountedProxyV f π s' ∂(M.P sa)) =
          fun sa ↦ discountedBellmanOp M π f sa - M.r sa := by
        ext sa; simp [discountedBellmanOp_apply]
      rw [hfn]; exact hint_bell.sub hint_r
    have hg_int : ∫ sa, g sa ∂μ_h =
        ∫ sa, f sa ∂μ_h - (∫ sa, M.r sa ∂μ_h + M.γ * ∫ sa', f sa' ∂((κ ^ (h + 1)) ∘ₘ ν₀)) := by
      rw [integral_sub hint_f hint_bell]; congr 1
      simp_rw [discountedBellmanOp_apply]
      rw [integral_add hint_r h_sub_int, integral_const_mul, h_bind]
    rw [hg_int]; simp only [u, w, μ_h, pow_succ]; ring
  have htsum_eq :
      (∑' h : ℕ, M.γ ^ h * ∫ sa, g sa ∂((saTransitionKernel M π hπ ^ h) ∘ₘ
        initStateActionMeasure ρ π hπ)) = ∑' h : ℕ, ((u h - u (h + 1)) - w h) :=
    tsum_congr hterm_eq
  rw [htsum_eq, (hu_sum.sub hu_shift_sum).tsum_sub hw_sum, hu_sum.tsum_sub hu_shift_sum]
  have htele : (∑' h, u h) - ∑' h, u (h + 1) = discountedProxyVInit ρ f π := by
    rw [hu_sum.tsum_eq_zero_add, add_sub_cancel_right]
    change M.γ ^ 0 * ∫ sa, f sa ∂(Kernel.id ∘ₘ ν₀) = discountedProxyVInit ρ f π
    rw [pow_zero, one_mul, Measure.id_comp]
    exact integral_initStateActionMeasure ρ hπ hf ⟨B, hB⟩
  have hw_eq : (∑' h : ℕ, w h) = discountedVInit M ρ π hπ := by
    have hw_h : ∀ h : ℕ, w h = ∫ sa, (M.γ ^ h * ∫ sa_h, M.r sa_h ∂((κ ^ h) sa)) ∂ν₀ := fun h ↦ by
      simp only [w, integral_const_mul]
      rw [Measure.integral_bind (Kernel.aemeasurable _)
        (integrable_of_measurable_bounded _ M.measurable_r ⟨1, M.abs_r_le_one⟩)]
    simp_rw [hw_h]
    rw [← integral_discountedQVal_eq_tsum M π hπ ν₀,
      integral_initStateActionMeasure ρ hπ (measurable_discountedQVal M π hπ)
        ⟨1 / (1 - M.γ), abs_discountedQVal_le M π hπ⟩,
      discountedVInit_def, discountedVVal_def, discountedProxyVInit_def]
  rw [htele, hw_eq]

end ValueFunctions

/-! ### 4. Optimal Value Functions, Greedy Optimal Policy, and Cumulative Regret -/

section OptimalValues
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nonempty A]

private def qStarIter (M : DiscountedMDP S A) : ℕ → S × A → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun sa ↦
      M.r sa + M.γ * ∫ s', univ.sup' univ_nonempty (fun a' ↦ qStarIter M n (s', a')) ∂(M.P sa)
private def vStarIter (M : DiscountedMDP S A) (n : ℕ) (s : S) : ℝ :=
  univ.sup' univ_nonempty (fun a ↦ qStarIter M n (s, a))

private theorem measurable_sup'_univ {g : S × A → ℝ} (hg : Measurable g) :
    Measurable (fun s : S ↦ univ.sup' univ_nonempty (fun a ↦ g (s, a))) := by
  have hrec : ∀ (I : Finset A) (hI : I.Nonempty),
      Measurable (fun s : S ↦ I.sup' hI (fun a ↦ g (s, a))) := fun I hI ↦ by
    refine Finset.Nonempty.cons_induction (motive := fun J hJ ↦
      Measurable (fun s : S ↦ J.sup' hJ (fun a ↦ g (s, a))))
      (fun a ↦ ?_) (fun a J haJ hJ ih ↦ ?_) hI
    · have h1 : (fun s : S ↦ ({a} : Finset A).sup' (singleton_nonempty a) (fun a' ↦ g (s, a'))) =
          fun s ↦ g (s, a) := funext fun _ ↦ sup'_singleton _
      rw [h1]; exact hg.comp (measurable_id.prodMk measurable_const)
    · have h_eq : (fun s : S ↦ (cons a J haJ).sup' (cons_nonempty haJ) (fun a' ↦ g (s, a'))) =
          fun s : S ↦ max (g (s, a)) (J.sup' hJ (fun a' ↦ g (s, a'))) :=
        funext fun _ ↦ sup'_cons hJ _
      rw [h_eq]; exact (hg.comp (measurable_id.prodMk measurable_const)).max ih
  exact hrec univ univ_nonempty

private theorem measurable_qStarIter (M : DiscountedMDP S A) : ∀ n : ℕ, Measurable (qStarIter M n)
  | 0 => measurable_const
  | n + 1 => M.measurable_r.add (measurable_const.mul
      (measurable_sup'_univ
        (measurable_qStarIter M n)).stronglyMeasurable.integral_kernel.measurable)

private theorem qStarIter_bounds (M : DiscountedMDP S A) :
    ∀ (n : ℕ) (sa : S × A), 0 ≤ qStarIter M n sa ∧ qStarIter M n sa ≤ n
  | 0, _ => ⟨le_rfl, by simp [qStarIter]⟩
  | n + 1, sa => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hv0 : ∀ s', 0 ≤ vStarIter M n s' := fun s' ↦
      (qStarIter_bounds M n (s', a₀)).1.trans
        (le_sup' (fun a' ↦ qStarIter M n (s', a')) (mem_univ a₀))
    have hv_le : ∀ s', vStarIter M n s' ≤ n := fun s' ↦
      sup'_le univ_nonempty _ fun a' _ ↦ (qStarIter_bounds M n (s', a')).2
    have hm : Measurable (vStarIter M n) := measurable_sup'_univ (measurable_qStarIter M n)
    have hint_v := integrable_of_measurable_bounded (M.P sa) hm
      ⟨n, fun s' ↦ by rw [abs_of_nonneg (hv0 s')]; exact hv_le s'⟩
    have hint_le : ∫ s', vStarIter M n s' ∂(M.P sa) ≤ n :=
      (integral_mono hint_v (integrable_const _) hv_le).trans (by simp)
    refine ⟨add_nonneg (M.r_nonneg sa) (mul_nonneg M.γ_nonneg (integral_nonneg hv0)), ?_⟩
    push_cast
    calc
      M.r sa + M.γ * ∫ s', vStarIter M n s' ∂(M.P sa) ≤ 1 + 1 * (n : ℝ) :=
        add_le_add (M.r_le_one sa)
          (mul_le_mul M.γ_lt_one.le hint_le (integral_nonneg hv0) zero_le_one)
      _ = (n : ℝ) + 1 := by ring

private theorem integrable_vStarIter (M : DiscountedMDP S A) (n : ℕ) (μ : Measure S)
    [IsFiniteMeasure μ] : Integrable (vStarIter M n) μ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hm : Measurable (vStarIter M n) := measurable_sup'_univ (measurable_qStarIter M n)
  refine integrable_of_measurable_bounded μ hm ⟨n, fun s' ↦ ?_⟩
  have h0 : 0 ≤ vStarIter M n s' := (qStarIter_bounds M n (s', a₀)).1.trans
    (le_sup' (fun a' ↦ qStarIter M n (s', a')) (mem_univ a₀))
  rw [abs_of_nonneg h0]
  exact sup'_le univ_nonempty _ fun a' _ ↦ (qStarIter_bounds M n (s', a')).2

private theorem qStarIter_step_diff_bounds (M : DiscountedMDP S A) :
    ∀ (n : ℕ) (sa : S × A),
      0 ≤ qStarIter M (n + 1) sa - qStarIter M n sa ∧
        qStarIter M (n + 1) sa - qStarIter M n sa ≤ M.γ ^ n
  | 0, sa => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hsup : (fun _ : S ↦ univ.sup' univ_nonempty (fun _ : A ↦ (0 : ℝ))) = fun _ ↦ 0 :=
      funext fun _ ↦ le_antisymm (sup'_le univ_nonempty _ fun _ _ ↦ le_rfl)
        (le_sup' (fun _ : A ↦ (0 : ℝ)) (mem_univ a₀))
    let z : ℝ := ∫ s', univ.sup' univ_nonempty (fun _ : A ↦ (0 : ℝ)) ∂(M.P sa)
    change 0 ≤ (M.r sa + M.γ * z) - 0 ∧ (M.r sa + M.γ * z) - 0 ≤ M.γ ^ 0
    dsimp only [z]; rw [hsup, integral_zero, mul_zero, add_zero, sub_zero, pow_zero]
    exact ⟨M.r_nonneg sa, M.r_le_one sa⟩
  | n + 1, sa => by
    have hv_nonneg : ∀ s', vStarIter M n s' ≤ vStarIter M (n + 1) s' := fun s' ↦
      sup'_le univ_nonempty _ fun a' _ ↦
        (sub_nonneg.mp (qStarIter_step_diff_bounds M n (s', a')).1).trans
          (le_sup' (fun a'' ↦ qStarIter M (n + 1) (s', a'')) (mem_univ a'))
    have hv_diff : ∀ s', vStarIter M (n + 1) s' - vStarIter M n s' ≤ M.γ ^ n := fun s' ↦ by
      rw [sub_le_iff_le_add]; refine sup'_le univ_nonempty _ fun a' _ ↦ ?_
      have hle : qStarIter M n (s', a') ≤ vStarIter M n s' :=
        le_sup' (fun a'' ↦ qStarIter M n (s', a'')) (mem_univ a')
      linarith [(qStarIter_step_diff_bounds M n (s', a')).2]
    have hint₁ := integrable_vStarIter M (n + 1) (M.P sa)
    have hint₀ := integrable_vStarIter M n (M.P sa)
    have h_eq : qStarIter M (n + 2) sa - qStarIter M (n + 1) sa =
        M.γ * ∫ s', (vStarIter M (n + 1) s' - vStarIter M n s') ∂(M.P sa) := by
      change (M.r sa + M.γ * ∫ s', vStarIter M (n + 1) s' ∂(M.P sa)) -
        (M.r sa + M.γ * ∫ s', vStarIter M n s' ∂(M.P sa)) = _
      rw [integral_sub hint₁ hint₀]; ring
    rw [h_eq, pow_succ']
    exact ⟨mul_nonneg M.γ_nonneg (integral_nonneg fun s' ↦ sub_nonneg.mpr (hv_nonneg s')),
      mul_le_mul_of_nonneg_left
        ((integral_mono (hint₁.sub hint₀) (integrable_const _) hv_diff).trans (by simp))
        M.γ_nonneg⟩

private theorem summable_qStarIter_diff (M : DiscountedMDP S A) (sa : S × A) :
    Summable fun n : ℕ ↦ qStarIter M (n + 1) sa - qStarIter M n sa :=
  Summable.of_nonneg_of_le (fun n ↦ (qStarIter_step_diff_bounds M n sa).1)
    (fun n ↦ (qStarIter_step_diff_bounds M n sa).2)
    (hasSum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).summable

/-- Optimal action-value function `Q^⋆ : S × A → ℝ` constructed as the uniform limit of value
iteration starting at `0`. -/
def discountedOptQVal (M : DiscountedMDP S A) (sa : S × A) : ℝ :=
  ∑' n : ℕ, (qStarIter M (n + 1) sa - qStarIter M n sa)

/-- Optimal state-value function `V^⋆(s) = max_{a ∈ A} Q^⋆(s, a)`. -/
def discountedOptVVal (M : DiscountedMDP S A) (s : S) : ℝ :=
  univ.sup' univ_nonempty (fun a ↦ discountedOptQVal M (s, a))
theorem discountedOptVVal_def (M : DiscountedMDP S A) :
    discountedOptVVal M = fun s ↦ univ.sup' univ_nonempty (fun a ↦ discountedOptQVal M (s, a)) :=
  by rfl
@[simp, grind =]
theorem discountedOptVVal_apply (M : DiscountedMDP S A) (s : S) :
    discountedOptVVal M s = univ.sup' univ_nonempty (fun a ↦ discountedOptQVal M (s, a)) := by rfl

/-- Initial-distribution optimal value `V^⋆(ρ) = ∫ s, V^⋆(s) ∂ρ`. -/
def discountedOptVInit (M : DiscountedMDP S A) (ρ : Measure S) : ℝ :=
  ∫ s, discountedOptVVal M s ∂ρ
theorem discountedOptVInit_def (M : DiscountedMDP S A) (ρ : Measure S) :
    discountedOptVInit M ρ = ∫ s, discountedOptVVal M s ∂ρ := by rfl
@[simp, grind =]
theorem discountedOptVInit_apply (M : DiscountedMDP S A) (ρ : Measure S) :
    discountedOptVInit M ρ = ∫ s, discountedOptVVal M s ∂ρ := by rfl

private theorem tendsto_qStarIter (M : DiscountedMDP S A) (sa : S × A) :
    Filter.Tendsto (fun N ↦ qStarIter M N sa) Filter.atTop (nhds (discountedOptQVal M sa)) := by
  refine (summable_qStarIter_diff M sa).hasSum.tendsto_sum_nat.congr fun N ↦ ?_
  rw [Finset.sum_range_sub (fun i ↦ qStarIter M i sa) N]; simp [qStarIter]

private theorem qStarIter_le_discountedOptQVal_and_sub_le (M : DiscountedMDP S A) (N : ℕ)
    (sa : S × A) : 0 ≤ discountedOptQVal M sa - qStarIter M N sa ∧
      discountedOptQVal M sa - qStarIter M N sa ≤ M.γ ^ N / (1 - M.γ) := by
  have hsum := summable_qStarIter_diff M sa
  have hpartial : ∑ i ∈ range N, (qStarIter M (i + 1) sa - qStarIter M i sa) = qStarIter M N sa :=
    by rw [Finset.sum_range_sub (fun i ↦ qStarIter M i sa) N]; simp [qStarIter]
  have hrem_eq : discountedOptQVal M sa - qStarIter M N sa =
      ∑' k : ℕ, (qStarIter M (k + N + 1) sa - qStarIter M (k + N) sa) := by
    change (∑' n : ℕ, (qStarIter M (n + 1) sa - qStarIter M n sa)) - qStarIter M N sa = _
    rw [← hsum.sum_add_tsum_nat_add N, hpartial, add_sub_cancel_left]
  rw [hrem_eq]
  have hshift := (summable_nat_add_iff N).mpr hsum
  refine ⟨tsum_nonneg fun k ↦ (qStarIter_step_diff_bounds M (k + N) sa).1, ?_⟩
  calc
    (∑' k : ℕ, (qStarIter M (k + N + 1) sa - qStarIter M (k + N) sa)) ≤ ∑' k : ℕ, M.γ ^ (k + N) :=
      hshift.tsum_le_tsum (fun k ↦ (qStarIter_step_diff_bounds M (k + N) sa).2)
        ((summable_nat_add_iff N).mpr (hasSum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).summable)
    _ = M.γ ^ N / (1 - M.γ) := by
      have hpow : (fun k : ℕ ↦ M.γ ^ (k + N)) = fun k ↦ M.γ ^ N * M.γ ^ k :=
        funext fun k ↦ by rw [pow_add, mul_comm]
      rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one, div_eq_mul_inv]

theorem measurable_discountedOptQVal (M : DiscountedMDP S A) : Measurable (discountedOptQVal M) :=
  measurable_of_tendsto_metrizable (measurable_qStarIter M)
    (tendsto_pi_nhds.mpr (tendsto_qStarIter M))
theorem measurable_discountedOptVVal (M : DiscountedMDP S A) : Measurable (discountedOptVVal M) :=
  measurable_sup'_univ (measurable_discountedOptQVal M)
theorem discountedOptQVal_nonneg (M : DiscountedMDP S A) (sa : S × A) :
    0 ≤ discountedOptQVal M sa := tsum_nonneg fun n ↦ (qStarIter_step_diff_bounds M n sa).1
theorem discountedOptQVal_le (M : DiscountedMDP S A) (sa : S × A) :
    discountedOptQVal M sa ≤ 1 / (1 - M.γ) := by
  rw [discountedOptQVal, one_div, ← tsum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one]
  exact (summable_qStarIter_diff M sa).tsum_le_tsum
    (fun n ↦ (qStarIter_step_diff_bounds M n sa).2)
    (hasSum_geometric_of_lt_one M.γ_nonneg M.γ_lt_one).summable
theorem abs_discountedOptQVal_le (M : DiscountedMDP S A) (sa : S × A) :
    |discountedOptQVal M sa| ≤ 1 / (1 - M.γ) := by
  rw [abs_of_nonneg (discountedOptQVal_nonneg M sa)]; exact discountedOptQVal_le M sa
theorem discountedOptVVal_nonneg (M : DiscountedMDP S A) (s : S) : 0 ≤ discountedOptVVal M s := by
  obtain ⟨a₀⟩ := ‹Nonempty A›; rw [discountedOptVVal_apply]
  exact (discountedOptQVal_nonneg M (s, a₀)).trans
    (le_sup' (fun a ↦ discountedOptQVal M (s, a)) (mem_univ a₀))
theorem discountedOptVVal_le (M : DiscountedMDP S A) (s : S) :
    discountedOptVVal M s ≤ 1 / (1 - M.γ) := by
  rw [discountedOptVVal_apply]
  exact sup'_le univ_nonempty _ fun a _ ↦ discountedOptQVal_le M (s, a)

/-- Bellman optimality equation `Q^⋆(s, a) = r(s, a) + γ ∫ s', V^⋆(s') ∂(P(s, a))`. -/
theorem discountedOptQVal_eq_bellmanOpt (M : DiscountedMDP S A) (sa : S × A) :
    discountedOptQVal M sa = M.r sa + M.γ * ∫ s', discountedOptVVal M s' ∂(M.P sa) := by
  have h_lhs : Filter.Tendsto (fun N ↦ qStarIter M (N + 1) sa) Filter.atTop
      (nhds (discountedOptQVal M sa)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_qStarIter M sa)
  let I_star := ∫ s', discountedOptVVal M s' ∂(M.P sa)
  have hint_vStar := integrable_of_measurable_bounded (M.P sa) (measurable_discountedOptVVal M)
    ⟨1 / (1 - M.γ), fun s' ↦ by
      rw [abs_of_nonneg (discountedOptVVal_nonneg M s')]; exact discountedOptVVal_le M s'⟩
  have h_squeeze : Filter.Tendsto (fun N ↦ ∫ s', vStarIter M N s' ∂(M.P sa)) Filter.atTop
      (nhds I_star) := by
    have hlow : Filter.Tendsto (fun N : ℕ ↦ I_star - M.γ ^ N / (1 - M.γ)) Filter.atTop
        (nhds I_star) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_nonneg M.γ_lt_one).div_const (1 - M.γ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun N ↦ ?_) fun N ↦ ?_
    · have hv_diff : ∀ s', discountedOptVVal M s' - vStarIter M N s' ≤ M.γ ^ N / (1 - M.γ) := by
        intro s'; rw [sub_le_iff_le_add, discountedOptVVal_apply]
        refine sup'_le univ_nonempty _ fun a' _ ↦ ?_
        have hle : qStarIter M N (s', a') ≤ vStarIter M N s' :=
          le_sup' (fun a'' ↦ qStarIter M N (s', a'')) (mem_univ a')
        linarith [(qStarIter_le_discountedOptQVal_and_sub_le M N (s', a')).2]
      have hsub : ∫ s', (discountedOptVVal M s' - vStarIter M N s') ∂(M.P sa) ≤
          M.γ ^ N / (1 - M.γ) :=
        (integral_mono (hint_vStar.sub (integrable_vStarIter M N (M.P sa)))
          (integrable_const _) hv_diff).trans (by simp)
      rw [integral_sub hint_vStar (integrable_vStarIter M N (M.P sa))] at hsub
      linarith
    · refine integral_mono (integrable_vStarIter M N (M.P sa)) hint_vStar fun s' ↦ ?_
      rw [discountedOptVVal_apply]; exact sup'_le univ_nonempty _ fun a' _ ↦
        (sub_nonneg.mp (qStarIter_le_discountedOptQVal_and_sub_le M N (s', a')).1).trans
          (le_sup' (fun a'' ↦ discountedOptQVal M (s', a'')) (mem_univ a'))
  exact tendsto_nhds_unique h_lhs (tendsto_const_nhds.add (tendsto_const_nhds.mul h_squeeze))

private def optMaximizerSet (M : DiscountedMDP S A) (e : Fin (Fintype.card A) ≃ A) (s : S) :
    Finset (Fin (Fintype.card A)) :=
  univ.filter fun i ↦ discountedOptQVal M (s, e i) = discountedOptVVal M s

private theorem optMaximizerSet_nonempty (M : DiscountedMDP S A) (e : Fin (Fintype.card A) ≃ A)
    (s : S) : (optMaximizerSet M e s).Nonempty := by
  obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' univ_nonempty (fun a' ↦ discountedOptQVal M (s, a'))
  exact ⟨e.symm a, mem_filter.mpr ⟨mem_univ _, by
    rw [e.apply_symm_apply, discountedOptVVal_apply]; exact ha.symm⟩⟩

private def optGreedyAction (M : DiscountedMDP S A) (s : S) : A :=
  let e := (Fintype.equivFin A).symm
  e ((optMaximizerSet M e s).min' (optMaximizerSet_nonempty M e s))

private theorem optGreedyAction_eq_iff (M : DiscountedMDP S A) (s : S) (a : A) :
    optGreedyAction M s = a ↔
      discountedOptQVal M (s, a) = discountedOptVVal M s ∧
        ∀ j : Fin (Fintype.card A), j < Fintype.equivFin A a →
          discountedOptQVal M (s, (Fintype.equivFin A).symm j) ≠ discountedOptVVal M s := by
  let e := (Fintype.equivFin A).symm
  have hinj : optGreedyAction M s = a ↔
      (optMaximizerSet M e s).min' (optMaximizerSet_nonempty M e s) = e.symm a :=
    ⟨fun h ↦ by dsimp only [optGreedyAction] at h; rw [← h, e.symm_apply_apply],
     fun h ↦ by dsimp only [optGreedyAction]; rw [h, e.apply_symm_apply]⟩
  rw [hinj]; constructor
  · intro hmin
    have hmem := min'_mem (optMaximizerSet M e s) (optMaximizerSet_nonempty M e s)
    rw [hmin] at hmem
    refine ⟨by simpa [optMaximizerSet] using (mem_filter.mp hmem).2, fun j hj hjeq ↦ ?_⟩
    have hle := min'_le (optMaximizerSet M e s) j (mem_filter.mpr ⟨mem_univ j, hjeq⟩)
    rw [hmin] at hle; exact hle.not_gt hj
  · rintro ⟨ha, hlt⟩
    refine le_antisymm (min'_le _ _ (mem_filter.mpr ⟨mem_univ _, by simpa using ha⟩))
      (le_min' _ _ _ fun j hj ↦ ?_)
    by_contra hnotle; exact hlt j (lt_of_not_ge hnotle) (mem_filter.mp hj).2

/-- Measurable deterministic greedy optimal policy selecting at each state `s` the first action
(under a fixed enumeration of `A`) achieving `discountedOptVVal M s`. -/
def discountedGreedyOptPolicy (M : DiscountedMDP S A) (s : S) (a : A) : ℝ := by
  classical
  exact if a = optGreedyAction M s then 1 else 0

theorem isStationaryPolicy_discountedGreedyOptPolicy (M : DiscountedMDP S A) :
    IsStationaryPolicy (discountedGreedyOptPolicy M) := by
  classical
  rw [isStationaryPolicy_iff]
  refine ⟨fun a ↦ ?_, fun s ↦ ⟨fun a _ ↦ ?_, ?_⟩⟩
  · have h_ind : (fun s : S ↦ discountedGreedyOptPolicy M s a) =
        {s : S | optGreedyAction M s = a}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext s; dsimp only [discountedGreedyOptPolicy]
      by_cases h : optGreedyAction M s = a
      · simp [h]
      · simp [h, Ne.symm h]
    have hset_eq : {s : S | optGreedyAction M s = a} =
        {s : S | discountedOptQVal M (s, a) = discountedOptVVal M s} ∩
          ⋂ j ∈ univ.filter (· < Fintype.equivFin A a),
            {s : S | discountedOptQVal M (s, (Fintype.equivFin A).symm j) =
              discountedOptVVal M s}ᶜ := by ext s; simp [optGreedyAction_eq_iff]
    rw [h_ind, hset_eq]
    have hq_meas : ∀ b : A, Measurable (fun s : S ↦ discountedOptQVal M (s, b)) := fun b ↦
      (measurable_discountedOptQVal M).comp (measurable_id.prodMk measurable_const)
    exact measurable_const.indicator
      ((measurableSet_eq_fun (hq_meas a) (measurable_discountedOptVVal M)).inter
        (Finset.measurableSet_biInter _ fun j _ ↦
          (measurableSet_eq_fun (hq_meas _) (measurable_discountedOptVVal M)).compl))
  · dsimp only [discountedGreedyOptPolicy]; split_ifs <;> norm_num
  · dsimp only [discountedGreedyOptPolicy]; simp

theorem discountedProxyV_discountedGreedyOptPolicy (M : DiscountedMDP S A) (s : S) :
    discountedProxyV (discountedOptQVal M) (discountedGreedyOptPolicy M) s =
      discountedOptVVal M s := by
  classical
  have hval := ((optGreedyAction_eq_iff M s (optGreedyAction M s)).mp rfl).1
  rw [discountedProxyV_apply]; dsimp only [discountedGreedyOptPolicy]; simpa using hval

theorem discountedQVal_discountedGreedyOptPolicy (M : DiscountedMDP S A) :
    discountedQVal M (discountedGreedyOptPolicy M)
      (isStationaryPolicy_discountedGreedyOptPolicy M) = discountedOptQVal M := by
  let π_opt := discountedGreedyOptPolicy M
  let hπ_opt := isStationaryPolicy_discountedGreedyOptPolicy M
  refine bellmanOp_fixedPoint_unique hπ_opt M (measurable_discountedQVal M π_opt hπ_opt)
    (measurable_discountedOptQVal M) ⟨1 / (1 - M.γ), abs_discountedQVal_le M π_opt hπ_opt⟩
    ⟨1 / (1 - M.γ), abs_discountedOptQVal_le M⟩ (discountedQVal_eq_bellmanOp_apply M π_opt hπ_opt)
    fun sa ↦ ?_
  rw [discountedBellmanOp_apply, discountedOptQVal_eq_bellmanOpt M sa]; congr 2
  exact (integral_congr_ae
    (Filter.Eventually.of_forall (discountedProxyV_discountedGreedyOptPolicy M))).symm

theorem discountedVVal_discountedGreedyOptPolicy (M : DiscountedMDP S A) :
    discountedVVal M (discountedGreedyOptPolicy M)
      (isStationaryPolicy_discountedGreedyOptPolicy M) = discountedOptVVal M := by
  ext s
  rw [discountedVVal_apply, discountedQVal_discountedGreedyOptPolicy M,
    discountedProxyV_discountedGreedyOptPolicy M]

theorem discountedQVal_le_discountedOptQVal (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) (sa : S × A) :
    discountedQVal M π hπ sa ≤ discountedOptQVal M sa := by
  refine bellmanOp_contraction_le hπ M
    (measurable_discountedQVal M π hπ) (measurable_discountedOptQVal M)
    ⟨1 / (1 - M.γ), abs_discountedQVal_le M π hπ⟩
    ⟨1 / (1 - M.γ), abs_discountedOptQVal_le M⟩ (fun sa' ↦ ?_) sa
  rw [← discountedQVal_eq_bellmanOp_apply M π hπ sa', sub_self]
  have hpv_le : ∀ s', discountedProxyV (discountedOptQVal M) π s' ≤ discountedOptVVal M s' := by
    intro s'; rw [discountedProxyV_apply, discountedOptVVal_apply]
    calc
      ∑ a : A, π s' a * discountedOptQVal M (s', a)
        ≤ ∑ a : A, π s' a * univ.sup' univ_nonempty (fun a' ↦ discountedOptQVal M (s', a')) :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (le_sup' (fun a' ↦ discountedOptQVal M (s', a')) (mem_univ a)) (hπ.nonneg s' a)
      _ = univ.sup' univ_nonempty (fun a' ↦ discountedOptQVal M (s', a')) := by
        rw [← sum_mul, hπ.sum_eq_one s', one_mul]
  have hint_pv := integrable_discountedProxyV (M.P sa') hπ (measurable_discountedOptQVal M)
    ⟨1 / (1 - M.γ), abs_discountedOptQVal_le M⟩
  have hint_vStar := integrable_of_measurable_bounded (M.P sa') (measurable_discountedOptVVal M)
    ⟨1 / (1 - M.γ), fun s' ↦ by
      rw [abs_of_nonneg (discountedOptVVal_nonneg M s')]; exact discountedOptVVal_le M s'⟩
  have hint_le := integral_mono hint_pv hint_vStar hpv_le
  rw [discountedBellmanOp_apply, discountedOptQVal_eq_bellmanOpt M sa']
  linarith [mul_le_mul_of_nonneg_left hint_le M.γ_nonneg]

theorem discountedVVal_le_discountedOptVVal (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) (s : S) :
    discountedVVal M π hπ s ≤ discountedOptVVal M s := by
  rw [discountedVVal_apply, discountedProxyV_apply, discountedOptVVal_apply]
  calc
    ∑ a : A, π s a * discountedQVal M π hπ (s, a)
      ≤ ∑ a : A, π s a * univ.sup' univ_nonempty (fun a' ↦ discountedOptQVal M (s, a')) :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          ((discountedQVal_le_discountedOptQVal M π hπ (s, a)).trans
            (le_sup' (fun a' ↦ discountedOptQVal M (s, a')) (mem_univ a))) (hπ.nonneg s a)
    _ = univ.sup' univ_nonempty (fun a' ↦ discountedOptQVal M (s, a')) := by
      rw [← sum_mul, hπ.sum_eq_one s, one_mul]

/-- Cumulative infinite-horizon regret `∑_{t=0}^{T-1} (V^⋆(ρ) - V^{π_t}(ρ))` over `T` rounds. -/
def discountedRegret (M : DiscountedMDP S A) (ρ : Measure S) (T : ℕ) (π_seq : ℕ → S → A → ℝ) :
    ℝ := ∑ t ∈ range T, (discountedOptVInit M ρ - discountedPolicyVInit M ρ (π_seq t))
theorem discountedRegret_def (M : DiscountedMDP S A) (ρ : Measure S) (T : ℕ)
    (π_seq : ℕ → S → A → ℝ) : discountedRegret M ρ T π_seq =
      ∑ t ∈ range T, (discountedOptVInit M ρ - discountedPolicyVInit M ρ (π_seq t)) := by rfl
@[simp, grind =]
theorem discountedRegret_zero (M : DiscountedMDP S A) (ρ : Measure S) (π_seq : ℕ → S → A → ℝ) :
    discountedRegret M ρ 0 π_seq = 0 := by simp [discountedRegret_def]
@[simp, grind =]
theorem discountedRegret_succ (M : DiscountedMDP S A) (ρ : Measure S) (T : ℕ)
    (π_seq : ℕ → S → A → ℝ) : discountedRegret M ρ (T + 1) π_seq =
      discountedRegret M ρ T π_seq +
        (discountedOptVInit M ρ - discountedPolicyVInit M ρ (π_seq T)) := by
  rw [discountedRegret_def, discountedRegret_def, sum_range_succ]
theorem discountedRegret_eq_sum_fin (M : DiscountedMDP S A) (ρ : Measure S) (T : ℕ)
    (π_seq : ℕ → S → A → ℝ) (hπ_seq : ∀ t < T, IsStationaryPolicy (π_seq t)) :
    discountedRegret M ρ T π_seq = ∑ i : Fin T,
      (discountedOptVInit M ρ - discountedVInit M ρ (π_seq i.1) (hπ_seq i.1 i.2)) := by
  rw [discountedRegret_def, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ ↦ by rw [discountedPolicyVInit_eq M ρ (hπ_seq i.1 i.2)]
theorem inf'_suboptimality_le_discountedRegret_div (M : DiscountedMDP S A) (ρ : Measure S)
    {T : ℕ} (hT : 0 < T) (π_seq : ℕ → S → A → ℝ) :
    (range T).inf' (nonempty_range_iff.mpr hT.ne')
        (fun t ↦ discountedOptVInit M ρ - discountedPolicyVInit M ρ (π_seq t)) ≤
      discountedRegret M ρ T π_seq / (T : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hT), mul_comm, discountedRegret_def]
  calc
    (T : ℝ) * (range T).inf' (nonempty_range_iff.mpr hT.ne')
        (fun t ↦ discountedOptVInit M ρ - discountedPolicyVInit M ρ (π_seq t))
      = ∑ _ ∈ range T, (range T).inf' (nonempty_range_iff.mpr hT.ne')
          (fun t ↦ discountedOptVInit M ρ - discountedPolicyVInit M ρ (π_seq t)) := by simp
    _ ≤ ∑ t ∈ range T, (discountedOptVInit M ρ - discountedPolicyVInit M ρ (π_seq t)) :=
      sum_le_sum fun t ht ↦ inf'_le _ ht

end OptimalValues

/-! ### 5. Primal-Dual Formulation and Infinite-Horizon VAC -/

section PrimalDualAndVAC
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A]

/-- Feasibility predicate for Bellman consistency: `f = ℙ^π f` pointwise on `S × A`. -/
def IsDiscountedBellmanConsistFeasible (M : DiscountedMDP S A) (f : S × A → ℝ)
    (π : S → A → ℝ) : Prop := ∀ sa, f sa = discountedBellmanOp M π f sa
theorem isDiscountedBellmanConsistFeasible_def (M : DiscountedMDP S A) (f : S × A → ℝ)
    (π : S → A → ℝ) : IsDiscountedBellmanConsistFeasible M f π =
      (∀ sa, f sa = discountedBellmanOp M π f sa) := by rfl
@[simp, grind =]
theorem isDiscountedBellmanConsistFeasible_iff {M : DiscountedMDP S A} {f : S × A → ℝ}
    {π : S → A → ℝ} : IsDiscountedBellmanConsistFeasible M f π ↔
      ∀ sa, f sa = discountedBellmanOp M π f sa := by rfl
theorem isDiscountedBellmanConsistFeasible_discountedQVal (M : DiscountedMDP S A) (π : S → A → ℝ)
    (hπ : IsStationaryPolicy π) :
    IsDiscountedBellmanConsistFeasible M (discountedQVal M π hπ) π :=
  isDiscountedBellmanConsistFeasible_iff.mpr (discountedQVal_eq_bellmanOp_apply M π hπ)

/-- Among bounded measurable functions `f`, the unique Bellman-consistent solution is `Q^π`. -/
theorem isDiscountedBellmanConsistFeasible_iff_eq_discountedQVal (M : DiscountedMDP S A)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {f : S × A → ℝ} (hf : Measurable f)
    (hbdd : ∃ C, ∀ sa, |f sa| ≤ C) :
    IsDiscountedBellmanConsistFeasible M f π ↔ f = discountedQVal M π hπ :=
  ⟨fun hfeas ↦ bellmanOp_fixedPoint_unique hπ M hf (measurable_discountedQVal M π hπ) hbdd
    ⟨1 / (1 - M.γ), abs_discountedQVal_le M π hπ⟩
    (isDiscountedBellmanConsistFeasible_iff.mp hfeas) (discountedQVal_eq_bellmanOp_apply M π hπ),
   fun h ↦ h ▸ isDiscountedBellmanConsistFeasible_discountedQVal M π hπ⟩

theorem discountedTDResidual_bellmanOp (M : DiscountedMDP S A) (π : S → A → ℝ) (f : S × A → ℝ)
    (ξ : (S × A) × S) (a' : A) :
    discountedTDResidual M f (discountedBellmanOp M π f) ξ a' =
      M.γ * (f (ξ.2, a') - ∫ s'', discountedProxyV f π s'' ∂(M.P ξ.1)) := by
  simp only [discountedTDResidual_apply, discountedBellmanOp_apply]; ring
theorem discountedTDResidual_sub_bellmanOp (M : DiscountedMDP S A) (π : S → A → ℝ)
    (f f' : S × A → ℝ) (ξ : (S × A) × S) (a' : A) :
    discountedTDResidual M f f' ξ a' -
        discountedTDResidual M f (discountedBellmanOp M π f) ξ a' =
      discountedBellmanOp M π f ξ.1 - f' ξ.1 := by
  simp only [discountedTDResidual_apply]; ring

/-- Squared Bellman residual `ℓ(f, (s, a), π) = ((ℙ^π f)(s, a) - f(s, a))^2`. -/
def discountedSqBellmanErr (M : DiscountedMDP S A) (f : S × A → ℝ) (sa : S × A) (π : S → A → ℝ) :
    ℝ := (discountedBellmanOp M π f sa - f sa) ^ 2
theorem discountedSqBellmanErr_def (M : DiscountedMDP S A) (f : S × A → ℝ) (sa : S × A)
    (π : S → A → ℝ) :
    discountedSqBellmanErr M f sa π = (discountedBellmanOp M π f sa - f sa) ^ 2 := by rfl
@[simp, grind =]
theorem discountedSqBellmanErr_apply (M : DiscountedMDP S A) (f : S × A → ℝ) (sa : S × A)
    (π : S → A → ℝ) :
    discountedSqBellmanErr M f sa π = (discountedBellmanOp M π f sa - f sa) ^ 2 := by rfl
theorem discountedSqBellmanErr_nonneg (M : DiscountedMDP S A) (f : S × A → ℝ) (sa : S × A)
    (π : S → A → ℝ) : 0 ≤ discountedSqBellmanErr M f sa π := by
  rw [discountedSqBellmanErr_apply]; exact sq_nonneg _

/-- Pointwise dual integrand `λ(s, a) ((ℙ^π f)(s, a) - f(s, a)) + (β(s, a) / 2) λ(s, a)^2` of the
regularized Lagrangian. -/
def discountedDualLagrangianIntegrand (M : DiscountedMDP S A) (β : S × A → ℝ) (f : S × A → ℝ)
    (π : S → A → ℝ) (lam : S × A → ℝ) (sa : S × A) : ℝ :=
  lam sa * (discountedBellmanOp M π f sa - f sa) + (β sa / 2) * (lam sa) ^ 2
theorem discountedDualLagrangianIntegrand_def (M : DiscountedMDP S A) (β : S × A → ℝ)
    (f : S × A → ℝ) (π : S → A → ℝ) (lam : S × A → ℝ) :
    discountedDualLagrangianIntegrand M β f π lam = fun sa ↦
      lam sa * (discountedBellmanOp M π f sa - f sa) + (β sa / 2) * (lam sa) ^ 2 := by rfl
@[simp, grind =]
theorem discountedDualLagrangianIntegrand_apply (M : DiscountedMDP S A) (β : S × A → ℝ)
    (f : S × A → ℝ) (π : S → A → ℝ) (lam : S × A → ℝ) (sa : S × A) :
    discountedDualLagrangianIntegrand M β f π lam sa =
      lam sa * (discountedBellmanOp M π f sa - f sa) + (β sa / 2) * (lam sa) ^ 2 := by rfl

/-- Population regularized Lagrangian objective with reference measure `ν` and weights `β`. -/
def discountedRegLagrangian (M : DiscountedMDP S A) (ρ : Measure S) (ν : Measure (S × A))
    (β : S × A → ℝ) (f : S × A → ℝ) (π : S → A → ℝ) (lam : S × A → ℝ) : ℝ :=
  (1 - M.γ) * discountedProxyVInit ρ f π +
    ∫ sa, discountedDualLagrangianIntegrand M β f π lam sa ∂ν
theorem discountedRegLagrangian_def (M : DiscountedMDP S A) (ρ : Measure S) (ν : Measure (S × A))
    (β : S × A → ℝ) (f : S × A → ℝ) (π : S → A → ℝ) (lam : S × A → ℝ) :
    discountedRegLagrangian M ρ ν β f π lam = (1 - M.γ) * discountedProxyVInit ρ f π +
      ∫ sa, discountedDualLagrangianIntegrand M β f π lam sa ∂ν := by rfl

/-- Repaired Dai–Baird quadratic reparameterization identity for `lam = (q - g) / β` (`β ≠ 0`). -/
theorem daiBaird_reparam_identity {β δ q g : ℝ} (hβ : β ≠ 0) :
    ((q - g) / β) * (δ - q) + (β / 2) * ((q - g) / β) ^ 2 =
      -(1 / (2 * β)) * ((δ - q) ^ 2 - (δ - g) ^ 2) := by field_simp; ring

/-- Action-averaged squared TD residual on transition tuple `ξ = ((s, a), s')`. -/
def discountedExpectedSqTD (M : DiscountedMDP S A) (f g : S × A → ℝ) (π : S → A → ℝ)
    (ξ : (S × A) × S) : ℝ := ∑ a' : A, π ξ.2 a' * (discountedTDResidual M f g ξ a') ^ 2
theorem discountedExpectedSqTD_def (M : DiscountedMDP S A) (f g : S × A → ℝ) (π : S → A → ℝ) :
    discountedExpectedSqTD M f g π =
      fun ξ ↦ ∑ a' : A, π ξ.2 a' * (discountedTDResidual M f g ξ a') ^ 2 := by rfl
@[simp, grind =]
theorem discountedExpectedSqTD_apply (M : DiscountedMDP S A) (f g : S × A → ℝ) (π : S → A → ℝ)
    (ξ : (S × A) × S) : discountedExpectedSqTD M f g π ξ =
      ∑ a' : A, π ξ.2 a' * (discountedTDResidual M f g ξ a') ^ 2 := by rfl

/-- Reparameterized population primal-dual objective under the dual substitution
`λ(s, a) = (f(s, a) - g(s, a)) / β(s, a)`. -/
def discountedPopReparamObj (M : DiscountedMDP S A) (ρ : Measure S) (ν : Measure (S × A))
    (β : S × A → ℝ) (f g : S × A → ℝ) (π : S → A → ℝ) : ℝ :=
  (1 - M.γ) * discountedProxyVInit ρ f π - ∫ sa, (1 / (2 * β sa)) *
    ∫ s', (discountedExpectedSqTD M f f π (sa, s') -
      discountedExpectedSqTD M f g π (sa, s')) ∂(M.P sa) ∂ν
theorem discountedPopReparamObj_def (M : DiscountedMDP S A) (ρ : Measure S) (ν : Measure (S × A))
    (β : S × A → ℝ) (f g : S × A → ℝ) (π : S → A → ℝ) :
    discountedPopReparamObj M ρ ν β f g π =
      (1 - M.γ) * discountedProxyVInit ρ f π - ∫ sa, (1 / (2 * β sa)) *
        ∫ s', (discountedExpectedSqTD M f f π (sa, s') -
          discountedExpectedSqTD M f g π (sa, s')) ∂(M.P sa) ∂ν := by rfl

/-- Equivalence between `discountedRegLagrangian` under `lam = (f - g) / β` and
`discountedPopReparamObj`. -/
theorem discountedRegLagrangian_reparam_eq (M : DiscountedMDP S A) (ρ : Measure S)
    (ν : Measure (S × A)) {β f g : S × A → ℝ} (hβ : ∀ sa, β sa ≠ 0) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (hf : Measurable f) (hbdd : ∃ C, ∀ sa, |f sa| ≤ C) :
    discountedRegLagrangian M ρ ν β f π (fun sa ↦ (f sa - g sa) / β sa) =
      discountedPopReparamObj M ρ ν β f g π := by
  have h_pt : ∀ sa : S × A,
      discountedDualLagrangianIntegrand M β f π (fun sa' ↦ (f sa' - g sa') / β sa') sa =
        -((1 / (2 * β sa)) * ∫ s', (discountedExpectedSqTD M f f π (sa, s') -
          discountedExpectedSqTD M f g π (sa, s')) ∂(M.P sa)) := fun sa ↦ by
    have h_inner : ∀ s' : S,
        discountedExpectedSqTD M f f π (sa, s') - discountedExpectedSqTD M f g π (sa, s') =
          (2 * g sa - 2 * f sa) * (M.r sa + M.γ * discountedProxyV f π s') +
            (f sa ^ 2 - g sa ^ 2) := fun s' ↦ by
      have h_alg : ∀ a' : A,
          π s' a' * (discountedTDResidual M f f (sa, s') a') ^ 2 -
              π s' a' * (discountedTDResidual M f g (sa, s') a') ^ 2 =
            (2 * g sa - 2 * f sa) * (M.r sa * π s' a') +
              (2 * g sa - 2 * f sa) * (M.γ * (π s' a' * f (s', a'))) +
              π s' a' * (f sa ^ 2 - g sa ^ 2) := fun a' ↦ by
        simp only [discountedTDResidual_apply]; ring
      rw [discountedExpectedSqTD_apply, discountedExpectedSqTD_apply, ← sum_sub_distrib]
      simp_rw [h_alg]
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
        ← sum_mul, hπ.sum_eq_one s', mul_one, one_mul, discountedProxyV_apply]
      ring
    have hint_pv := integrable_discountedProxyV (M.P sa) hπ hf hbdd
    have hint_lin : Integrable (fun s' ↦ M.r sa + M.γ * discountedProxyV f π s') (M.P sa) :=
      (integrable_const _).add (hint_pv.const_mul M.γ)
    have h_int_eval :
        ∫ s', (discountedExpectedSqTD M f f π (sa, s') -
            discountedExpectedSqTD M f g π (sa, s')) ∂(M.P sa) =
          (2 * g sa - 2 * f sa) * discountedBellmanOp M π f sa + (f sa ^ 2 - g sa ^ 2) := by
      simp_rw [h_inner]
      rw [integral_add (hint_lin.const_mul _) (integrable_const _), integral_const_mul,
        integral_add (integrable_const _) (hint_pv.const_mul M.γ), integral_const_mul]
      simp [discountedBellmanOp_apply]
    rw [h_int_eval, discountedDualLagrangianIntegrand_apply]
    have hβ_sa := hβ sa; field_simp; ring
  rw [discountedRegLagrangian_def, discountedPopReparamObj_def]
  simp_rw [h_pt]; rw [integral_neg]; ring

/-- Empirical cumulative squared temporal-difference loss on dataset `D : List ((S × A) × S)`. -/
def discountedEmpiricalTDLoss (M : DiscountedMDP S A) (D : List ((S × A) × S))
    (f g : S × A → ℝ) (π : S → A → ℝ) : ℝ := (D.map (discountedExpectedSqTD M f g π)).sum
theorem discountedEmpiricalTDLoss_def (M : DiscountedMDP S A) (D : List ((S × A) × S))
    (f g : S × A → ℝ) (π : S → A → ℝ) :
    discountedEmpiricalTDLoss M D f g π = (D.map (discountedExpectedSqTD M f g π)).sum := by rfl
@[simp, grind =]
theorem discountedEmpiricalTDLoss_nil (M : DiscountedMDP S A) (f g : S × A → ℝ) (π : S → A → ℝ) :
    discountedEmpiricalTDLoss M [] f g π = 0 := by rfl
@[simp, grind =]
theorem discountedEmpiricalTDLoss_ofFn {t : ℕ} (M : DiscountedMDP S A)
    (ξ : Fin t → (S × A) × S) (f g : S × A → ℝ) (π : S → A → ℝ) :
    discountedEmpiricalTDLoss M (List.ofFn ξ) f g π =
      ∑ i : Fin t, discountedExpectedSqTD M f g π (ξ i) := by
  rw [discountedEmpiricalTDLoss_def, List.map_ofFn, List.sum_ofFn]; rfl

/-- Empirical minimax Bellman-residual loss `ℒ_t(f, π)` over `Qcal` and dataset `D`. -/
def discountedEmpiricalLoss (M : DiscountedMDP S A) (Qcal : Set (S × A → ℝ))
    (D : List ((S × A) × S)) (f : S × A → ℝ) (π : S → A → ℝ) : ℝ :=
  discountedEmpiricalTDLoss M D f f π -
    sInf ((fun g ↦ discountedEmpiricalTDLoss M D f g π) '' Qcal)
theorem discountedEmpiricalLoss_def (M : DiscountedMDP S A) (Qcal : Set (S × A → ℝ))
    (D : List ((S × A) × S)) (f : S × A → ℝ) (π : S → A → ℝ) :
    discountedEmpiricalLoss M Qcal D f π = discountedEmpiricalTDLoss M D f f π -
      sInf ((fun g ↦ discountedEmpiricalTDLoss M D f g π) '' Qcal) := by rfl
@[simp, grind =]
theorem discountedEmpiricalLoss_apply (M : DiscountedMDP S A) (Qcal : Set (S × A → ℝ))
    (D : List ((S × A) × S)) (f : S × A → ℝ) (π : S → A → ℝ) :
    discountedEmpiricalLoss M Qcal D f π = discountedEmpiricalTDLoss M D f f π -
      sInf ((fun g ↦ discountedEmpiricalTDLoss M D f g π) '' Qcal) := by rfl

private theorem bddBelow_empiricalTDLoss_image (M : DiscountedMDP S A) (Qcal : Set (S × A → ℝ))
    (D : List ((S × A) × S)) (f : S × A → ℝ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    BddBelow ((fun g ↦ discountedEmpiricalTDLoss M D f g π) '' Qcal) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨g, _, rfl⟩; dsimp only; rw [discountedEmpiricalTDLoss_def]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨ξ, _, rfl⟩
    rw [discountedExpectedSqTD_apply]
    exact sum_nonneg fun a' _ ↦ mul_nonneg (hπ.nonneg ξ.2 a') (sq_nonneg _)

theorem sub_le_discountedEmpiricalLoss_of_mem (M : DiscountedMDP S A) {Qcal : Set (S × A → ℝ)}
    (D : List ((S × A) × S)) (f : S × A → ℝ) {g₀ : S × A → ℝ} (hg₀ : g₀ ∈ Qcal)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    discountedEmpiricalTDLoss M D f f π - discountedEmpiricalTDLoss M D f g₀ π ≤
      discountedEmpiricalLoss M Qcal D f π := by
  rw [discountedEmpiricalLoss_def]
  exact sub_le_sub_left
    (csInf_le (bddBelow_empiricalTDLoss_image M Qcal D f hπ) ⟨g₀, hg₀, rfl⟩) _

/-- Empirical Value-Incentivized Actor-Critic objective `(1 - γ) V^π_f(ρ) - α ℒ_t(f, π)`. -/
def discountedVACObjective (M : DiscountedMDP S A) (ρ : Measure S) (Qcal : Set (S × A → ℝ))
    (α : ℝ) (D : List ((S × A) × S)) (f : S × A → ℝ) (π : S → A → ℝ) : ℝ :=
  (1 - M.γ) * discountedProxyVInit ρ f π - α * discountedEmpiricalLoss M Qcal D f π
theorem discountedVACObjective_def (M : DiscountedMDP S A) (ρ : Measure S)
    (Qcal : Set (S × A → ℝ)) (α : ℝ) (D : List ((S × A) × S)) (f : S × A → ℝ) (π : S → A → ℝ) :
    discountedVACObjective M ρ Qcal α D f π =
      (1 - M.γ) * discountedProxyVInit ρ f π - α * discountedEmpiricalLoss M Qcal D f π := by rfl
@[simp, grind =]
theorem discountedVACObjective_apply (M : DiscountedMDP S A) (ρ : Measure S)
    (Qcal : Set (S × A → ℝ)) (α : ℝ) (D : List ((S × A) × S)) (f : S × A → ℝ) (π : S → A → ℝ) :
    discountedVACObjective M ρ Qcal α D f π =
      (1 - M.γ) * discountedProxyVInit ρ f π - α * discountedEmpiricalLoss M Qcal D f π := by rfl

/-- Stochastic execution of the infinite-horizon Value-Incentivized Actor-Critic method over `T`
iterations on a filtered probability space `(Ω, μ, ℱ)`. -/
structure DiscountedVACRun {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (M : DiscountedMDP S A) (ρ : Measure S) (Qcal : Set (S × A → ℝ)) (Pcal : Set (S → A → ℝ))
    (hPcal_sub : Pcal ⊆ stationaryPolicySpace S A) (α : ℝ) (T : ℕ)
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) where
  /-- The underlying sample measure `μ` is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- Sequence of value-function estimates `f_t`. -/
  f : ℕ → Ω → S × A → ℝ
  /-- Sequence of policies `π_t`. -/
  π : ℕ → Ω → S → A → ℝ
  /-- Sequence of sampled transition tuples `ξ_t = ((s_t, a_t), s'_t)`. -/
  ξ : ℕ → Ω → (S × A) × S
  /-- Each iterate `f t ω` belongs to `Qcal`. -/
  f_mem : ∀ t < T, ∀ ω, f t ω ∈ Qcal
  /-- Each iterate `π t ω` belongs to `Pcal`. -/
  π_mem : ∀ t < T, ∀ ω, π t ω ∈ Pcal
  /-- Optimality of `(f t ω, π t ω)` for the empirical VAC objective at round `t`. -/
  maximizes : ∀ t < T, ∀ ω, ∀ f' ∈ Qcal, ∀ π' ∈ Pcal,
    discountedVACObjective M ρ Qcal α (List.ofFn (fun i : Fin t ↦ ξ i.1 ω)) f' π' ≤
      discountedVACObjective M ρ Qcal α (List.ofFn (fun i : Fin t ↦ ξ i.1 ω)) (f t ω) (π t ω)
  /-- Each sampled transition `ξ t` is `ℱ (t + 1)`-measurable. -/
  measurable_ξ : ∀ t < T, Measurable[ℱ (t + 1)] (ξ t)
  /-- Visitation-measure integrals under `π t` are `ℱ t`-strongly measurable. -/
  adapted_visitation : ∀ t (ht : t < T), ∀ g : S × A → ℝ, Measurable g →
    (∃ C, ∀ sa, |g sa| ≤ C) → StronglyMeasurable[ℱ t] (fun ω ↦
      ∫ sa, g sa ∂(discountedVisitationMeasure M ρ (π t ω) (hPcal_sub (π_mem t ht ω))))
  /-- Conditional expectation of `g (ξ t ω)` given `ℱ t` matches the geometric-horizon sampler law
  for policy `π t ω`. -/
  condExp_ξ : ∀ t (ht : t < T), ∀ g : (S × A) × S → ℝ, Measurable g →
    (∃ C, ∀ x, |g x| ≤ C) → μ[fun ω ↦ g (ξ t ω) | ℱ t] =ᵐ[μ] fun ω ↦
      ∫ x, g x ∂(samplerOutputMeasure M ρ (π t ω) (hPcal_sub (π_mem t ht ω)))

/-- Optimism inequality for any iterate `t < T` of `DiscountedVACRun`. -/
theorem DiscountedVACRun.proxyVInit_diff_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {M : DiscountedMDP S A} {ρ : Measure S} {Qcal : Set (S × A → ℝ)} {Pcal : Set (S → A → ℝ)}
    {hPcal_sub : Pcal ⊆ stationaryPolicySpace S A} {α : ℝ} {T : ℕ} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (run : DiscountedVACRun M ρ Qcal Pcal hPcal_sub α T μ ℱ)
    {t : ℕ} (ht : t < T) (ω : Ω) {fStar : S × A → ℝ} (hfStar : fStar ∈ Qcal)
    {piTilde : S → A → ℝ} (hpiTilde : piTilde ∈ Pcal) :
    discountedProxyVInit ρ fStar piTilde - discountedProxyVInit ρ (run.f t ω) (run.π t ω) ≤
      (α / (1 - M.γ)) *
        (discountedEmpiricalLoss M Qcal (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω)) fStar piTilde -
          discountedEmpiricalLoss M Qcal (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω))
            (run.f t ω) (run.π t ω)) := by
  have hmax := run.maximizes t ht ω fStar hfStar piTilde hpiTilde
  simp only [discountedVACObjective_apply] at hmax
  rw [div_mul_eq_mul_div, le_div_iff₀ M.one_sub_γ_pos, mul_comm]
  linarith

/-- Conditional expectation of `g (run.ξ t ω)` given `ℱ t` via `discountedVisitationMeasure`. -/
theorem DiscountedVACRun.condExp_ξ_visitation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {M : DiscountedMDP S A} {ρ : Measure S} [IsProbabilityMeasure ρ] {Qcal : Set (S × A → ℝ)}
    {Pcal : Set (S → A → ℝ)} {hPcal_sub : Pcal ⊆ stationaryPolicySpace S A} {α : ℝ} {T : ℕ}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (run : DiscountedVACRun M ρ Qcal Pcal hPcal_sub α T μ ℱ) {t : ℕ} (ht : t < T)
    {g : (S × A) × S → ℝ} (hg : Measurable g) (hbdd : ∃ C, ∀ x, |g x| ≤ C) :
    μ[fun ω ↦ g (run.ξ t ω) | ℱ t] =ᵐ[μ] fun ω ↦
      ∫ sa, (∫ s', g (sa, s') ∂(M.P sa))
        ∂(discountedVisitationMeasure M ρ (run.π t ω) (hPcal_sub (run.π_mem t ht ω))) := by
  filter_upwards [run.condExp_ξ t ht g hg hbdd] with ω hω
  let hπ : IsStationaryPolicy (run.π t ω) := hPcal_sub (run.π_mem t ht ω)
  have hcomp := samplerOutputMeasure_eq_compProd M ρ (run.π t ω) hπ
  rw [hω, hcomp]
  exact Measure.integral_compProd (integrable_of_measurable_bounded _ hg hbdd)

end PrimalDualAndVAC

end Papers.arxiv_2506_22401
