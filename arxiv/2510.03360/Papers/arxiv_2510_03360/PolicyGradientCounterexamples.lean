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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Papers.arxiv_2510_03360.PolicyGradientMDP
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Banach-Space Counterexamples for Deterministic Policy Gradient Regularity

This module constructs genuine function-space counterexamples on the infinite-dimensional Banach
space $C([0, 1], \mathbb{R})$ demonstrating that the regularization hypotheses literally printed
in Appendix B, Theorem 1 of Z. Zhao et al., *Physics-informed Neural-operator Predictive Control
for Drag Reduction in Turbulent Flows*, `arXiv:2510.03360v1`, do not suffice without explicit
policy parameter differentiability and local policy-derivative domination. All results are proved
under standard Lean axioms.

## Main Definitions and Results

* `Papers.arxiv_2510_03360.UnitIntervalFunc`: the Banach space $C([0, 1], \mathbb{R})$ of
  continuous real-valued functions on $[0, 1]$ equipped with the supremum norm and Borel
  $\sigma$-algebra.
* `Papers.arxiv_2510_03360.exists_nondiff_policy_counterexample_on_continuousMap`: constructs a
  Markov decision process on $C([0, 1], \mathbb{R})$ with a non-atomic probability reference
  measure satisfying all literal continuity and uniform bound hypotheses of Appendix B, Theorem 1,
  yet whose policy $\mu_\theta$ and performance objective $J(\mu_\theta)$ both fail to be
  differentiable at $\theta = 0$.
* `Papers.arxiv_2510_03360.exists_unbounded_policy_fderiv_counterexample_on_continuousMap`:
  constructs a Markov decision process on $C([0, 1], \mathbb{R})$ with a non-atomic probability
  reference measure satisfying all literal hypotheses of Appendix B, Theorem 1 together with
  everywhere parameter differentiability of $\theta \mapsto \mu_\theta(x)$ and joint continuity of
  $(\theta, x) \mapsto D_\theta \mu_\theta(x)$, yet whose policy-gradient integrand fails to be
  Bochner integrable and whose objective $J(\mu_\theta)$ is not differentiable at $\theta = 0$
  due to unboundedness of $\|D_\theta \mu_\theta(x)\|$ on the non-compact state space
  $C([0, 1], \mathbb{R})$.
-/

public section

namespace Papers.arxiv_2510_03360

open MeasureTheory Filter
open scoped Topology ENNReal

/-- Continuous real-valued functions on the compact unit interval `[0, 1]`, equipped with the
supremum Banach norm and Borel measurable structure. -/
abbrev UnitIntervalFunc : Type := C(Set.Icc (0 : ℝ) 1, ℝ)

/-! ### Point Evaluation, Constant Embedding, and Shared Constant-Kernel MDP -/

private def pt0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩

private noncomputable def evalPt0 : UnitIntervalFunc →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f pt0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using f.norm_coe_le_norm pt0)

@[simp]
private theorem evalPt0_apply (f : UnitIntervalFunc) : evalPt0 f = f pt0 := rfl

private theorem norm_evalPt0_le : ‖evalPt0‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def constCLM : ℝ →L[ℝ] UnitIntervalFunc :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : UnitIntervalFunc)

@[simp]
private theorem constCLM_apply_pt (s : ℝ) (t : Set.Icc (0 : ℝ) 1) : constCLM s t = s := by
  simp [constCLM]

private theorem map_constCLM_singleton_eq_zero {ρ : Measure ℝ} (hρ : ∀ s : ℝ, ρ {s} = 0)
    (f : UnitIntervalFunc) : (Measure.map constCLM ρ) {f} = 0 := by
  rw [Measure.map_apply constCLM.continuous.measurable (measurableSet_singleton f)]
  refine measure_mono_null (fun s hs ↦ ?_) (hρ (f pt0))
  have hsf : constCLM s = f := hs
  simpa only [Set.mem_singleton_iff, constCLM_apply_pt] using congr($hsf pt0)

private def unitInitialDensity : UnitIntervalFunc → ℝ := fun _ ↦ 1

private def unitTransitionDensity :
    UnitIntervalFunc → UnitIntervalFunc → UnitIntervalFunc → ℝ := fun _ _ _ ↦ 1

private noncomputable def sinEvalReward : UnitIntervalFunc → UnitIntervalFunc → ℝ :=
  fun _ a ↦ Real.sin (a pt0)

private theorem hasFDerivAt_sinEvalReward (x a : UnitIntervalFunc) :
    HasFDerivAt (sinEvalReward x) (Real.cos (a pt0) • evalPt0) a := by
  change HasFDerivAt (fun a' ↦ Real.sin (evalPt0 a')) (Real.cos (evalPt0 a) • evalPt0) a
  exact (Real.hasDerivAt_sin (evalPt0 a)).comp_hasFDerivAt a evalPt0.hasFDerivAt

private theorem fderiv_sinEvalReward (x a : UnitIntervalFunc) :
    fderiv ℝ (sinEvalReward x) a = Real.cos (a pt0) • evalPt0 :=
  (hasFDerivAt_sinEvalReward x a).fderiv

private theorem continuous_uncurry_sinEvalReward :
    Continuous (Function.uncurry sinEvalReward) :=
  Real.continuous_sin.comp (evalPt0.continuous.comp continuous_snd)

private theorem continuous_fderiv_sinEvalReward :
    Continuous (fun q : UnitIntervalFunc × UnitIntervalFunc ↦
      fderiv ℝ (sinEvalReward q.1) q.2) := by
  simp_rw [fderiv_sinEvalReward]
  exact (Real.continuous_cos.comp (evalPt0.continuous.comp continuous_snd)).smul continuous_const

private theorem norm_fderiv_sinEvalReward_lt_two (x a : UnitIntervalFunc) :
    ‖fderiv ℝ (sinEvalReward x) a‖ < 2 := by
  rw [fderiv_sinEvalReward]
  calc
    ‖Real.cos (a pt0) • evalPt0‖ ≤ ‖Real.cos (a pt0)‖ * ‖evalPt0‖ :=
      ContinuousLinearMap.opNorm_smul_le (Real.cos (a pt0)) evalPt0
    _ ≤ 1 * 1 := by
      rw [Real.norm_eq_abs]
      exact mul_le_mul (Real.abs_cos_le_one (a pt0)) norm_evalPt0_le
        (ContinuousLinearMap.opNorm_nonneg evalPt0) zero_le_one
    _ < 2 := by norm_num

private theorem fderiv_unitTransitionDensity (x' x a : UnitIntervalFunc) :
    fderiv ℝ (unitTransitionDensity x' x) a = 0 := fderiv_const_apply (1 : ℝ)

private theorem norm_fderiv_unitTransitionDensity_le_two (x' x a : UnitIntervalFunc) :
    ‖fderiv ℝ (unitTransitionDensity x' x) a‖ ≤ 2 := by
  rw [fderiv_unitTransitionDensity, ContinuousLinearMap.opNorm_zero]; norm_num

private theorem stepTransitionDensity_unit_eq_one (ν : Measure UnitIntervalFunc)
    [IsProbabilityMeasure ν] (π : UnitIntervalFunc → UnitIntervalFunc) (k : ℕ)
    (x x' : UnitIntervalFunc) :
    stepTransitionDensity ν unitTransitionDensity π k x x' = 1 := by
  induction k generalizing x x' with
  | zero => rw [stepTransitionDensity_zero]; rfl
  | succ k ih =>
    rw [stepTransitionDensity_succ]; simp_rw [ih, mul_one]; simp [unitTransitionDensity]

private theorem discountedOccupancyDensity_unit_eq_two (ν : Measure UnitIntervalFunc)
    [IsProbabilityMeasure ν] (π : UnitIntervalFunc → UnitIntervalFunc) (x' : UnitIntervalFunc) :
    discountedOccupancyDensity ν unitInitialDensity unitTransitionDensity (1 / 2) π x' = 2 := by
  have hmarg :
      ∀ t, marginalStateDensity ν unitInitialDensity unitTransitionDensity π t x' = 1 := by
    intro t; cases t with
    | zero => rw [marginalStateDensity_zero]; rfl
    | succ k =>
      rw [marginalStateDensity_succ]
      simp [stepTransitionDensity_unit_eq_one ν π k, unitInitialDensity]
  rw [discountedOccupancyDensity_apply]
  simp_rw [hmarg, mul_one]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private theorem performanceObjective_unit_eq (ν : Measure UnitIntervalFunc)
    [IsProbabilityMeasure ν] {π : UnitIntervalFunc → UnitIntervalFunc} (hπ : Continuous π) :
    performanceObjective ν unitInitialDensity unitTransitionDensity sinEvalReward (1 / 2) π =
      2 * ∫ x, Real.sin (π x pt0) ∂ν := by
  rw [performanceObjective_eq_integral_occupancy (b := 2) ν (by norm_num) (by norm_num)
    (p₁ := unitInitialDensity) (p := unitTransitionDensity) continuous_const continuous_const
    continuous_uncurry_sinEvalReward hπ (fun _ ↦ zero_le_one) (by simp [unitInitialDensity])
    (fun _ ↦ by norm_num [unitInitialDensity]) (fun _ _ _ ↦ zero_le_one)
    (fun _ _ ↦ by simp [unitTransitionDensity]) (fun _ _ _ ↦ by norm_num [unitTransitionDensity])
    (fun _ a ↦ (Real.abs_sin_le_one (a pt0)).trans (by norm_num))]
  simp_rw [discountedOccupancyDensity_unit_eq_two ν π, sinEvalReward]
  exact integral_const_mul 2 _

private theorem differentiable_actionValue_unit (ν : Measure UnitIntervalFunc)
    [IsProbabilityMeasure ν] {π : UnitIntervalFunc → UnitIntervalFunc} (hπ : Continuous π)
    (x : UnitIntervalFunc) :
    Differentiable ℝ (actionValue ν unitTransitionDensity sinEvalReward (1 / 2) π x) :=
  differentiable_actionValue (b := 2) (L := 2) ν (by norm_num) (by norm_num)
    (p := unitTransitionDensity) continuous_const continuous_uncurry_sinEvalReward hπ
    (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ by simp [unitTransitionDensity])
    (fun _ _ _ ↦ by norm_num [unitTransitionDensity])
    (fun _ a ↦ (Real.abs_sin_le_one (a pt0)).trans (by norm_num))
    (fun _ _ ↦ differentiable_const 1)
    (by simp_rw [fderiv_unitTransitionDensity]; exact continuous_const)
    norm_fderiv_unitTransitionDensity_le_two
    (fun y a ↦ (hasFDerivAt_sinEvalReward y a).differentiableAt) x

private theorem continuous_fderiv_actionValue_unit (ν : Measure UnitIntervalFunc)
    [IsProbabilityMeasure ν] {μ : ℝ → UnitIntervalFunc → UnitIntervalFunc}
    (hμ : Continuous (Function.uncurry μ)) :
    Continuous (fun q : ℝ × UnitIntervalFunc × UnitIntervalFunc ↦
      fderiv ℝ (actionValue ν unitTransitionDensity sinEvalReward (1 / 2) (μ q.1) q.2.1)
        q.2.2) :=
  continuous_fderiv_actionValue_param (b := 2) (L := 2) ν (by norm_num) (by norm_num)
    (p := unitTransitionDensity) continuous_const continuous_uncurry_sinEvalReward hμ
    (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ by simp [unitTransitionDensity])
    (fun _ _ _ ↦ by norm_num [unitTransitionDensity])
    (fun _ a ↦ (Real.abs_sin_le_one (a pt0)).trans (by norm_num))
    (fun _ _ ↦ differentiable_const 1)
    (by simp_rw [fderiv_unitTransitionDensity]; exact continuous_const)
    norm_fderiv_unitTransitionDensity_le_two
    (fun y a ↦ (hasFDerivAt_sinEvalReward y a).differentiableAt) continuous_fderiv_sinEvalReward

private theorem fderiv_actionValue_unit_eq (ν : Measure UnitIntervalFunc)
    [IsProbabilityMeasure ν] {π : UnitIntervalFunc → UnitIntervalFunc} (hπ : Continuous π)
    (x a : UnitIntervalFunc) :
    fderiv ℝ (actionValue ν unitTransitionDensity sinEvalReward (1 / 2) π x) a =
      Real.cos (a pt0) • evalPt0 := by
  rw [fderiv_actionValue (b := 2) (L := 2) ν (by norm_num) (by norm_num)
    (p := unitTransitionDensity) continuous_const continuous_uncurry_sinEvalReward hπ
    (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ by simp [unitTransitionDensity])
    (fun _ _ _ ↦ by norm_num [unitTransitionDensity])
    (fun _ a' ↦ (Real.abs_sin_le_one (a' pt0)).trans (by norm_num))
    (fun _ _ ↦ differentiable_const 1)
    (by simp_rw [fderiv_unitTransitionDensity]; exact continuous_const)
    norm_fderiv_unitTransitionDensity_le_two
    (fun y a' ↦ (hasFDerivAt_sinEvalReward y a').differentiableAt) x a]
  simp [fderiv_unitTransitionDensity, fderiv_sinEvalReward]

/-! ### Counterexample 1: Continuous Non-Differentiable Policy -/

private noncomputable def unifFuncMeasure : Measure UnitIntervalFunc :=
  Measure.map constCLM (volume.restrict (Set.Icc (0 : ℝ) 1))

private theorem isProbabilityMeasure_unifFuncMeasure : IsProbabilityMeasure unifFuncMeasure := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  exact (Measure.isProbabilityMeasure_map_iff constCLM.continuous.aemeasurable).mpr hprob

private theorem unifFuncMeasure_singleton (f : UnitIntervalFunc) : unifFuncMeasure {f} = 0 :=
  map_constCLM_singleton_eq_zero
    (fun s ↦ nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {s}).trans (by simp))) f

private noncomputable def absPolicy (θ : ℝ) (_ : UnitIntervalFunc) : UnitIntervalFunc :=
  constCLM |θ|

private theorem continuous_uncurry_absPolicy : Continuous (Function.uncurry absPolicy) :=
  constCLM.continuous.comp (continuous_abs.comp continuous_fst)

private theorem not_differentiableAt_zero_of_even_of_right_deriv {g h : ℝ → ℝ} {r : ℝ}
    (heven : ∀ θ, g (-θ) = g θ) (hpos : ∀ θ : ℝ, 0 ≤ θ → g θ = h θ)
    (hh : HasDerivAt h r 0) (hr : r ≠ 0) : ¬ DifferentiableAt ℝ g 0 := by
  intro hg
  have hd : HasDerivAt g (deriv g 0) 0 := hg.hasDerivAt
  have hd' : HasDerivAt g (deriv g 0) (-(0 : ℝ)) := by simpa using hd
  have hneg : HasDerivAt (fun θ ↦ g (-θ)) (-deriv g 0) 0 := by
    simpa [Function.comp_def] using hd'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  simp only [heven] at hneg
  have hd0 : deriv g 0 = 0 := by linarith [hd.unique hneg]
  have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right
      atTop 1 tendsto_natCast_atTop_atTop),
      Filter.Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity)⟩
  have hlim_g : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (g ((n : ℝ) + 1)⁻¹ - g 0))
      atTop (𝓝 (deriv g 0)) := by
    simpa [Function.comp_def, slope_def_field] using hd.tendsto_slope_zero.comp hseq
  have hlim_h : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (h ((n : ℝ) + 1)⁻¹ - h 0))
      atTop (𝓝 r) := by
    simpa [Function.comp_def, slope_def_field] using hh.tendsto_slope_zero.comp hseq
  have hcongr : (fun n : ℕ ↦ ((n : ℝ) + 1) * (g ((n : ℝ) + 1)⁻¹ - g 0)) =
      (fun n : ℕ ↦ ((n : ℝ) + 1) * (h ((n : ℝ) + 1)⁻¹ - h 0)) := by
    ext n; rw [hpos ((n : ℝ) + 1)⁻¹ (by positivity), hpos 0 le_rfl]
  rw [hcongr] at hlim_g
  exact hr (hd0 ▸ tendsto_nhds_unique hlim_g hlim_h).symm

private theorem not_differentiableAt_absPolicy_zero (x : UnitIntervalFunc) :
    ¬ DifferentiableAt ℝ (fun θ ↦ absPolicy θ x) 0 := by
  intro hdiff
  have h_abs : DifferentiableAt ℝ (fun θ : ℝ ↦ |θ|) 0 := by
    simpa [Function.comp_def, absPolicy] using evalPt0.differentiableAt.comp (0 : ℝ) hdiff
  exact not_differentiableAt_zero_of_even_of_right_deriv
    (fun θ ↦ abs_neg θ) (fun _ hθ ↦ abs_of_nonneg hθ) (hasDerivAt_id (0 : ℝ)) one_ne_zero h_abs

private theorem not_differentiableAt_performanceObjective_absPolicy_zero :
    ¬ DifferentiableAt ℝ (fun θ ↦ performanceObjective unifFuncMeasure unitInitialDensity
      unitTransitionDensity sinEvalReward (1 / 2) (absPolicy θ)) 0 := by
  have : IsProbabilityMeasure unifFuncMeasure := isProbabilityMeasure_unifFuncMeasure
  have hJ : (fun θ ↦ performanceObjective unifFuncMeasure unitInitialDensity
      unitTransitionDensity sinEvalReward (1 / 2) (absPolicy θ)) =
      fun θ ↦ 2 * Real.sin |θ| := by
    ext θ
    rw [performanceObjective_unit_eq unifFuncMeasure (π := absPolicy θ) continuous_const]
    simp [absPolicy]
  rw [hJ]
  have hh : HasDerivAt (fun θ : ℝ ↦ 2 * Real.sin θ) 2 0 := by
    simpa using (Real.hasDerivAt_sin 0).const_mul 2
  exact not_differentiableAt_zero_of_even_of_right_deriv
    (fun θ ↦ by simp [abs_neg]) (fun θ hθ ↦ by rw [abs_of_nonneg hθ]) hh (by norm_num)

/-- Counterexample on the infinite-dimensional Banach space `C([0, 1], ℝ)` showing that joint
continuity of the transition density, state-action value action derivative, deterministic policy,
reward, reward action derivative, and initial density together with strict uniform supremum bounds
(without parameter differentiability of `θ ↦ μ θ x`) do not imply differentiability of
`θ ↦ μ θ x` or of the performance objective `θ ↦ J(μ_θ)` at `θ = 0`, even when `ν` is a
non-atomic probability measure on `C([0, 1], ℝ)`. -/
theorem exists_nondiff_policy_counterexample_on_continuousMap :
    ∃ (ν : Measure UnitIntervalFunc) (p₁ : UnitIntervalFunc → ℝ)
      (p : UnitIntervalFunc → UnitIntervalFunc → UnitIntervalFunc → ℝ)
      (r : UnitIntervalFunc → UnitIntervalFunc → ℝ) (γ : ℝ)
      (μ : ℝ → UnitIntervalFunc → UnitIntervalFunc) (b L : ℝ),
      IsProbabilityMeasure ν ∧ (∀ f : UnitIntervalFunc, ν {f} = 0) ∧
      0 ≤ γ ∧ γ < 1 ∧ (∀ x, 0 ≤ p₁ x) ∧ (∫ x, p₁ x ∂ν = 1) ∧
      (∀ x' x a, 0 ≤ p x' x a) ∧ (∀ x a, ∫ x', p x' x a ∂ν = 1) ∧
      Continuous (fun q : UnitIntervalFunc × UnitIntervalFunc × UnitIntervalFunc ↦
        p q.1 q.2.1 q.2.2) ∧
      (∀ θ x, Differentiable ℝ (actionValue ν p r γ (μ θ) x)) ∧
      Continuous (fun q : ℝ × UnitIntervalFunc × UnitIntervalFunc ↦
        fderiv ℝ (actionValue ν p r γ (μ q.1) q.2.1) q.2.2) ∧
      Continuous (Function.uncurry μ) ∧ Continuous (Function.uncurry r) ∧
      (∀ x, Differentiable ℝ (r x)) ∧
      Continuous (fun q : UnitIntervalFunc × UnitIntervalFunc ↦ fderiv ℝ (r q.1) q.2) ∧
      Continuous p₁ ∧ (∀ x' x, Differentiable ℝ (p x' x)) ∧
      Continuous (fun q : UnitIntervalFunc × UnitIntervalFunc × UnitIntervalFunc ↦
        fderiv ℝ (p q.1 q.2.1) q.2.2) ∧
      (∀ x, p₁ x < b) ∧ (∀ x' x a, p x' x a < b) ∧ (∀ x a, ‖r x a‖ < b) ∧
      (∀ x' x a, ‖fderiv ℝ (p x' x) a‖ < L) ∧ (∀ x a, ‖fderiv ℝ (r x) a‖ < L) ∧
      (∀ x : UnitIntervalFunc, ¬ DifferentiableAt ℝ (fun θ ↦ μ θ x) 0) ∧
      ¬ DifferentiableAt ℝ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) 0 := by
  have : IsProbabilityMeasure unifFuncMeasure := isProbabilityMeasure_unifFuncMeasure
  refine ⟨unifFuncMeasure, unitInitialDensity, unitTransitionDensity, sinEvalReward,
    1 / 2, absPolicy, 2, 2, inferInstance, unifFuncMeasure_singleton,
    by norm_num, by norm_num, fun _ ↦ zero_le_one, by simp [unitInitialDensity],
    fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [unitTransitionDensity], continuous_const,
    fun θ ↦ differentiable_actionValue_unit unifFuncMeasure (π := absPolicy θ) continuous_const,
    continuous_fderiv_actionValue_unit unifFuncMeasure continuous_uncurry_absPolicy,
    continuous_uncurry_absPolicy, continuous_uncurry_sinEvalReward,
    fun x a ↦ (hasFDerivAt_sinEvalReward x a).differentiableAt, continuous_fderiv_sinEvalReward,
    continuous_const, fun _ _ ↦ differentiable_const 1,
    by simp_rw [fderiv_unitTransitionDensity]; exact continuous_const,
    fun _ ↦ by norm_num [unitInitialDensity], fun _ _ _ ↦ by norm_num [unitTransitionDensity],
    fun _ a ↦ by
      rw [Real.norm_eq_abs]; exact (Real.abs_sin_le_one (a pt0)).trans_lt (by norm_num),
    fun _ _ _ ↦ by rw [fderiv_unitTransitionDensity, ContinuousLinearMap.opNorm_zero]; norm_num,
    norm_fderiv_sinEvalReward_lt_two, not_differentiableAt_absPolicy_zero,
    not_differentiableAt_performanceObjective_absPolicy_zero⟩

/-! ### Counterexample 2: Smooth Policy with Unbounded Derivative on Non-Compact Space -/

private noncomputable def expRealMeasure : Measure ℝ :=
  (volume.restrict (Set.Ici (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (Real.exp (-s)))

private noncomputable def expFuncMeasure : Measure UnitIntervalFunc :=
  Measure.map constCLM expRealMeasure

private theorem isProbabilityMeasure_expRealMeasure : IsProbabilityMeasure expRealMeasure := by
  refine ⟨?_⟩
  rw [expRealMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Filter.Eventually.of_forall fun s ↦ (Real.exp_pos (-s)).le),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

private theorem isProbabilityMeasure_expFuncMeasure : IsProbabilityMeasure expFuncMeasure :=
  (Measure.isProbabilityMeasure_map_iff constCLM.continuous.aemeasurable).mpr
    isProbabilityMeasure_expRealMeasure

private theorem expFuncMeasure_singleton (f : UnitIntervalFunc) : expFuncMeasure {f} = 0 :=
  map_constCLM_singleton_eq_zero (fun s ↦ by
    rw [expRealMeasure, withDensity_apply _ (measurableSet_singleton s)]
    have hzero : (volume.restrict (Set.Ici (0 : ℝ))).restrict {s} = 0 :=
      Measure.restrict_eq_zero.mpr
        (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {s}).trans (by simp)))
    simp [hzero]) f

private noncomputable def expPolicy (θ : ℝ) (x : UnitIntervalFunc) : UnitIntervalFunc :=
  constCLM (θ * Real.exp (x pt0))

private theorem continuous_uncurry_expPolicy : Continuous (Function.uncurry expPolicy) :=
  constCLM.continuous.comp
    (continuous_fst.mul (Real.continuous_exp.comp (evalPt0.continuous.comp continuous_snd)))

private theorem hasFDerivAt_expPolicy (x : UnitIntervalFunc) (θ : ℝ) :
    HasFDerivAt (fun θ' ↦ expPolicy θ' x)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (constCLM (Real.exp (x pt0)))) θ := by
  have heq : (fun θ' : ℝ ↦ expPolicy θ' x) =
      fun θ' : ℝ ↦ θ' • constCLM (Real.exp (x pt0)) := by
    ext θ'; rw [expPolicy, ← map_smul, smul_eq_mul]
  rw [heq]
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (constCLM (Real.exp (x pt0)))).hasFDerivAt

private theorem fderiv_expPolicy (x : UnitIntervalFunc) (θ : ℝ) :
    fderiv ℝ (fun θ' ↦ expPolicy θ' x) θ =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (constCLM (Real.exp (x pt0))) :=
  (hasFDerivAt_expPolicy x θ).fderiv

private theorem continuous_fderiv_expPolicy :
    Continuous (fun q : ℝ × UnitIntervalFunc ↦ fderiv ℝ (fun θ ↦ expPolicy θ q.2) q.1) := by
  simp_rw [fderiv_expPolicy]
  let L := ContinuousLinearMap.smulRightL ℝ ℝ UnitIntervalFunc (ContinuousLinearMap.id ℝ ℝ)
  exact L.continuous.comp
    (constCLM.continuous.comp (Real.continuous_exp.comp (evalPt0.continuous.comp continuous_snd)))

private theorem not_integrable_expPolicy_grad_at_zero :
    ¬ Integrable (fun x ↦
      discountedOccupancyDensity expFuncMeasure unitInitialDensity unitTransitionDensity
        (1 / 2) (expPolicy 0) x •
        ((fderiv ℝ (actionValue expFuncMeasure unitTransitionDensity sinEvalReward
          (1 / 2) (expPolicy 0) x) (expPolicy 0 x)).comp
          (fderiv ℝ (fun θ ↦ expPolicy θ x) 0))) expFuncMeasure := by
  have : IsProbabilityMeasure expFuncMeasure := isProbabilityMeasure_expFuncMeasure
  intro hint
  have happ : Integrable (fun x : UnitIntervalFunc ↦ 2 * Real.exp (x pt0)) expFuncMeasure := by
    refine ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integrable_comp hint).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hπ0 : Continuous (expPolicy 0) :=
      continuous_uncurry_expPolicy.comp (continuous_const.prodMk continuous_id)
    dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply, smul_apply,
      ContinuousLinearMap.comp_apply]
    rw [discountedOccupancyDensity_unit_eq_two expFuncMeasure (expPolicy 0) x,
      fderiv_actionValue_unit_eq expFuncMeasure hπ0 x (expPolicy 0 x), fderiv_expPolicy x 0]
    simp [expPolicy]
  have hreal : Integrable (fun s : ℝ ↦ 2 * Real.exp s) expRealMeasure := by
    have hmeas : AEStronglyMeasurable (fun x : UnitIntervalFunc ↦ 2 * Real.exp (x pt0))
        expFuncMeasure :=
      (continuous_const.mul (Real.continuous_exp.comp evalPt0.continuous)).aestronglyMeasurable
    simpa [Function.comp_def] using
      (integrable_map_measure hmeas constCLM.continuous.aemeasurable).mp happ
  have hdens := (integrable_withDensity_iff (by fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hreal
  have hconst : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ici (0 : ℝ)) volume := by
    refine hdens.congr (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos (-s)).le]
    calc
      2 * Real.exp s * Real.exp (-s) = 2 * Real.exp (s + -s) := by rw [Real.exp_add]; ring
      _ = 2 := by simp
  rcases (integrableOn_const_iff (by simp)).mp hconst with h2 | hvol
  · norm_num at h2
  · simp [Real.volume_Ici] at hvol

private theorem half_le_sin_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.sin u := by
  let φ : ℝ → ℝ := Real.sin - fun t ↦ t / 2
  have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (Real.continuous_sin.sub (continuous_id.div_const 2)).continuousOn
      (Real.differentiable_sin.sub (differentiable_id.div_const 2)).differentiableOn fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have ht1 : t ≤ 1 := (interior_subset ht).2
    have hderiv : HasDerivAt φ (Real.cos t - 1 / 2) t := by
      simpa [φ] using (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).div_const 2)
    rw [hderiv.deriv, sub_nonneg, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨ht0, ht1.trans (by linarith [Real.pi_gt_three])⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      (ht1.trans (by linarith [Real.pi_gt_three]))
  have h0 : φ 0 ≤ φ u := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  simp only [φ, Pi.sub_apply, Real.sin_zero] at h0; linarith

private theorem integrableOn_sin_exp_neg (θ : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.sin (θ * Real.exp s) * Real.exp (-s)) (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop) (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s))]
  exact mul_le_of_le_one_left (Real.exp_pos (-s)).le (Real.abs_sin_le_one _)

private theorem performanceObjective_expPolicy_eq (θ : ℝ) :
    performanceObjective expFuncMeasure unitInitialDensity unitTransitionDensity
      sinEvalReward (1 / 2) (expPolicy θ) =
      2 * ∫ s in Set.Ioi (0 : ℝ), Real.sin (θ * Real.exp s) * Real.exp (-s) := by
  have : IsProbabilityMeasure expFuncMeasure := isProbabilityMeasure_expFuncMeasure
  have hπ : Continuous (expPolicy θ) :=
    continuous_uncurry_expPolicy.comp (continuous_const.prodMk continuous_id)
  rw [performanceObjective_unit_eq expFuncMeasure hπ]; congr 1
  have hmeas : AEStronglyMeasurable (fun x : UnitIntervalFunc ↦ Real.sin (expPolicy θ x pt0))
      expFuncMeasure :=
    (Real.continuous_sin.comp (evalPt0.continuous.comp hπ)).aestronglyMeasurable
  rw [expFuncMeasure, integral_map constCLM.continuous.aemeasurable hmeas]
  simp_rw [expPolicy, constCLM_apply_pt]
  rw [expRealMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [ENNReal.toReal_ofReal (Real.exp_pos (-s)).le, smul_eq_mul, mul_comm]

private theorem performanceObjective_expPolicy_lower_bound (N : ℕ) :
    ((N : ℝ) - 2) * Real.exp (-(N : ℝ)) ≤
      performanceObjective expFuncMeasure unitInitialDensity unitTransitionDensity
        sinEvalReward (1 / 2) (expPolicy (Real.exp (-(N : ℝ)))) := by
  set θ : ℝ := Real.exp (-(N : ℝ))
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hint := integrableOn_sin_exp_neg θ
  rw [performanceObjective_expPolicy_eq θ, ← Set.Ioc_union_Ioi_eq_Ioi hN0,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hN0))]
  have hleft : (N : ℝ) * (θ / 2) ≤
      ∫ s in Set.Ioc (0 : ℝ) (N : ℝ), Real.sin (θ * Real.exp s) * Real.exp (-s) := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ θ / 2) (Set.Ioc (0 : ℝ) (N : ℝ)) :=
      integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hmono := setIntegral_mono_on hconst_int (hint.mono_set Set.Ioc_subset_Ioi_self)
      measurableSet_Ioc fun s hs ↦ by
        have hu1 : θ * Real.exp s ≤ 1 := by
          have hprod : θ * Real.exp s = Real.exp (s - (N : ℝ)) := by rw [← Real.exp_add]; ring_nf
          rw [hprod]; exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr hs.2)
        have hsin : (θ * Real.exp s) / 2 ≤ Real.sin (θ * Real.exp s) :=
          half_le_sin_of_mem_Icc (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hu1
        calc
          θ / 2 = (θ / 2) * Real.exp (s + -s) := by simp
          _ = ((θ * Real.exp s) / 2) * Real.exp (-s) := by rw [Real.exp_add]; ring
          _ ≤ Real.sin (θ * Real.exp s) * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right hsin (Real.exp_pos (-s)).le
    simpa [setIntegral_const, Real.volume_real_Ioc_of_le hN0, smul_eq_mul] using hmono
  have hright : -θ ≤
      ∫ s in Set.Ioi (N : ℝ), Real.sin (θ * Real.exp s) * Real.exp (-s) := by
    have hneg_int : IntegrableOn (fun s : ℝ ↦ -Real.exp (-s)) (Set.Ioi (N : ℝ)) :=
      (integrableOn_exp_neg_Ioi (N : ℝ)).neg
    have hmono := setIntegral_mono_on hneg_int (hint.mono_set (Set.Ioi_subset_Ioi hN0))
      measurableSet_Ioi fun s _ ↦ by
        linarith [mul_le_mul_of_nonneg_right (Real.neg_one_le_sin (θ * Real.exp s))
          (Real.exp_pos (-s)).le]
    rw [integral_neg, integral_exp_neg_Ioi] at hmono; exact hmono
  linarith

private theorem not_differentiableAt_performanceObjective_expPolicy_zero :
    ¬ DifferentiableAt ℝ (fun θ ↦ performanceObjective expFuncMeasure unitInitialDensity
      unitTransitionDensity sinEvalReward (1 / 2) (expPolicy θ)) 0 := by
  set J : ℝ → ℝ := fun θ ↦ performanceObjective expFuncMeasure unitInitialDensity
    unitTransitionDensity sinEvalReward (1 / 2) (expPolicy θ)
  intro hJ
  have hJ0 : J 0 = 0 := by dsimp only [J]; rw [performanceObjective_expPolicy_eq 0]; simp
  have hd : HasDerivAt J (deriv J 0) 0 := hJ.hasDerivAt
  have hseq : Tendsto (fun N : ℕ ↦ Real.exp (-(N : ℝ))) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
      Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).ne'⟩
  have hlim : Tendsto (fun N : ℕ ↦ (Real.exp (-(N : ℝ)))⁻¹ * (J (Real.exp (-(N : ℝ))) - J 0))
      atTop (𝓝 (deriv J 0)) := by
    simpa [Function.comp_def, slope_def_field] using hd.tendsto_slope_zero.comp hseq
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 hlim).2 (deriv J 0 + 1)
    (by linarith))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (deriv J 0 + 3)
  let N := max N₀ N₁
  have hlt : (Real.exp (-(N : ℝ)))⁻¹ * (J (Real.exp (-(N : ℝ))) - J 0) < deriv J 0 + 1 :=
    hN₀ N (le_max_left _ _)
  have hge : (N : ℝ) - 2 ≤ (Real.exp (-(N : ℝ)))⁻¹ * (J (Real.exp (-(N : ℝ))) - J 0) := by
    rw [hJ0, sub_zero]
    calc
      (N : ℝ) - 2 = (Real.exp (-(N : ℝ)))⁻¹ * (((N : ℝ) - 2) * Real.exp (-(N : ℝ))) := by
        field_simp [(Real.exp_pos _).ne']
      _ ≤ (Real.exp (-(N : ℝ)))⁻¹ * J (Real.exp (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left (performanceObjective_expPolicy_lower_bound N)
          (inv_nonneg.mpr (Real.exp_pos _).le)
  have hN_gt : deriv J 0 + 3 < (N : ℝ) := hN₁.trans_le (Nat.cast_le.mpr (le_max_right N₀ N₁))
  linarith

/-- Counterexample on the infinite-dimensional Banach space `C([0, 1], ℝ)` showing that even when
`ν` is a non-atomic probability measure on `C([0, 1], ℝ)`, `θ ↦ μ θ x` is differentiable
everywhere for every state `x`, and `(θ, x) ↦ fderiv ℝ (fun θ' ↦ μ θ' x) θ` is jointly
continuous, omitting a domination hypothesis on `‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖` over the
non-compact state space `C([0, 1], ℝ)` causes both Bochner integrability of the policy-gradient
integrand and differentiability of `θ ↦ J(μ_θ)` at `θ = 0` to fail. -/
theorem exists_unbounded_policy_fderiv_counterexample_on_continuousMap :
    ∃ (ν : Measure UnitIntervalFunc) (p₁ : UnitIntervalFunc → ℝ)
      (p : UnitIntervalFunc → UnitIntervalFunc → UnitIntervalFunc → ℝ)
      (r : UnitIntervalFunc → UnitIntervalFunc → ℝ) (γ : ℝ)
      (μ : ℝ → UnitIntervalFunc → UnitIntervalFunc) (b L : ℝ),
      IsProbabilityMeasure ν ∧ (∀ f : UnitIntervalFunc, ν {f} = 0) ∧
      0 ≤ γ ∧ γ < 1 ∧ (∀ x, 0 ≤ p₁ x) ∧ (∫ x, p₁ x ∂ν = 1) ∧
      (∀ x' x a, 0 ≤ p x' x a) ∧ (∀ x a, ∫ x', p x' x a ∂ν = 1) ∧
      Continuous (fun q : UnitIntervalFunc × UnitIntervalFunc × UnitIntervalFunc ↦
        p q.1 q.2.1 q.2.2) ∧
      (∀ θ x, Differentiable ℝ (actionValue ν p r γ (μ θ) x)) ∧
      Continuous (fun q : ℝ × UnitIntervalFunc × UnitIntervalFunc ↦
        fderiv ℝ (actionValue ν p r γ (μ q.1) q.2.1) q.2.2) ∧
      Continuous (Function.uncurry μ) ∧
      (∀ x : UnitIntervalFunc, Differentiable ℝ (fun θ ↦ μ θ x)) ∧
      Continuous (fun q : ℝ × UnitIntervalFunc ↦ fderiv ℝ (fun θ ↦ μ θ q.2) q.1) ∧
      Continuous (Function.uncurry r) ∧ (∀ x, Differentiable ℝ (r x)) ∧
      Continuous (fun q : UnitIntervalFunc × UnitIntervalFunc ↦ fderiv ℝ (r q.1) q.2) ∧
      Continuous p₁ ∧ (∀ x' x, Differentiable ℝ (p x' x)) ∧
      Continuous (fun q : UnitIntervalFunc × UnitIntervalFunc × UnitIntervalFunc ↦
        fderiv ℝ (p q.1 q.2.1) q.2.2) ∧
      (∀ x, p₁ x < b) ∧ (∀ x' x a, p x' x a < b) ∧ (∀ x a, ‖r x a‖ < b) ∧
      (∀ x' x a, ‖fderiv ℝ (p x' x) a‖ < L) ∧ (∀ x a, ‖fderiv ℝ (r x) a‖ < L) ∧
      ¬ Integrable (fun x ↦ discountedOccupancyDensity ν p₁ p γ (μ 0) x •
        ((fderiv ℝ (actionValue ν p r γ (μ 0) x) (μ 0 x)).comp
          (fderiv ℝ (fun θ ↦ μ θ x) 0))) ν ∧
      ¬ DifferentiableAt ℝ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) 0 := by
  have : IsProbabilityMeasure expFuncMeasure := isProbabilityMeasure_expFuncMeasure
  refine ⟨expFuncMeasure, unitInitialDensity, unitTransitionDensity, sinEvalReward,
    1 / 2, expPolicy, 2, 2, inferInstance, expFuncMeasure_singleton,
    by norm_num, by norm_num, fun _ ↦ zero_le_one, by simp [unitInitialDensity],
    fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [unitTransitionDensity], continuous_const,
    fun θ ↦ differentiable_actionValue_unit expFuncMeasure
      (continuous_uncurry_expPolicy.comp (continuous_const.prodMk continuous_id)),
    continuous_fderiv_actionValue_unit expFuncMeasure continuous_uncurry_expPolicy,
    continuous_uncurry_expPolicy, fun x θ ↦ (hasFDerivAt_expPolicy x θ).differentiableAt,
    continuous_fderiv_expPolicy, continuous_uncurry_sinEvalReward,
    fun x a ↦ (hasFDerivAt_sinEvalReward x a).differentiableAt, continuous_fderiv_sinEvalReward,
    continuous_const, fun _ _ ↦ differentiable_const 1,
    by simp_rw [fderiv_unitTransitionDensity]; exact continuous_const,
    fun _ ↦ by norm_num [unitInitialDensity], fun _ _ _ ↦ by norm_num [unitTransitionDensity],
    fun _ a ↦ by
      rw [Real.norm_eq_abs]; exact (Real.abs_sin_le_one (a pt0)).trans_lt (by norm_num),
    fun _ _ _ ↦ by rw [fderiv_unitTransitionDensity, ContinuousLinearMap.opNorm_zero]; norm_num,
    norm_fderiv_sinEvalReward_lt_two, not_integrable_expPolicy_grad_at_zero,
    not_differentiableAt_performanceObjective_expPolicy_zero⟩

end Papers.arxiv_2510_03360

end
