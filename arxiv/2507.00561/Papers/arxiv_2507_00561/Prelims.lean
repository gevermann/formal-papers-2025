module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Preliminary API and Carrier Witnesses for Stochastic Graphon Games with Interventions

This module supplies reusable preliminary lemmas for the definitions in
`Papers.«arxiv-2507.00561».Defs`, together with compiled positive and negative carrier witnesses
verifying joint satisfiability and non-vacuity of the standing assumptions under standard Lean
axioms:

1. Basic inner-product, norm, convexity, closedness, and partition-cell identities for
   `networkInner`, `networkNormSq`, `boundedActionBall`, and `uniformPartitionCell`.
2. Rescaled network aggregate and adjacency-matrix properties (`sparseNetworkAggregate`,
   `weightedSampleMatrix`, `simpleGraphMatrix`).
3. Norm and $2\times$ triangle-inequality approximation bounds for `approxNetworkIntervention`.
4. Strong concavity, Gâteaux differentiability, and `AssumptionU` for `lqUtility`.
5. Concrete nontrivial filtered probability space witness for `ProgDomain`, `ActionSpace`, and
   `ActionProfileSpace`, together with positive and negative witnesses for `AssumptionU`,
   `AssumptionGraphon`, `AssumptionAx`, `AssumptionU2`, `IsJointlyLipschitzUtility`,
   `AssumptionNetwork`, `AssumptionSpectralRadiusNetwork`, `AssumptionExternalityNetwork`,
   `AssumptionSpectralRadiusGraphon`, `AssumptionExternalityGraphon`, and
   `AssumptionLipschitzGraphon`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace unitInterval

/-! ### 1. Product inner product, squared norm, bounded ball, and partition cells -/

/-- Symmetry of the $N$-player product inner product `networkInner`. -/
theorem networkInner_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (a b : Fin N → H) :
    networkInner a b = networkInner b a := by
  simp only [networkInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm (b i) (a i)

/-- The self-inner product `networkInner a a` equals `networkNormSq a`. -/
@[simp]
theorem networkInner_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (a : Fin N → H) :
    networkInner a a = networkNormSq a := by
  simp only [networkInner_def, networkNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (a i)

/-- The squared product norm `networkNormSq a` is nonnegative. -/
theorem networkNormSq_nonneg {H : Type*} [NormedAddCommGroup H] {N : ℕ} (a : Fin N → H) :
    0 ≤ networkNormSq a := by
  rw [networkNormSq_def]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖a i‖

/-- `networkNormSq a = 0` if and only if `a = 0`. -/
@[simp]
theorem networkNormSq_eq_zero_iff {H : Type*} [NormedAddCommGroup H] {N : ℕ} (a : Fin N → H) :
    networkNormSq a = 0 ↔ a = 0 := by
  rw [networkNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖a i‖)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h
    ext i
    exact h i
  · intro h i
    simp [h]

/-- The $L^2([0, 1]; H)$ inner product of step profiles equals $N^{-1}$ times `networkInner`. -/
theorem inner_stepProfile_eq_inv_mul_networkInner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] (a b : Fin N → H) :
    ⟪stepProfile a, stepProfile b⟫_ℝ = (N : ℝ)⁻¹ * networkInner a b := by
  rw [networkInner_def, inner_stepProfile]

/-- The squared $L^2([0, 1]; H)$ norm of a step profile equals $N^{-1}$ times `networkNormSq`. -/
theorem norm_stepProfile_sq_eq_inv_mul_networkNormSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} [NeZero N] (a : Fin N → H) :
    ‖stepProfile a‖ ^ 2 = (N : ℝ)⁻¹ * networkNormSq a := by
  rw [networkNormSq_def, norm_stepProfile_sq]

/-- Zero lies in `boundedActionBall M` whenever `0 ≤ M`. -/
theorem zero_mem_boundedActionBall {H : Type*} [NormedAddCommGroup H] {M : ℝ} (hM : 0 ≤ M) :
    (0 : H) ∈ boundedActionBall M := by
  simpa [mem_boundedActionBall_iff] using hM

/-- `boundedActionBall M` is nonempty whenever `0 ≤ M`. -/
theorem nonempty_boundedActionBall {H : Type*} [NormedAddCommGroup H] {M : ℝ} (hM : 0 ≤ M) :
    (boundedActionBall (H := H) M).Nonempty :=
  ⟨0, zero_mem_boundedActionBall hM⟩

/-- `boundedActionBall M` is convex in any real normed space. -/
theorem convex_boundedActionBall {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (M : ℝ) :
    Convex ℝ (boundedActionBall (H := H) M) := by
  rw [boundedActionBall_def]
  exact convex_closedBall 0 M

/-- `boundedActionBall M` is closed in any normed additive commutative group. -/
theorem isClosed_boundedActionBall {H : Type*} [NormedAddCommGroup H] (M : ℝ) :
    IsClosed (boundedActionBall (H := H) M) := by
  rw [boundedActionBall_def]
  exact Metric.isClosed_closedBall

/-- Each cell of the uniform $N$-partition of $[0, 1]$ is measurable. -/
theorem measurableSet_uniformPartitionCell (N : ℕ) [NeZero N] (i : Fin N) :
    MeasurableSet (uniformPartitionCell N i) := by
  rw [uniformPartitionCell_def, preimage_cellFin_singleton]
  exact measurableSet_preimage_cellIdx N (i : ℕ)

/-- Each cell of the uniform $N$-partition of $[0, 1]$ has Lebesgue measure $N^{-1}$. -/
theorem volume_uniformPartitionCell (N : ℕ) [NeZero N] (i : Fin N) :
    (volume : Measure unitInterval) (uniformPartitionCell N i) = (N : ℝ≥0∞)⁻¹ := by
  rw [uniformPartitionCell_def, preimage_cellFin_singleton]
  exact volume_preimage_cellIdx i.isLt

/-! ### 2. Rescaled network aggregates and sampled adjacency matrices -/

/-- With sparsity parameter `κ = 1`, `sparseNetworkAggregate` reduces to `networkAggregate`. -/
@[simp]
theorem sparseNetworkAggregate_one {H : Type*} [AddCommMonoid H] [Module ℝ H] {N : ℕ}
    (G : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → H) :
    sparseNetworkAggregate 1 G a = networkAggregate G a := by
  ext i
  simp [sparseNetworkAggregate_apply]

/-- Applying the rescaled step-kernel operator to a step profile reproduces the step profile of
`sparseNetworkAggregate`. -/
theorem toVectorL2CLM_smul_stepKernel_stepProfile {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {N : ℕ} [NeZero N]
    (κ : ℝ) (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) (a : Fin N → H) :
    kernelVectorL2CLM H (κ⁻¹ • stepKernel G hG) (stepProfile a) =
      stepProfile (sparseNetworkAggregate κ G a) := by
  rw [stepKernel_def, ← symmKernelOfSymmMatrix_smul κ⁻¹ hG,
    kernelVectorL2CLM_symmKernelOfSymmMatrix_stepProfile, sparseNetworkAggregate_def]

/-- The weighted adjacency matrix sampled from a graphon is symmetric. -/
theorem isSymm_weightedSampleMatrix (W : GraphonSpace) {N : ℕ} (x : Fin N → unitInterval) :
    (weightedSampleMatrix W x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, weightedSampleMatrix_apply]
  exact W.symm' (x j) (x i)

/-- Every entry of `weightedSampleMatrix W x` lies in `[0, 1]`. -/
theorem weightedSampleMatrix_mem_Icc (W : GraphonSpace) {N : ℕ} (x : Fin N → unitInterval)
    (i j : Fin N) :
    weightedSampleMatrix W x i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [weightedSampleMatrix_apply]
  exact ⟨W.nonneg (x i) (x j), W.le_one (x i) (x j)⟩

/-- The `{0, 1}`-valued adjacency matrix of a simple graph is symmetric. -/
theorem isSymm_simpleGraphMatrix {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (simpleGraphMatrix G).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, simpleGraphMatrix_apply]
  by_cases h : G.Adj i j
  · simp [h, G.symm.symm _ _ h]
  · have h' : ¬ G.Adj j i := fun hji ↦ h (G.symm.symm _ _ hji)
    simp [h, h']

/-- Every entry of `simpleGraphMatrix G` lies in `[0, 1]`. -/
theorem simpleGraphMatrix_mem_Icc {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) :
    simpleGraphMatrix G i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [simpleGraphMatrix_apply]
  split_ifs <;> simp

/-! ### 3. Approximate network intervention norm and approximation bounds -/

/-- Step-profile representation of `approxNetworkIntervention`. -/
theorem stepProfile_approxNetworkIntervention {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (N : ℕ) [NeZero N]
    (θBar : Lp H 2 (volume : Measure unitInterval)) (f : unitInterval → H) :
    stepProfile (approxNetworkIntervention N θBar f) =
      (if ‖stepProfile (sampledIntervention N f)‖ = 0 then (0 : ℝ)
        else ‖θBar‖ / ‖stepProfile (sampledIntervention N f)‖) •
        stepProfile (sampledIntervention N f) := by
  rw [approxNetworkIntervention_def]
  exact stepProfile_smul _ _

/-- The $L^2$-norm of the approximate network intervention never exceeds `‖θBar‖`. -/
theorem norm_stepProfile_approxNetworkIntervention_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (N : ℕ) [NeZero N]
    (θBar : Lp H 2 (volume : Measure unitInterval)) (f : unitInterval → H) :
    ‖stepProfile (approxNetworkIntervention N θBar f)‖ ≤ ‖θBar‖ := by
  rw [stepProfile_approxNetworkIntervention]
  set s := stepProfile (sampledIntervention N f)
  by_cases hs : ‖s‖ = 0
  · simp [hs, norm_nonneg]
  · simp only [hs, ↓reduceIte, norm_smul,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ hs, le_refl]

/-- Factor-of-two triangle-inequality approximation bound for the normalized discrete intervention
`approxNetworkIntervention`. -/
theorem norm_stepProfile_approxNetworkIntervention_sub_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (N : ℕ) [NeZero N]
    (θBar : Lp H 2 (volume : Measure unitInterval)) (f : unitInterval → H) :
    ‖stepProfile (approxNetworkIntervention N θBar f) - θBar‖ ≤
      2 * ‖stepProfile (sampledIntervention N f) - θBar‖ := by
  rw [stepProfile_approxNetworkIntervention]
  set s := stepProfile (sampledIntervention N f)
  by_cases hs : ‖s‖ = 0
  · have hs0 : s = 0 := norm_eq_zero.mp hs
    simp only [hs, ↓reduceIte, zero_smul, zero_sub, norm_neg]
    rw [hs0, zero_sub, norm_neg]
    linarith [norm_nonneg θBar]
  · simp only [hs, ↓reduceIte]
    set y := (‖θBar‖ / ‖s‖) • s
    have hys : ‖y - s‖ ≤ ‖s - θBar‖ := by
      have hsub : y - s = (‖θBar‖ / ‖s‖ - 1) • s := by
        rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hdiv : ‖θBar‖ / ‖s‖ - 1 = (‖θBar‖ - ‖s‖) / ‖s‖ := by
        field_simp [hs]
      rw [hdiv, abs_div, abs_of_nonneg (norm_nonneg s), div_mul_cancel₀ _ hs, abs_sub_comm]
      exact abs_norm_sub_norm_le s θBar
    have htri : ‖y - θBar‖ ≤ ‖y - s‖ + ‖s - θBar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - s) (s - θBar)
    linarith

/-! ### 4. Regularity of the linear-quadratic utility `lqUtility` -/

/-- The linear-quadratic utility `lqUtility β P` is $1$-strongly concave in the action variable. -/
theorem strongConcaveOn_lqUtility {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (β : ℝ) (P : H → H → ℝ) (z θ : H) :
    StrongConcaveOn Set.univ (1 : ℝ) (fun a ↦ lqUtility β P a z θ) := by
  rw [strongConcaveOn_iff_convex]
  have hfun : (fun a : H ↦ lqUtility β P a z θ + (1 / 2 : ℝ) * ‖a‖ ^ 2) =
      fun a ↦ ⟪θ + β • z, a⟫_ℝ + P z θ := by
    ext a
    rw [lqUtility_apply, real_inner_comm]
    ring
  rw [hfun]
  exact ((innerSL ℝ (θ + β • z)).toLinearMap.concaveOn convex_univ).add
    (concaveOn_const (P z θ) convex_univ)

/-- Gâteaux derivative of `lqUtility β P` with respect to the action variable. -/
theorem hasGateauxDerivAt_lqUtility {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (β : ℝ) (P : H → H → ℝ) (a z θ : H) :
    HasGateauxDerivAt (fun a' ↦ lqUtility β P a' z θ) (innerSL ℝ (θ + β • z - a)) a := by
  have hlin : HasFDerivAt (fun a' : H ↦ ⟪a', θ + β • z⟫_ℝ) (innerSL ℝ (θ + β • z)) a := by
    have hEq : (fun a' : H ↦ ⟪a', θ + β • z⟫_ℝ) = fun a' ↦ (innerSL ℝ (θ + β • z)) a' := by
      ext a'
      exact real_inner_comm (θ + β • z) a'
    rw [hEq]
    exact (innerSL ℝ (θ + β • z)).hasFDerivAt
  have hsq : HasFDerivAt (fun a' : H ↦ (1 / 2 : ℝ) * ‖a'‖ ^ 2) (innerSL ℝ a) a := by
    have h0 : HasFDerivAt (fun a' : H ↦ ‖a'‖ ^ 2) ((2 : ℕ) • innerSL ℝ a) a :=
      (hasStrictFDerivAt_norm_sq a).hasFDerivAt
    have h1 := h0.const_mul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ a) = innerSL ℝ a := by
      ext v
      simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      ring
    rwa [heq] at h1
  have htot : HasFDerivAt (fun a' : H ↦ lqUtility β P a' z θ)
      (innerSL ℝ (θ + β • z) - innerSL ℝ a + 0) a := by
    have hEq : (fun a' : H ↦ lqUtility β P a' z θ) =
        fun a' ↦ ⟪a', θ + β • z⟫_ℝ - (1 / 2 : ℝ) * ‖a'‖ ^ 2 + P z θ := by
      ext a'
      exact lqUtility_apply β P a' z θ
    rw [hEq]
    exact (hlin.sub hsq).add (hasFDerivAt_const (P z θ) a)
  have heq : innerSL ℝ (θ + β • z) - innerSL ℝ a + 0 = innerSL ℝ (θ + β • z - a) := by
    ext v
    simp
  rw [heq] at htot
  exact htot.hasGateauxDerivAt

/-- The linear-quadratic utility `lqUtility β P` satisfies `AssumptionU` with parameters
`α_U = 1`, `ℓ_U = |β|`, and `ℓ_θ = 1`. -/
theorem assumptionU_lqUtility {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (β : ℝ) (P : H → H → ℝ) :
    AssumptionU (lqUtility β P) 1 |β| 1 := by
  rw [assumptionU_iff]
  refine ⟨by norm_num, abs_nonneg β, by norm_num, fun a z θ ↦ θ + β • z - a, ?_, ?_, ?_, ?_, ?_⟩
  · intro z θ
    exact strongConcaveOn_lqUtility β P z θ
  · intro a z θ
    exact hasGateauxDerivAt_lqUtility β P a z θ
  · intro z θ
    exact continuous_const.sub continuous_id
  · intro a z₁ z₂ θ
    have hsub : (θ + β • z₁ - a) - (θ + β • z₂ - a) = β • (z₁ - z₂) := by
      rw [smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs]
  · intro a z θ₁ θ₂
    have hsub : (θ₁ + β • z - a) - (θ₂ + β • z - a) = θ₁ - θ₂ := by abel
    rw [hsub, one_mul]

/-! ### 5. Nontrivial progressive probability space and positive/negative carrier witnesses -/

/-- Constant discrete filtration on `Bool` for constructing a concrete progressive space. -/
def boolConstFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) where
  seq _ := ⊤
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

/-- Evaluation formula for `boolConstFiltration`. -/
@[simp]
theorem boolConstFiltration_apply (t : ℝ≥0) : boolConstFiltration t = ⊤ := by
  rfl

/-- Uniform probability measure on `Bool`, giving mass `1 / 2` to `true` and `false`. -/
def boolUniformMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

/-- Definitional formula for `boolUniformMeasure`. -/
theorem boolUniformMeasure_def :
    boolUniformMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false) := by
  rfl

/-- `boolUniformMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBoolUniformMeasure : IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  rw [boolUniformMeasure_def, smul_apply, add_apply, Measure.dirac_apply' _ .univ,
    Measure.dirac_apply' _ .univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [← two_mul, mul_one]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The progressive product measure on `ProgDomain Bool boolConstFiltration 1` has total mass
equal to `1` (in particular, strictly positive). -/
theorem progDomainMeasure_bool_univ_pos :
    0 < progDomainMeasure boolConstFiltration boolUniformMeasure 1 Set.univ := by
  have hreal : (progDomainMeasure boolConstFiltration boolUniformMeasure 1).real Set.univ = 1 := by
    have hmap : progDomainMeasure boolConstFiltration boolUniformMeasure 1 Set.univ =
        progMeasure boolConstFiltration boolUniformMeasure 1 Set.univ := by
      rw [progDomainMeasure_def]
      exact @Measure.map_apply (Set.Iic (1 : ℝ≥0) × Bool)
        (ProgDomain Bool boolConstFiltration 1)
        (progMeasurableSpace boolConstFiltration 1)
        (instMeasurableSpaceProgDomain boolConstFiltration 1)
        (progMeasure boolConstFiltration boolUniformMeasure 1)
        ProgDomain.mk (measurable_progDomain_mk boolConstFiltration 1) Set.univ
        (@MeasurableSet.univ _ (instMeasurableSpaceProgDomain boolConstFiltration 1))
    rw [Measure.real, hmap]
    let : MeasurableSpace (Set.Iic (1 : ℝ≥0) × Bool) :=
      progMeasurableSpace boolConstFiltration 1
    have : IsFiniteMeasure
        (progMeasure boolConstFiltration boolUniformMeasure 1) :=
      isFiniteMeasure_progMeasure boolConstFiltration boolUniformMeasure 1
    have hint : ∫ _p : Set.Iic (1 : ℝ≥0) × Bool, (1 : ℝ)
        ∂(progMeasure boolConstFiltration boolUniformMeasure 1) =
        ∫ _ω : Bool, (∫ _s in Set.Icc (0 : ℝ) (1 : ℝ≥0), (1 : ℝ)) ∂boolUniformMeasure :=
      integral_progMeasure_eq_iterated stronglyMeasurable_const
        (integrable_const (1 : ℝ))
    have hconst : ∫ _p : Set.Iic (1 : ℝ≥0) × Bool, (1 : ℝ)
        ∂(progMeasure boolConstFiltration boolUniformMeasure 1) =
        (progMeasure boolConstFiltration boolUniformMeasure 1).real Set.univ := by
      rw [integral_const, smul_eq_mul, mul_one]
    have hinner : (∫ _s in Set.Icc (0 : ℝ) (1 : ℝ≥0), (1 : ℝ)) = 1 := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, NNReal.coe_one,
        Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
    rw [← Measure.real, ← hconst, hint, hinner, integral_const, smul_eq_mul, mul_one,
      probReal_univ]
  by_contra h
  have h0 : progDomainMeasure boolConstFiltration boolUniformMeasure 1 Set.univ = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt h)
  rw [Measure.real, h0, ENNReal.toReal_zero] at hreal
  norm_num at hreal

/-- The concrete progressive action space `ActionSpace boolConstFiltration boolUniformMeasure 1`
is nontrivial. -/
theorem nontrivial_actionSpace_bool :
    Nontrivial (ActionSpace boolConstFiltration boolUniformMeasure 1) := by
  let μ := progDomainMeasure boolConstFiltration boolUniformMeasure 1
  refine ⟨⟨Lp.const 2 μ (0 : ℝ), Lp.const 2 μ (1 : ℝ), fun h ↦ ?_⟩⟩
  have h0 : ‖Lp.const 2 μ (0 : ℝ)‖ = 0 := by
    rw [Lp.norm_const' 2 μ (0 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
    simp
  have h1 : ‖Lp.const 2 μ (1 : ℝ)‖ ≠ 0 := by
    rw [Lp.norm_const' 2 μ (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
    have hμpos : 0 < μ.real Set.univ :=
      ENNReal.toReal_pos progDomainMeasure_bool_univ_pos.ne' (measure_ne_top μ Set.univ)
    have h1pos : 0 < ‖(1 : ℝ)‖ * (μ.real Set.univ) ^ (1 / 2 : ℝ) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hμpos _)
    exact h1pos.ne'
  exact h1 (h ▸ h0)

/-- The concrete continuum action profile space
`ActionProfileSpace boolConstFiltration boolUniformMeasure 1` is nontrivial. -/
theorem nontrivial_actionProfileSpace_bool :
    Nontrivial (ActionProfileSpace boolConstFiltration boolUniformMeasure 1) := by
  obtain ⟨u, v, huv⟩ := nontrivial_actionSpace_bool
  have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
  refine ⟨⟨Lp.const 2 (volume : Measure unitInterval) (0 : ActionSpace boolConstFiltration
      boolUniformMeasure 1),
    Lp.const 2 (volume : Measure unitInterval) (u - v), fun h ↦ ?_⟩⟩
  have h0 : ‖Lp.const 2 (volume : Measure unitInterval)
      (0 : ActionSpace boolConstFiltration boolUniformMeasure 1)‖ = 0 := by
    rw [Lp.norm_const' 2 (volume : Measure unitInterval) _ two_ne_zero ENNReal.ofNat_ne_top]
    simp
  have h1 : ‖Lp.const 2 (volume : Measure unitInterval) (u - v)‖ ≠ 0 := by
    rw [Lp.norm_const' 2 (volume : Measure unitInterval) (u - v) two_ne_zero ENNReal.ofNat_ne_top]
    have hnorm : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    simp [hnorm]
  exact h1 (h ▸ h0)

private theorem nontrivial_lp_unitInterval :
    Nontrivial (Lp ℝ 2 (volume : Measure unitInterval)) := by
  refine ⟨⟨Lp.const 2 (volume : Measure unitInterval) (0 : ℝ),
    Lp.const 2 (volume : Measure unitInterval) (1 : ℝ), fun h ↦ ?_⟩⟩
  have h0 : ‖Lp.const 2 (volume : Measure unitInterval) (0 : ℝ)‖ = 0 := by
    rw [Lp.norm_const' 2 (volume : Measure unitInterval) (0 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
    simp
  have h1 : ‖Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)‖ = 1 := by
    rw [Lp.norm_const' 2 (volume : Measure unitInterval) (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real]
  rw [h, h1] at h0
  norm_num at h0

/-- Joint positive carrier witness for `AssumptionU`, `AssumptionGraphon`, and `AssumptionAx` using
`lqUtility (1 / 2) (fun _ _ ↦ 0)` on the closed action ball of radius `2` in any real Hilbert
space. -/
theorem witness_assumptionU_graphon_ax {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    AssumptionU (lqUtility (H := H) (1 / 2) (fun _ _ ↦ 0)) 1 (1 / 2) 1 ∧
      AssumptionGraphon (fun _ : unitInterval ↦ boundedActionBall (H := H) 2)
        (lqUtility (1 / 2) (fun _ _ ↦ 0)) ∧
      AssumptionAx (fun _ : unitInterval ↦ boundedActionBall (H := H) 2) 2 := by
  refine ⟨?_, ?_, (assumptionAx_iff _ _).mpr fun _ ↦ Subset.rfl⟩
  · have h := assumptionU_lqUtility (H := H) (1 / 2) (fun _ _ ↦ 0)
    rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  · rw [assumptionGraphon_iff]
    refine ⟨fun _ ↦ ⟨nonempty_boundedActionBall (by norm_num),
      convex_boundedActionBall 2, isClosed_boundedActionBall 2⟩, 0, 0, 0, ?_⟩
    filter_upwards [Lp.coeFn_zero H 2 (volume : Measure unitInterval)] with x hx
    rw [hx, Pi.zero_apply]
    refine ⟨zero_mem_boundedActionBall (by norm_num), fun b _ ↦ ?_⟩
    simp only [lqUtility_apply, smul_zero, add_zero, inner_zero_right,
      norm_zero, zero_pow two_ne_zero, mul_zero, sub_self, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (by norm_num) (sq_nonneg ‖b‖))

/-- Positive carrier witness for `IsJointlyLipschitzUtility` on any real inner product space, using
the non-constant linear utility `(a, z, θ) ↦ ⟪a, v⟫_ℝ`. -/
theorem witness_isJointlyLipschitzUtility {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : H) :
    IsJointlyLipschitzUtility (fun (a _ _ : H) ↦ ⟪a, v⟫_ℝ) ‖v‖ := by
  rw [isJointlyLipschitzUtility_iff]
  refine ⟨norm_nonneg v, fun a₁ a₂ z₁ z₂ θ₁ θ₂ ↦ ?_⟩
  rw [← inner_sub_left]
  calc
    |⟪a₁ - a₂, v⟫_ℝ| ≤ ‖a₁ - a₂‖ * ‖v‖ := abs_real_inner_le_norm (a₁ - a₂) v
    _ = ‖v‖ * ‖a₁ - a₂‖ := mul_comm _ _
    _ = ‖v‖ * Real.sqrt (‖a₁ - a₂‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg _)]
    _ ≤ ‖v‖ * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg v)
      linarith [sq_nonneg ‖z₁ - z₂‖, sq_nonneg ‖θ₁ - θ₂‖]

/-- Positive carrier witness for `AssumptionU2` (jointly with `AssumptionU`, `AssumptionGraphon`,
and `AssumptionAx`) on any real Hilbert space with the constant-`1` graphon and quadratic utility
`U a z θ = -‖a‖ ^ 2 + (1 / 4) * ⟪a, θ⟫_ℝ - ‖θ‖ ^ 2`. -/
theorem witness_assumptionU2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    AssumptionU2 (fun (a _ θ : H) ↦ -‖a‖ ^ 2 + (1 / 4 : ℝ) * ⟪a, θ⟫_ℝ - ‖θ‖ ^ 2)
      (Graphon.const (volume : Measure unitInterval) 1) 1 2 0 (1 / 4) 3 2 (1 / 4) 0 := by
  rw [assumptionU2_iff]
  refine ⟨?_, by norm_num, ?_, by norm_num, by norm_num, by norm_num,
    ⟨fun a _ θ ↦ (1 / 4 : ℝ) • a - (2 : ℝ) • θ, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨1, fun a ha _ _ θ ↦ ?_⟩
    rw [mem_boundedActionBall_iff] at ha
    have hcs : ⟪a, θ⟫_ℝ ≤ ‖a‖ * ‖θ‖ := real_inner_le_norm a θ
    have h1 : ‖a‖ * ‖θ‖ ≤ ‖θ‖ := by nlinarith [norm_nonneg θ]
    nlinarith [sq_nonneg ‖a‖, sq_nonneg (‖θ‖ - 1 / 2)]
  · intro M' hM' a ha _ _ θ₁ hθ₁ θ₂ hθ₂
    rw [mem_boundedActionBall_iff] at ha hθ₁ hθ₂
    have hdiff : (-‖a‖ ^ 2 + (1 / 4 : ℝ) * ⟪a, θ₁⟫_ℝ - ‖θ₁‖ ^ 2) -
        (-‖a‖ ^ 2 + (1 / 4 : ℝ) * ⟪a, θ₂⟫_ℝ - ‖θ₂‖ ^ 2) =
        (1 / 4 : ℝ) * ⟪a, θ₁ - θ₂⟫_ℝ - (‖θ₁‖ - ‖θ₂‖) * (‖θ₁‖ + ‖θ₂‖) := by
      rw [inner_sub_right]
      ring
    rw [hdiff]
    have htri := abs_sub ((1 / 4 : ℝ) * ⟪a, θ₁ - θ₂⟫_ℝ) ((‖θ₁‖ - ‖θ₂‖) * (‖θ₁‖ + ‖θ₂‖))
    have hterm1 : |(1 / 4 : ℝ) * ⟪a, θ₁ - θ₂⟫_ℝ| ≤ (1 / 4 : ℝ) * ‖θ₁ - θ₂‖ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hcs := abs_real_inner_le_norm a (θ₁ - θ₂)
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    have hterm2 : |(‖θ₁‖ - ‖θ₂‖) * (‖θ₁‖ + ‖θ₂‖)| ≤ (2 * M') * ‖θ₁ - θ₂‖ := by
      rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg θ₁) (norm_nonneg θ₂))]
      have habs : |‖θ₁‖ - ‖θ₂‖| ≤ ‖θ₁ - θ₂‖ := abs_norm_sub_norm_le θ₁ θ₂
      have hsum : ‖θ₁‖ + ‖θ₂‖ ≤ 2 * M' := by linarith
      calc
        |‖θ₁‖ - ‖θ₂‖| * (‖θ₁‖ + ‖θ₂‖) ≤ ‖θ₁ - θ₂‖ * (2 * M') :=
          mul_le_mul habs hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = (2 * M') * ‖θ₁ - θ₂‖ := mul_comm _ _
    nlinarith [norm_nonneg (θ₁ - θ₂)]
  · intro a _ _ _
    rw [strongConcaveOn_iff_convex]
    have hfun : (fun θ : H ↦ -‖a‖ ^ 2 + (1 / 4 : ℝ) * ⟪a, θ⟫_ℝ - ‖θ‖ ^ 2 +
        (2 / 2 : ℝ) * ‖θ‖ ^ 2) = fun θ ↦ ⟪(1 / 4 : ℝ) • a, θ⟫_ℝ + (-‖a‖ ^ 2) := by
      ext θ
      rw [real_inner_smul_left]
      ring
    rw [hfun]
    exact ((innerSL ℝ ((1 / 4 : ℝ) • a)).toLinearMap.concaveOn convex_univ).add
      (concaveOn_const (-‖a‖ ^ 2) convex_univ)
  · intro a _ _ _ θ
    have hlin : HasFDerivAt (fun θ' : H ↦ (1 / 4 : ℝ) * ⟪a, θ'⟫_ℝ)
        (innerSL ℝ ((1 / 4 : ℝ) • a)) θ := by
      have hEq : (fun θ' : H ↦ (1 / 4 : ℝ) * ⟪a, θ'⟫_ℝ) =
          fun θ' ↦ (innerSL ℝ ((1 / 4 : ℝ) • a)) θ' := by
        ext θ'
        simp [innerSL_apply_apply]
      rw [hEq]
      exact (innerSL ℝ ((1 / 4 : ℝ) • a)).hasFDerivAt
    have hsq : HasFDerivAt (fun θ' : H ↦ ‖θ'‖ ^ 2) ((2 : ℕ) • innerSL ℝ θ) θ :=
      (hasStrictFDerivAt_norm_sq θ).hasFDerivAt
    have htot : HasFDerivAt (fun θ' : H ↦ -‖a‖ ^ 2 + (1 / 4 : ℝ) * ⟪a, θ'⟫_ℝ - ‖θ'‖ ^ 2)
        ((0 : H →L[ℝ] ℝ) + innerSL ℝ ((1 / 4 : ℝ) • a) - (2 : ℕ) • innerSL ℝ θ) θ :=
      ((hasFDerivAt_const (-‖a‖ ^ 2) θ).add hlin).sub hsq
    have heq : (0 : H →L[ℝ] ℝ) + innerSL ℝ ((1 / 4 : ℝ) • a) - (2 : ℕ) • innerSL ℝ θ =
        innerSL ℝ ((1 / 4 : ℝ) • a - (2 : ℝ) • θ) := by
      ext v
      simp [nsmul_eq_mul]
    rw [heq] at htot
    exact htot.hasGateauxDerivAt
  · intro a _ _ _
    exact continuous_const.sub (continuous_const.smul continuous_id)
  · intro a₁ _ a₂ _ _ _ θ
    have hsub : ((1 / 4 : ℝ) • a₁ - (2 : ℝ) • θ) - ((1 / 4 : ℝ) • a₂ - (2 : ℝ) • θ) =
        (1 / 4 : ℝ) • (a₁ - a₂) := by
      rw [smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  · intro a _ z₁ _ z₂ _ θ
    simp
  · norm_num

/-- Positive carrier witness for finite-network and continuum-graphon standing assumptions:
on the $2$-player symmetric adjacency matrix `G = !![0, 1; 1, 0]` and the constant-$1$ graphon
`W = Graphon.const volume 1` with `β = 1 / 2`, `P = 0`, `w_tilde = 0`, and `C_B = 1`,
`AssumptionNetwork`, `AssumptionSpectralRadiusNetwork`, `AssumptionExternalityNetwork`,
`AssumptionSpectralRadiusGraphon`, `AssumptionExternalityGraphon`, and
`AssumptionLipschitzGraphon 0 0` all hold simultaneously. -/
theorem witness_assumptionNetwork_spectral_externality {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (θN : Fin 2 → H) (θG : Lp H 2 (volume : Measure unitInterval)) :
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
    let hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    AssumptionNetwork (fun _ : Fin 2 ↦ boundedActionBall (H := H) 1) ∧
      AssumptionSpectralRadiusNetwork (1 / 2) G hG ∧
      AssumptionExternalityNetwork (1 / 2) (fun (_ _ : H) ↦ (0 : ℝ)) G θN 1 0 ∧
      AssumptionSpectralRadiusGraphon (1 / 2) W ∧
      AssumptionExternalityGraphon (1 / 2) (fun (_ _ : H) ↦ (0 : ℝ)) W θG 1 0 ∧
      AssumptionLipschitzGraphon 0 0 W := by
  intro G hG W
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [assumptionNetwork_iff]
    intro _
    exact ⟨nonempty_boundedActionBall (by norm_num),
      convex_boundedActionBall 1, isClosed_boundedActionBall 1⟩
  · rw [assumptionSpectralRadiusNetwork_iff]
    intro i
    have hH := isHermitian_of_isSymm hG
    set μ := hH.eigenvalues i
    set v := hH.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hmul : G.mulVec (⇑v) = μ • (⇑v) := hH.mulVec_eigenvectorBasis i
    have h0 : (G.mulVec (⇑v)) 0 = μ * v 0 := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hmul 0
    have h1 : (G.mulVec (⇑v)) 1 = μ * v 1 := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hmul 1
    have hg0 : (G.mulVec (⇑v)) 0 = v 1 := by
      simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hg1 : (G.mulVec (⇑v)) 1 = v 0 := by
      simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv0_eq : v 1 = μ * v 0 := hg0 ▸ h0
    have hv1_eq : v 0 = μ * v 1 := hg1 ▸ h1
    have hsq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      have hsq : ‖v‖ ^ 2 = ∑ j : Fin 2, ‖v j‖ ^ 2 := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow, Fin.sum_univ_two] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      linarith
    have hμsq : μ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) = v 0 ^ 2 + v 1 ^ 2 := by
      have hA : (μ * v 0) ^ 2 + (μ * v 1) ^ 2 = v 1 ^ 2 + v 0 ^ 2 := by
        rw [← hv0_eq, ← hv1_eq]
      linarith
    have hμsq1 : μ ^ 2 = 1 := by
      nlinarith
    have hμ_le : μ ≤ 1 := by
      nlinarith
    norm_num
    linarith
  · rw [assumptionExternalityNetwork_iff]
    refine ⟨fun _ _ _ ↦ by simp, Or.inr (by norm_num)⟩
  · rw [assumptionSpectralRadiusGraphon_iff]
    intro μ hμ
    have : Nontrivial (Lp ℝ 2 (volume : Measure unitInterval)) := nontrivial_lp_unitInterval
    have : NormOneClass (Lp ℝ 2 (volume : Measure unitInterval) →L[ℝ]
        Lp ℝ 2 (volume : Measure unitInterval)) :=
      ⟨ContinuousLinearMap.norm_id⟩
    have hle : ‖μ‖ ≤ ‖graphonOp W.toSymmKernel‖ := spectrum.norm_le_norm_of_mem hμ
    have hop : ‖graphonOp W.toSymmKernel‖ ≤ 1 := norm_kernelIntegralCLM_graphon_le_one W
    have hμle : μ ≤ 1 := by
      have h1 : |μ| ≤ 1 := by simpa [Real.norm_eq_abs] using hle.trans hop
      exact (abs_le.mp h1).2
    linarith
  · rw [assumptionExternalityGraphon_iff]
    refine ⟨fun _ _ _ ↦ ⟨integrable_zero _ _ _, by simp⟩, Or.inr (by norm_num)⟩
  · refine IsBlockwiseLipschitzKernel.of_lipschitz fun x x' y y' ↦ ?_
    simp [W]

/-- Negative witness: the strictly convex quadratic `a ↦ ‖a‖ ^ 2` violates `AssumptionU` in every
nontrivial real inner product space. -/
theorem not_assumptionU_convex_quad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] (α_U ℓ_U ℓ_θ : ℝ) :
    ¬ AssumptionU (fun (a _ _ : H) ↦ ‖a‖ ^ 2) α_U ℓ_U ℓ_θ := by
  intro hU
  rw [assumptionU_iff] at hU
  rcases hU with ⟨hα, _, _, _, hsc, _⟩
  have hconc := (strongConcaveOn_iff_convex).mp (hsc 0 0)
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hmem1 : v ∈ (Set.univ : Set H) := Set.mem_univ v
  have hmem2 : (-v) ∈ (Set.univ : Set H) := Set.mem_univ (-v)
  have hineq := hconc.2 hmem1 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by
    rw [smul_neg, add_neg_cancel]
  dsimp only at hineq
  rw [hmid, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, norm_neg] at hineq
  simp only [smul_eq_mul] at hineq
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith

/-- Negative witness: the unbounded family `x ↦ Set.univ` violates `AssumptionAx` for every radius
`M` in every nontrivial real normed space. -/
theorem not_assumptionAx_univ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Nontrivial H] (M : ℝ) :
    ¬ AssumptionAx (fun _ : unitInterval ↦ (Set.univ : Set H)) M := by
  intro hAx
  rw [assumptionAx_iff] at hAx
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℝ := (max M 0 + 1) / ‖v‖
  have hc_nonneg : 0 ≤ c := div_nonneg (by linarith [le_max_right M 0]) hvpos.le
  have hmem : c • v ∈ boundedActionBall M := hAx 0 (Set.mem_univ (c • v))
  rw [mem_boundedActionBall_iff, norm_smul, Real.norm_of_nonneg hc_nonneg,
    div_mul_cancel₀ _ hvpos.ne'] at hmem
  linarith [le_max_left M 0]

/-- Negative witness: with `β = 1` and the constant-$1$ graphon `W = Graphon.const volume 1`,
`1` belongs to `spectrum ℝ (graphonOp W.toSymmKernel)`, so `AssumptionSpectralRadiusGraphon 1 W`
fails. -/
theorem not_assumptionSpectralRadiusGraphon_const_one :
    ¬ AssumptionSpectralRadiusGraphon 1 (Graphon.const (volume : Measure unitInterval) 1) := by
  intro hspec
  rw [assumptionSpectralRadiusGraphon_iff] at hspec
  set W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
  set T : Lp ℝ 2 (volume : Measure unitInterval) →L[ℝ] Lp ℝ 2 (volume : Measure unitInterval) :=
    graphonOp W.toSymmKernel
  have hmem : (1 : ℝ) ∈ spectrum ℝ T := by
    rw [spectrum.mem_iff]
    intro hunit
    set u : Lp ℝ 2 (volume : Measure unitInterval) :=
      Lp.const 2 (volume : Measure unitInterval) (1 : ℝ)
    have hu_norm : ‖u‖ = 1 := by
      rw [Lp.norm_const' 2 (volume : Measure unitInterval) (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
      simp [Measure.real]
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, norm_zero] at hu_norm
      norm_num at hu_norm
    have hTu : T u = u := by
      refine Lp.ext ?_
      filter_upwards [coeFn_kernelIntegralCLM W.toSymmKernel u,
        Lp.coeFn_const 2 (volume : Measure unitInterval) (1 : ℝ)] with x hTx hux
      rw [hTx, hux, Function.const_apply]
      have hint : ∫ y : unitInterval, W.toSymmKernel x y * u y ∂volume =
          ∫ _ : unitInterval, (1 : ℝ) ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval) (1 : ℝ)] with y hy
        rw [hy, Function.const_apply, Graphon.coe_toSymmKernel, Graphon.const_apply]
        simp
      rw [hint, integral_const, probReal_univ, one_smul]
    rcases hunit with ⟨U, hU⟩
    let L := Lp ℝ 2 (volume : Measure unitInterval) →L[ℝ] Lp ℝ 2 (volume : Measure unitInterval)
    have hzero : ((algebraMap ℝ L (1 : ℝ) - T) u) = 0 := by
      simp [hTu]
    have hinv : ((U⁻¹ : Lˣ) : L) ((U : L) u) = u := by
      exact congrArg (fun A : L ↦ A u) (Units.inv_mul U)
    rw [hU, hzero, map_zero] at hinv
    exact hu_ne hinv.symm
  have hlt := hspec 1 hmem
  norm_num at hlt

end Papers.arxiv_2507_00561

end
