module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2507_01044.Equicontinuity
public import Papers.arxiv_2507_01044.ExponentialKernel
public import Papers.arxiv_2507_01044.Notation

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Least Mean Square Error Decomposition and Kernel Square-Sum Decay

This module formalizes the noisy-target Least Mean Square (LMS) mean-square error decomposition and
the infinite-kernel square-sum decay from Section V ("The Least Mean Square criterion", lines
273–284) of Vivek S. Borkar and Parthe Pandit, *"Asymptotic convexity of wide and shallow neural
networks"* (`arXiv:2507.01044v1`), under standard Lean axioms:

1. **Noisy target model & independence-driven MSE decomposition**:
   `errorVec_ioMap_true_param`, `sum_kernelFinite_errorVec_ioMap`,
   `norm_sq_sum_kernelFinite_errorVec_ioMap`, `integral_inner_eq_zero_of_indepFun`,
   `integral_norm_sq_sum_kernelFinite_noise_of_indep`,
   `integral_norm_sq_sum_kernelFinite_errorVec_ioMap`,
   `integral_norm_sq_sum_kernelFinite_errorVec_ioMap_of_indep`, and
   `integral_norm_sq_sum_kernelFinite_errorVec_ioMap_of_indep_X` (deriving noise-signal
   independence and signal integrability directly from independence between `ξ_i` and `X`
   together with continuity and boundedness of `x ↦ f β x`).
2. **Kernel square-sum evaluation & vanishing limit as `α ↑ 1⁻`**:
   `hasSum_sq_kernelInfinite`, `summable_sq_kernelInfinite`, `tsum_sq_kernelInfinite`, and
   `tendsto_tsum_sq_kernelInfinite_nhdsWithin_one`.

## Source correspondence

* Section V, lines 275–284: `errorVec_ioMap_true_param`, `sum_kernelFinite_errorVec_ioMap`,
  `norm_sq_sum_kernelFinite_errorVec_ioMap`, `integral_inner_eq_zero_of_indepFun`,
  `integral_norm_sq_sum_kernelFinite_noise_of_indep`,
  `integral_norm_sq_sum_kernelFinite_errorVec_ioMap`,
  `integral_norm_sq_sum_kernelFinite_errorVec_ioMap_of_indep`,
  `integral_norm_sq_sum_kernelFinite_errorVec_ioMap_of_indep_X`,
  `hasSum_sq_kernelInfinite`, `summable_sq_kernelInfinite`, `tsum_sq_kernelInfinite`,
  `tendsto_tsum_sq_kernelInfinite_nhdsWithin_one`.
-/

public section

namespace Papers.arxiv_2507_01044

open Filter Topology Set Finset MeasureTheory ProbabilityTheory Function
open scoped RealInnerProductSpace

variable {p d s : ℕ}

/-! ### 1. Noisy Target Model and Independence-Driven Mean-Square Error Decomposition -/

theorem errorVec_ioMap_true_param
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (X : EuclideanSpace ℝ (Fin d)) (βStar : EuclideanSpace ℝ (Fin p))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) (ξ : ℤ → EuclideanSpace ℝ (Fin s)) (i : ℤ) :
    errorVec f X (ioMap f βStar X (ξ i)) (B i) = ξ i + (f βStar X - f (B i) X) :=
  errorVec_ioMap f X βStar (B i) (ξ i)

theorem sum_kernelFinite_errorVec_ioMap (α : ℝ) (N : ℕ)
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (X : EuclideanSpace ℝ (Fin d)) (βStar : EuclideanSpace ℝ (Fin p))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) (ξ : ℤ → EuclideanSpace ℝ (Fin s)) :
    (∑ i ∈ symmIcc N, kernelFinite α N i • errorVec f X (ioMap f βStar X (ξ i)) (B i)) =
      (∑ i ∈ symmIcc N, kernelFinite α N i • ξ i) +
        (∑ i ∈ symmIcc N, kernelFinite α N i • (f βStar X - f (B i) X)) := by
  simp only [errorVec_ioMap_true_param, smul_add, Finset.sum_add_distrib]

theorem norm_sq_sum_kernelFinite_errorVec_ioMap (α : ℝ) (N : ℕ)
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (X : EuclideanSpace ℝ (Fin d)) (βStar : EuclideanSpace ℝ (Fin p))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) (ξ : ℤ → EuclideanSpace ℝ (Fin s)) :
    ‖∑ i ∈ symmIcc N, kernelFinite α N i • errorVec f X (ioMap f βStar X (ξ i)) (B i)‖ ^ 2 =
      ‖∑ i ∈ symmIcc N, kernelFinite α N i • ξ i‖ ^ 2 +
        2 * ⟪∑ i ∈ symmIcc N, kernelFinite α N i • ξ i,
          ∑ i ∈ symmIcc N, kernelFinite α N i • (f βStar X - f (B i) X)⟫ +
        ‖∑ i ∈ symmIcc N, kernelFinite α N i • (f βStar X - f (B i) X)‖ ^ 2 := by
  rw [sum_kernelFinite_errorVec_ioMap, norm_add_sq_real]

/-- Two independent integrable random vectors in `ℝ^s`, one of which has zero mean, are orthogonal
in `L²`: `∫ ω, ⟪U ω, V ω⟫ ∂μ = 0`. -/
theorem integral_inner_eq_zero_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → EuclideanSpace ℝ (Fin s)}
    (hind : IndepFun U V μ) (hU : Integrable U μ) (hV : Integrable V μ)
    (hmean : (∫ ω, U ω ∂μ) = 0) :
    (∫ ω, ⟪U ω, V ω⟫ ∂μ) = 0 := by
  have hcoord : ∀ ω, ⟪U ω, V ω⟫ = ∑ j : Fin s, U ω j * V ω j := fun ω ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  simp_rw [hcoord]
  let proj : Fin s → (EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ) := fun j ↦ EuclideanSpace.proj j
  have hproj : ∀ j : Fin s,
      Integrable (fun ω ↦ U ω j) μ ∧ Integrable (fun ω ↦ V ω j) μ := fun j ↦
    ⟨(proj j).integrable_comp hU, (proj j).integrable_comp hV⟩
  have hprod_int : ∀ j : Fin s, Integrable (fun ω ↦ U ω j * V ω j) μ := fun j ↦ by
    have hindj : IndepFun (fun ω ↦ U ω j) (fun ω ↦ V ω j) μ :=
      hind.comp (proj j).continuous.measurable (proj j).continuous.measurable
    exact hindj.integrable_mul (hproj j).1 (hproj j).2
  rw [integral_finsetSum _ fun j _ ↦ hprod_int j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hindj : IndepFun (fun ω ↦ U ω j) (fun ω ↦ V ω j) μ :=
    hind.comp (proj j).continuous.measurable (proj j).continuous.measurable
  rw [hindj.integral_fun_mul_eq_mul_integral (hproj j).1.aestronglyMeasurable
    (hproj j).2.aestronglyMeasurable]
  have hmeanj : (∫ ω, U ω j ∂μ) = 0 := by
    have hcomm := (proj j).integral_comp_comm hU
    change (∫ ω, U ω j ∂μ) = (∫ ω, U ω ∂μ) j at hcomm
    rw [hcomm, hmean]; rfl
  rw [hmeanj, zero_mul]

/-- Exact variance expansion for a finite weighted sum of pairwise independent zero-mean `L²` noise
vectors: `E[‖∑_{i=-N}^N K_N^α(i) ξ_i‖²] = ∑_{i=-N}^N K_N^α(i)² E[‖ξ_i‖²]`. -/
theorem integral_norm_sq_sum_kernelFinite_noise_of_indep
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (α : ℝ) (N : ℕ)
    (ξ : ℤ → Ω → EuclideanSpace ℝ (Fin s))
    (hind : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ)
    (hInt : ∀ i ∈ symmIcc N, Integrable (ξ i) μ)
    (hIntSq : ∀ i ∈ symmIcc N, Integrable (fun ω ↦ ‖ξ i ω‖ ^ 2) μ)
    (hmean : ∀ i ∈ symmIcc N, (∫ ω, ξ i ω ∂μ) = 0) :
    (∫ ω, ‖∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω‖ ^ 2 ∂μ) =
      ∑ i ∈ symmIcc N, (kernelFinite α N i) ^ 2 * ∫ ω, ‖ξ i ω‖ ^ 2 ∂μ := by
  let proj : Fin s → (EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ) := fun k ↦ EuclideanSpace.proj k
  have hexp (ω : Ω) :
      ‖∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω‖ ^ 2 =
        ∑ i ∈ symmIcc N, ∑ j ∈ symmIcc N,
          (kernelFinite α N i * kernelFinite α N j) * ⟪ξ i ω, ξ j ω⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hexp]
  have hpair_int : ∀ i ∈ symmIcc N, ∀ j ∈ symmIcc N,
      Integrable (fun ω ↦ (kernelFinite α N i * kernelFinite α N j) * ⟪ξ i ω, ξ j ω⟫) μ := by
    intro i hi j hj
    refine Integrable.const_mul ?_ _
    by_cases hij : i = j
    · subst hij
      simpa only [real_inner_self_eq_norm_sq] using hIntSq i hi
    · have hcoord : ∀ ω, ⟪ξ i ω, ξ j ω⟫ = ∑ k : Fin s, ξ i ω k * ξ j ω k := fun ω ↦ by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
      simp_rw [hcoord]
      refine integrable_finsetSum _ fun k _ ↦ ?_
      have hindk : IndepFun (fun ω ↦ ξ i ω k) (fun ω ↦ ξ j ω k) μ :=
        (hind hij).comp (proj k).continuous.measurable (proj k).continuous.measurable
      exact hindk.integrable_mul
        ((proj k).integrable_comp (hInt i hi))
        ((proj k).integrable_comp (hInt j hj))
  rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hpair_int i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j hj ↦ hpair_int i hi j hj]
  rw [Finset.sum_eq_single i]
  · simp_rw [real_inner_self_eq_norm_sq, ← sq]
    rw [integral_const_mul]
  · intro j hj hji
    rw [integral_const_mul,
      integral_inner_eq_zero_of_indepFun (hind hji.symm) (hInt i hi) (hInt j hj) (hmean i hi),
      mul_zero]
  · intro hi'; exact absurd hi hi'

/-- Expected mean-square error decomposition when the kernel-weighted noise average is orthogonal in
expectation to the kernel-weighted signal approximation residual. -/
theorem integral_norm_sq_sum_kernelFinite_errorVec_ioMap
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (α : ℝ) (N : ℕ)
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (X : Ω → EuclideanSpace ℝ (Fin d)) (βStar : EuclideanSpace ℝ (Fin p))
    (B : ℤ → Ω → EuclideanSpace ℝ (Fin p)) (ξ : ℤ → Ω → EuclideanSpace ℝ (Fin s))
    (hNoise : Integrable (fun ω ↦ ‖∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω‖ ^ 2) μ)
    (hSignal : Integrable
      (fun ω ↦ ‖∑ i ∈ symmIcc N, kernelFinite α N i • (f βStar (X ω) - f (B i ω) (X ω))‖ ^ 2) μ)
    (hCross : Integrable
      (fun ω ↦ ⟪∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω,
        ∑ i ∈ symmIcc N, kernelFinite α N i • (f βStar (X ω) - f (B i ω) (X ω))⟫) μ)
    (hOrth : (∫ ω, ⟪∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω,
        ∑ i ∈ symmIcc N, kernelFinite α N i • (f βStar (X ω) - f (B i ω) (X ω))⟫ ∂μ) = 0) :
    (∫ ω, ‖∑ i ∈ symmIcc N,
        kernelFinite α N i • errorVec f (X ω) (ioMap f βStar (X ω) (ξ i ω)) (B i ω)‖ ^ 2 ∂μ) =
      (∫ ω, ‖∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω‖ ^ 2 ∂μ) +
        (∫ ω, ‖∑ i ∈ symmIcc N,
          kernelFinite α N i • (f βStar (X ω) - f (B i ω) (X ω))‖ ^ 2 ∂μ) := by
  have hcongr :
      (fun ω ↦ ‖∑ i ∈ symmIcc N,
          kernelFinite α N i • errorVec f (X ω) (ioMap f βStar (X ω) (ξ i ω)) (B i ω)‖ ^ 2) =
        fun ω ↦
          (‖∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω‖ ^ 2 +
            2 * ⟪∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω,
              ∑ i ∈ symmIcc N, kernelFinite α N i • (f βStar (X ω) - f (B i ω) (X ω))⟫) +
          ‖∑ i ∈ symmIcc N, kernelFinite α N i • (f βStar (X ω) - f (B i ω) (X ω))‖ ^ 2 := by
    ext ω
    exact norm_sq_sum_kernelFinite_errorVec_ioMap α N f (X ω) βStar (fun i ↦ B i ω) (fun i ↦ ξ i ω)
  have h12 : Integrable (fun ω ↦
      ‖∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω‖ ^ 2 +
        2 * ⟪∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω,
          ∑ i ∈ symmIcc N, kernelFinite α N i • (f βStar (X ω) - f (B i ω) (X ω))⟫) μ :=
    hNoise.add (hCross.const_mul 2)
  rw [hcongr, integral_add h12 hSignal, integral_add hNoise (hCross.const_mul 2),
    integral_const_mul, hOrth, mul_zero, add_zero]

/-- **Independence-Driven LMS Mean-Square Error Decomposition**:
when the noise variables `ξ_i` are pairwise independent, zero-mean, and each independent of the
signal residual `S(ω) = ∑_{i=-N}^N K_N^α(i) (f_{β^*}(X(ω)) - f_{β_i}(X(ω)))`, the cross term
vanishes automatically and the MSE splits into the exact noise variance plus the signal MSE. -/
theorem integral_norm_sq_sum_kernelFinite_errorVec_ioMap_of_indep
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (α : ℝ) (N : ℕ)
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (X : Ω → EuclideanSpace ℝ (Fin d)) (βStar : EuclideanSpace ℝ (Fin p))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) (ξ : ℤ → Ω → EuclideanSpace ℝ (Fin s))
    (hind_ξ : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ)
    (hind_sig : ∀ i ∈ symmIcc N,
      IndepFun (ξ i)
        (fun ω ↦ ∑ j ∈ symmIcc N, kernelFinite α N j • (f βStar (X ω) - f (B j) (X ω))) μ)
    (hInt_ξ : ∀ i ∈ symmIcc N, Integrable (ξ i) μ)
    (hIntSq_ξ : ∀ i ∈ symmIcc N, Integrable (fun ω ↦ ‖ξ i ω‖ ^ 2) μ)
    (hmean_ξ : ∀ i ∈ symmIcc N, (∫ ω, ξ i ω ∂μ) = 0)
    (hInt_sig : Integrable
      (fun ω ↦ ∑ j ∈ symmIcc N, kernelFinite α N j • (f βStar (X ω) - f (B j) (X ω))) μ)
    (hIntSq_sig : Integrable
      (fun ω ↦ ‖∑ j ∈ symmIcc N, kernelFinite α N j • (f βStar (X ω) - f (B j) (X ω))‖ ^ 2) μ) :
    (∫ ω, ‖∑ i ∈ symmIcc N,
        kernelFinite α N i • errorVec f (X ω) (ioMap f βStar (X ω) (ξ i ω)) (B i)‖ ^ 2 ∂μ) =
      (∑ i ∈ symmIcc N, (kernelFinite α N i) ^ 2 * ∫ ω, ‖ξ i ω‖ ^ 2 ∂μ) +
        (∫ ω, ‖∑ i ∈ symmIcc N,
          kernelFinite α N i • (f βStar (X ω) - f (B i) (X ω))‖ ^ 2 ∂μ) := by
  let proj : Fin s → (EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ) := fun k ↦ EuclideanSpace.proj k
  let S : Ω → EuclideanSpace ℝ (Fin s) :=
    fun ω ↦ ∑ j ∈ symmIcc N, kernelFinite α N j • (f βStar (X ω) - f (B j) (X ω))
  have hNoise_int : Integrable (fun ω ↦ ‖∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω‖ ^ 2) μ := by
    have hexp (ω : Ω) :
        ‖∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω‖ ^ 2 =
          ∑ i ∈ symmIcc N, ∑ j ∈ symmIcc N,
            (kernelFinite α N i * kernelFinite α N j) * ⟪ξ i ω, ξ j ω⟫ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [hexp]
    refine integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ ?_
    refine Integrable.const_mul ?_ _
    by_cases hij : i = j
    · subst hij; simpa only [real_inner_self_eq_norm_sq] using hIntSq_ξ i hi
    · have hcoord : ∀ ω, ⟪ξ i ω, ξ j ω⟫ = ∑ k : Fin s, ξ i ω k * ξ j ω k := fun ω ↦ by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
      simp_rw [hcoord]
      refine integrable_finsetSum _ fun k _ ↦ ?_
      exact ((hind_ξ hij).comp (proj k).continuous.measurable
        (proj k).continuous.measurable).integrable_mul
        ((proj k).integrable_comp (hInt_ξ i hi))
        ((proj k).integrable_comp (hInt_ξ j hj))
  have hterm_int : ∀ i ∈ symmIcc N,
      Integrable (fun ω ↦ kernelFinite α N i * ⟪ξ i ω, S ω⟫) μ := fun i hi ↦ by
    refine Integrable.const_mul ?_ _
    have hcoord : ∀ ω, ⟪ξ i ω, S ω⟫ = ∑ k : Fin s, ξ i ω k * S ω k := fun ω ↦ by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    simp_rw [hcoord]
    refine integrable_finsetSum _ fun k _ ↦ ?_
    exact ((hind_sig i hi).comp (proj k).continuous.measurable
      (proj k).continuous.measurable).integrable_mul
      ((proj k).integrable_comp (hInt_ξ i hi))
      ((proj k).integrable_comp hInt_sig)
  have hCross_eq : ∀ ω,
      ⟪∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω, S ω⟫ =
        ∑ i ∈ symmIcc N, kernelFinite α N i * ⟪ξ i ω, S ω⟫ := fun ω ↦ by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
  have hCross_int :
      Integrable (fun ω ↦ ⟪∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω, S ω⟫) μ := by
    simp_rw [hCross_eq]
    exact integrable_finsetSum _ hterm_int
  have hOrth : (∫ ω, ⟪∑ i ∈ symmIcc N, kernelFinite α N i • ξ i ω, S ω⟫ ∂μ) = 0 := by
    simp_rw [hCross_eq]
    rw [integral_finsetSum _ hterm_int]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [integral_const_mul,
      integral_inner_eq_zero_of_indepFun (hind_sig i hi) (hInt_ξ i hi) hInt_sig (hmean_ξ i hi),
      mul_zero]
  rw [integral_norm_sq_sum_kernelFinite_errorVec_ioMap μ α N f X βStar (fun i _ ↦ B i) ξ
    hNoise_int hIntSq_sig hCross_int hOrth,
    integral_norm_sq_sum_kernelFinite_noise_of_indep μ α N ξ hind_ξ hInt_ξ hIntSq_ξ hmean_ξ]

/-- **Input-Noise Independence LMS Mean-Square Error Decomposition**:
when `μ` is a finite measure, the noise variables `ξ_i` are pairwise independent, zero-mean, and
each independent of the measurable input `X`, and each map `x ↦ f β x` is continuous and bounded,
the signal residual independence and integrability hypotheses hold automatically and the MSE splits
into the exact noise variance plus the signal MSE. -/
theorem integral_norm_sq_sum_kernelFinite_errorVec_ioMap_of_indep_X
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (α : ℝ) (N : ℕ)
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (X : Ω → EuclideanSpace ℝ (Fin d)) (βStar : EuclideanSpace ℝ (Fin p))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) (ξ : ℤ → Ω → EuclideanSpace ℝ (Fin s))
    (hind_ξ : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ)
    (hind_X : ∀ i ∈ symmIcc N, IndepFun (ξ i) X μ)
    (hX_meas : Measurable X)
    (hf_cont : ∀ β, Continuous (fun x ↦ f β x))
    (hf_bdd : ∀ β, ∃ M : ℝ, ∀ x, ‖f β x‖ ≤ M)
    (hInt_ξ : ∀ i ∈ symmIcc N, Integrable (ξ i) μ)
    (hIntSq_ξ : ∀ i ∈ symmIcc N, Integrable (fun ω ↦ ‖ξ i ω‖ ^ 2) μ)
    (hmean_ξ : ∀ i ∈ symmIcc N, (∫ ω, ξ i ω ∂μ) = 0) :
    (∫ ω, ‖∑ i ∈ symmIcc N,
        kernelFinite α N i • errorVec f (X ω) (ioMap f βStar (X ω) (ξ i ω)) (B i)‖ ^ 2 ∂μ) =
      (∑ i ∈ symmIcc N, (kernelFinite α N i) ^ 2 * ∫ ω, ‖ξ i ω‖ ^ 2 ∂μ) +
        (∫ ω, ‖∑ i ∈ symmIcc N,
          kernelFinite α N i • (f βStar (X ω) - f (B i) (X ω))‖ ^ 2 ∂μ) := by
  let S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s) :=
    fun x ↦ ∑ j ∈ symmIcc N, kernelFinite α N j • (f βStar x - f (B j) x)
  have hS_cont : Continuous S := by fun_prop
  have hS_meas : Measurable S := hS_cont.measurable
  have hind_sig : ∀ i ∈ symmIcc N,
      IndepFun (ξ i)
        (fun ω ↦ ∑ j ∈ symmIcc N, kernelFinite α N j • (f βStar (X ω) - f (B j) (X ω))) μ :=
    fun i hi ↦ (hind_X i hi).comp measurable_id hS_meas
  let M : EuclideanSpace ℝ (Fin p) → ℝ := fun β ↦ Classical.choose (hf_bdd β)
  have hM : ∀ β x, ‖f β x‖ ≤ M β := fun β ↦ Classical.choose_spec (hf_bdd β)
  let C : ℝ := ∑ j ∈ symmIcc N, |kernelFinite α N j| * (M βStar + M (B j))
  have hS_bdd : ∀ x, ‖S x‖ ≤ C := fun x ↦ by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hM βStar x) (hM (B j) x))) (abs_nonneg _)
  have hSX_meas : Measurable (fun ω ↦ S (X ω)) := hS_meas.comp hX_meas
  have hInt_sig : Integrable
      (fun ω ↦ ∑ j ∈ symmIcc N, kernelFinite α N j • (f βStar (X ω) - f (B j) (X ω))) μ :=
    Integrable.of_bound hSX_meas.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ hS_bdd (X ω))
  have hIntSq_sig : Integrable
      (fun ω ↦ ‖∑ j ∈ symmIcc N, kernelFinite α N j • (f βStar (X ω) - f (B j) (X ω))‖ ^ 2) μ :=
    Integrable.of_bound (hSX_meas.norm.pow_const 2).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hS_bdd (X ω)) 2)
  exact integral_norm_sq_sum_kernelFinite_errorVec_ioMap_of_indep μ α N f X βStar B ξ
    hind_ξ hind_sig hInt_ξ hIntSq_ξ hmean_ξ hInt_sig hIntSq_sig

/-! ### 2. Kernel Square-Sum Decay -/

theorem hasSum_sq_kernelInfinite {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    HasSum (fun i : ℤ ↦ (kernelInfinite α i) ^ 2)
      ((1 - α) * (1 + α ^ 2) / (1 + α) ^ 3) := by
  have hα2_nonneg : 0 ≤ α ^ 2 := sq_nonneg α
  have hα2_lt_one : α ^ 2 < 1 := by nlinarith
  have hrew :
      (fun i : ℤ ↦ (kernelInfinite α i) ^ 2) =
        fun i : ℤ ↦ (kernelInfNormConst α) ^ 2 * (α ^ 2) ^ i.natAbs := by
    ext i
    rw [kernelInfinite_def, mul_pow, ← pow_mul, mul_comm i.natAbs 2, pow_mul]
  rw [hrew]
  have hsum := (hasSum_pow_natAbs_int hα2_nonneg hα2_lt_one).mul_left ((kernelInfNormConst α) ^ 2)
  have hval :
      (kernelInfNormConst α) ^ 2 * ((1 + α ^ 2) / (1 - α ^ 2)) =
        (1 - α) * (1 + α ^ 2) / (1 + α) ^ 3 := by
    rw [kernelInfNormConst_def]
    have h1 : 1 - α ≠ 0 := by linarith
    have h2 : 1 + α ≠ 0 := by linarith
    have h3 : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
    rw [h3]
    field_simp [h1, h2]
  rwa [hval] at hsum

theorem summable_sq_kernelInfinite {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable (fun i : ℤ ↦ (kernelInfinite α i) ^ 2) :=
  (hasSum_sq_kernelInfinite hα0 hα1).summable

theorem tsum_sq_kernelInfinite {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (∑' i : ℤ, (kernelInfinite α i) ^ 2) = (1 - α) * (1 + α ^ 2) / (1 + α) ^ 3 :=
  (hasSum_sq_kernelInfinite hα0 hα1).tsum_eq

private lemma eventually_nonneg_and_lt_one_nhdsWithin :
    ∀ᶠ α : ℝ in 𝓝[<] 1, 0 ≤ α ∧ α < 1 := by
  have hpos : ∀ᶠ α : ℝ in 𝓝[<] 1, 0 ≤ α :=
    eventually_nhdsWithin_of_eventually_nhds
      ((eventually_gt_nhds zero_lt_one).mono fun _ h ↦ h.le)
  exact hpos.and self_mem_nhdsWithin

theorem tendsto_tsum_sq_kernelInfinite_nhdsWithin_one :
    Tendsto (fun α : ℝ ↦ ∑' i : ℤ, (kernelInfinite α i) ^ 2) (𝓝[<] 1) (𝓝 0) := by
  have hrat :
      Tendsto (fun α : ℝ ↦ (1 - α) * (1 + α ^ 2) / (1 + α) ^ 3) (𝓝 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ (1 - α) * (1 + α ^ 2) / (1 + α) ^ 3) 1 := by
      refine ContinuousAt.div ?_ ?_ (by norm_num) <;> fun_prop
    simpa using hcont.tendsto
  refine (hrat.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_nonneg_and_lt_one_nhdsWithin] with α ⟨hα0, hα1⟩
  exact (tsum_sq_kernelInfinite hα0 hα1).symm

end Papers.arxiv_2507_01044
