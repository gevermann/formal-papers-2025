module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.ExponentialFamily.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Calculus of Natural Exponential Families

Analytical and information-geometric calculus of natural exponential families on
`EuclideanSpace ℝ ι` (`[Fintype ι]`), bridging to the canonical multivariate exponential-family
carrier in `PaperLib.Statistics.ExponentialFamily.Basic` and supporting Appendix A.3.2
(`\label{sec:expfam}`, L2008–2043) of Janis Keck, *Frequentist Asymptotics of Variational Laplace*
(`arXiv:2507.17697`).

## Main declarations

* `Papers.arxiv_2507_17697.expFamCoordEquiv`, `Papers.arxiv_2507_17697.expFamFinStat`:
  coordinate bridge between `EuclideanSpace ℝ ι` and `Fin (Fintype.card ι) → ℝ`.
* `Papers.arxiv_2507_17697.expFamNatDomain`, `expFamNorm`, `expFamCumulant`, `expFamDensity`,
  `expFamMeasure`, `expFamLogLik`, `expFamMean`, `expFamCovMatrix`: natural exponential family
  definitions via `ProbabilityTheory.naturalParamDomain`, `partitionFn`, `logPartition`,
  `expFamilyPDFReal`, `expFamilyMeasure`, `expFamilyLogLik`, `expFamilyMeanParam`, and
  `expFamilyCovMatrix` with carrier `a = fun _ ↦ 1`.
* `Papers.arxiv_2507_17697.convex_expFamNatDomain`,
  `Papers.arxiv_2507_17697.integrable_stat_expFamMeasure`,
  `Papers.arxiv_2507_17697.memLp_two_stat_expFamMeasure`: domain convexity and moment
  integrability derived from `PaperLib.Statistics.ExponentialFamily.Basic`.
* `Papers.arxiv_2507_17697.hasGradientAt_expFamCumulant`,
  `Papers.arxiv_2507_17697.hasFDerivAt_expFamMean`,
  `Papers.arxiv_2507_17697.contDiffOn_expFamCovMatrix_apply`: first- and second-order calculus
  of the cumulant, mean map, and `C¹` covariance matrix (Eqs. L2023, L2027).
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2507_17697

/-! ### 0. Coordinate Bridge to `Fin (Fintype.card ι) → ℝ` -/

section CoordBridge

variable (ι : Type*) [Fintype ι]

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ ι` with
`Fin (Fintype.card ι) → ℝ` via `Fintype.equivFin ι`. -/
noncomputable def expFamCoordEquiv :
    EuclideanSpace ℝ ι ≃L[ℝ] (Fin (Fintype.card ι) → ℝ) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Fintype.equivFin ι)).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (Fintype.card ι)) ℝ)

/-- Unfolding lemma for `expFamCoordEquiv`. -/
theorem expFamCoordEquiv_def :
    expFamCoordEquiv ι =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Fintype.equivFin ι)).toContinuousLinearEquiv.trans
        (EuclideanSpace.equiv (Fin (Fintype.card ι)) ℝ) := by rfl

variable {ι}

/-- Coordinate evaluation of `expFamCoordEquiv`. -/
@[simp]
theorem expFamCoordEquiv_apply (v : EuclideanSpace ℝ ι) (j : Fin (Fintype.card ι)) :
    expFamCoordEquiv ι v j = v ((Fintype.equivFin ι).symm j) := by
  rw [expFamCoordEquiv_def]
  rfl

/-- Coordinate evaluation of `(expFamCoordEquiv ι).symm`. -/
@[simp]
theorem expFamCoordEquiv_symm_apply (η : Fin (Fintype.card ι) → ℝ) (i : ι) :
    (expFamCoordEquiv ι).symm η i = η (Fintype.equivFin ι i) := by
  rw [expFamCoordEquiv_def]
  simp [Equiv.piCongrLeft']

/-- Sufficient statistic transported to `Fin (Fintype.card ι) → ℝ`. -/
noncomputable def expFamFinStat {𝓨 : Type*} (T : 𝓨 → EuclideanSpace ℝ ι) (y : 𝓨) :
    Fin (Fintype.card ι) → ℝ :=
  expFamCoordEquiv ι (T y)

/-- Unfolding lemma for `expFamFinStat`. -/
theorem expFamFinStat_def {𝓨 : Type*} (T : 𝓨 → EuclideanSpace ℝ ι) :
    expFamFinStat T = fun y ↦ expFamCoordEquiv ι (T y) := by rfl

/-- Coordinate evaluation of `expFamFinStat`. -/
@[simp]
theorem expFamFinStat_apply {𝓨 : Type*} (T : 𝓨 → EuclideanSpace ℝ ι) (y : 𝓨)
    (j : Fin (Fintype.card ι)) :
    expFamFinStat T y j = T y ((Fintype.equivFin ι).symm j) := by
  rw [expFamFinStat_def]
  exact expFamCoordEquiv_apply (T y) j

/-- Measurability of `expFamFinStat T` from measurability of `T`. -/
theorem measurable_expFamFinStat {𝓨 : Type*} [MeasurableSpace 𝓨]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) :
    Measurable (expFamFinStat T) :=
  (expFamCoordEquiv ι).continuous.measurable.comp hT

/-- Inner product on `EuclideanSpace ℝ ι` expressed as a `Fin (Fintype.card ι)` coordinate sum. -/
theorem inner_eq_sum_expFamCoordEquiv (θ v : EuclideanSpace ℝ ι) :
    ⟪θ, v⟫_ℝ = ∑ j : Fin (Fintype.card ι), expFamCoordEquiv ι θ j * expFamCoordEquiv ι v j := by
  rw [PiLp.inner_apply, ← (Fintype.equivFin ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Inner product `⟪θ, T y⟫_ℝ` expressed via `expFamCoordEquiv` and `expFamFinStat`. -/
theorem inner_eq_sum_expFamFinStat {𝓨 : Type*} (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) (y : 𝓨) :
    ⟪θ, T y⟫_ℝ = ∑ j : Fin (Fintype.card ι), expFamCoordEquiv ι θ j * expFamFinStat T y j :=
  inner_eq_sum_expFamCoordEquiv θ (T y)

/-- The canonical exponential-family integrand with unit carrier density `a = 1` equals
`Real.exp ⟪θ, T y⟫_ℝ`. -/
theorem expFamilyIntegrand_eq_exp_inner {𝓨 : Type*} (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) (y : 𝓨) :
    expFamilyIntegrand (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ) y =
      Real.exp ⟪θ, T y⟫_ℝ := by
  rw [expFamilyIntegrand_apply, one_mul, inner_eq_sum_expFamFinStat]

end CoordBridge

/-! ### 1. Definitions and Basic Measure Properties (L2012–2019) -/

section Definitions

variable {ι 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]

/-- Natural parameter space `Θ` of a natural exponential family (L2019). -/
noncomputable def expFamNatDomain (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι) :=
  (expFamCoordEquiv ι) ⁻¹' naturalParamDomain ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T)

/-- Unfolding lemma for `expFamNatDomain`. -/
theorem expFamNatDomain_def (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι) :
    expFamNatDomain ν T =
      (expFamCoordEquiv ι) ⁻¹' naturalParamDomain ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) := by
  rfl

/-- Integrability of `y ↦ Real.exp ⟪θ, T y⟫_ℝ` for `θ ∈ expFamNatDomain ν T`. -/
theorem integrable_exp_inner_of_mem_expFamNatDomain {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ expFamNatDomain ν T) :
    Integrable (fun y ↦ Real.exp ⟪θ, T y⟫_ℝ) ν := by
  rw [expFamNatDomain_def] at hθ
  have h1 := ((mem_naturalParamDomain_iff ν _ (expFamFinStat T) _).mp hθ).1
  exact h1.congr (ae_of_all _ fun y ↦ expFamilyIntegrand_eq_exp_inner T θ y)

/-- Membership characterization of `expFamNatDomain`. -/
@[simp]
theorem mem_expFamNatDomain_iff {ν : Measure 𝓨} [NeZero ν] {T : 𝓨 → EuclideanSpace ℝ ι}
    {θ : EuclideanSpace ℝ ι} :
    θ ∈ expFamNatDomain ν T ↔ Integrable (fun y ↦ Real.exp ⟪θ, T y⟫_ℝ) ν := by
  refine ⟨integrable_exp_inner_of_mem_expFamNatDomain, fun h ↦ ?_⟩
  rw [expFamNatDomain_def, Set.mem_preimage, mem_naturalParamDomain_iff, partitionFn_def]
  have heq : expFamilyIntegrand (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ) =
      fun y ↦ Real.exp ⟪θ, T y⟫_ℝ :=
    funext (expFamilyIntegrand_eq_exp_inner T θ)
  rw [heq]
  exact ⟨h, MeasureTheory.integral_exp_pos h⟩

/-- Convexity of the natural parameter domain `expFamNatDomain ν T`. -/
theorem convex_expFamNatDomain (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (hT : Measurable T) :
    Convex ℝ (expFamNatDomain ν T) := by
  rw [expFamNatDomain_def]
  exact (convex_naturalParamDomain ν measurable_const (fun _ ↦ zero_le_one)
    (measurable_expFamFinStat hT)).linear_preimage (expFamCoordEquiv ι).toLinearMap

/-- Normalizing constant `g(θ) = (∫ exp ⟪θ, T y⟫ dν)⁻¹` (L2013). -/
noncomputable def expFamNorm (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  (partitionFn ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ))⁻¹

/-- Bridge lemma relating `expFamNorm` to `ProbabilityTheory.partitionFn`. -/
theorem expFamNorm_eq_inv_partitionFn (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) :
    expFamNorm ν T θ =
      (partitionFn ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ))⁻¹ := by
  rfl

/-- Unfolding lemma for `expFamNorm`. -/
theorem expFamNorm_def (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) :
    expFamNorm ν T θ = (∫ y, Real.exp ⟪θ, T y⟫_ℝ ∂ν)⁻¹ := by
  rw [expFamNorm_eq_inv_partitionFn, partitionFn_def]
  simp_rw [expFamilyIntegrand_eq_exp_inner]

/-- Cumulant function `A(θ) = log ∫ exp ⟪θ, T y⟫ dν = -log g(θ)` (L2023). -/
noncomputable def expFamCumulant (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  logPartition ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ)

/-- Bridge lemma relating `expFamCumulant` to `ProbabilityTheory.logPartition`. -/
theorem expFamCumulant_eq_logPartition (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) :
    expFamCumulant ν T θ =
      logPartition ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ) := by
  rfl

/-- Unfolding lemma for `expFamCumulant`. -/
theorem expFamCumulant_def (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) :
    expFamCumulant ν T θ = Real.log (∫ y, Real.exp ⟪θ, T y⟫_ℝ ∂ν) := by
  rw [expFamCumulant_eq_logPartition, logPartition_apply, partitionFn_def]
  simp_rw [expFamilyIntegrand_eq_exp_inner]

/-- Identity `log g(θ) = -expFamCumulant ν T θ`. -/
@[simp]
theorem log_expFamNorm (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) :
    Real.log (expFamNorm ν T θ) = -expFamCumulant ν T θ := by
  rw [expFamNorm_def, expFamCumulant_def, Real.log_inv]

/-- Exponential family density `p(y | θ) = expFamilyPDFReal ν 1 (expFamFinStat T) (e θ) y`
relative to `ν` (L2012). -/
noncomputable def expFamDensity (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) (y : 𝓨) : ℝ :=
  expFamilyPDFReal ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ) y

/-- Unfolding lemma for `expFamDensity`. -/
theorem expFamDensity_def (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) (y : 𝓨) :
    expFamDensity ν T θ y =
      expFamilyPDFReal ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ) y := by
  rfl

/-- Exponential expression `expFamDensity ν T θ y = Real.exp (⟪θ, T y⟫_ℝ - expFamCumulant ν T θ)`.
-/
theorem expFamDensity_eq_exp_sub_cumulant (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) (y : 𝓨) :
    expFamDensity ν T θ y = Real.exp (⟪θ, T y⟫_ℝ - expFamCumulant ν T θ) := by
  rw [expFamDensity_def, expFamilyPDFReal_apply, one_mul, ← inner_eq_sum_expFamFinStat,
    ← expFamCumulant_eq_logPartition]

/-- Normalized density identity `expFamDensity ν T θ y = expFamNorm ν T θ * Real.exp ⟪θ, T y⟫_ℝ`
on `expFamNatDomain ν T`. -/
theorem expFamDensity_eq_norm_mul_exp {ν : Measure 𝓨} {T : 𝓨 → EuclideanSpace ℝ ι}
    {θ : EuclideanSpace ℝ ι} (hθ : θ ∈ expFamNatDomain ν T) (y : 𝓨) :
    expFamDensity ν T θ y = expFamNorm ν T θ * Real.exp ⟪θ, T y⟫_ℝ := by
  rw [expFamNatDomain_def] at hθ
  rw [expFamDensity_def, expFamilyPDFReal_eq_div hθ y, expFamilyIntegrand_eq_exp_inner,
    expFamNorm_eq_inv_partitionFn, div_eq_inv_mul]

/-- Exponential-family probability measure `P_θ`. -/
noncomputable def expFamMeasure (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : Measure 𝓨 :=
  expFamilyMeasure ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ)

/-- Unfolding lemma for `expFamMeasure`. -/
theorem expFamMeasure_def (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) :
    expFamMeasure ν T θ =
      expFamilyMeasure ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ) := by
  rfl

/-- Bridge lemma identifying `expFamMeasure ν T θ` with `ν.tilted (fun y ↦ ⟪θ, T y⟫_ℝ)` for
`θ ∈ expFamNatDomain ν T`. -/
theorem expFamMeasure_eq_tilted {ν : Measure 𝓨} {T : 𝓨 → EuclideanSpace ℝ ι}
    {θ : EuclideanSpace ℝ ι} (hθ : θ ∈ expFamNatDomain ν T) :
    expFamMeasure ν T θ = ν.tilted (fun y ↦ ⟪θ, T y⟫_ℝ) := by
  rw [expFamNatDomain_def] at hθ
  rw [expFamMeasure_def, expFamilyMeasure_def, Measure.tilted]
  congr 1; ext y
  rw [expFamilyPDFReal_eq_div hθ y, expFamilyIntegrand_eq_exp_inner, partitionFn_def]
  simp_rw [expFamilyIntegrand_eq_exp_inner]

/-- Log-likelihood `log p(y | θ)` of a natural exponential family. -/
noncomputable def expFamLogLik (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι) (y : 𝓨)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  ProbabilityTheory.expFamilyLogLik ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamFinStat T y)
    (expFamCoordEquiv ι θ)

/-- Unfolding lemma for `expFamLogLik`. -/
theorem expFamLogLik_def (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι) (y : 𝓨)
    (θ : EuclideanSpace ℝ ι) :
    expFamLogLik ν T y θ =
      ProbabilityTheory.expFamilyLogLik ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T)
        (expFamFinStat T y) (expFamCoordEquiv ι θ) := by
  rfl

/-- Exact identity `expFamLogLik ν T y θ = Real.log (expFamDensity ν T θ y)`. -/
theorem expFamLogLik_eq_log_expFamDensity (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (y : 𝓨) (θ : EuclideanSpace ℝ ι) :
    expFamLogLik ν T y θ = Real.log (expFamDensity ν T θ y) := by
  rw [expFamLogLik_def, ProbabilityTheory.expFamilyLogLik_apply, expFamDensity_eq_exp_sub_cumulant,
    Real.log_exp, ← inner_eq_sum_expFamFinStat, ← expFamCumulant_eq_logPartition]

/-- Expectation `E_{P_θ}[T]` under `expFamMeasure ν T θ`. -/
noncomputable def expFamMean (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (expFamCoordEquiv ι).symm
    (expFamilyMeanParam ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ))

/-- Unfolding lemma for `expFamMean`. -/
theorem expFamMean_def (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) :
    expFamMean ν T θ =
      (expFamCoordEquiv ι).symm (fun j ↦ ∫ y, expFamFinStat T y j ∂expFamMeasure ν T θ) := by
  rfl

/-- Coordinatewise expectation formula for `expFamMean`. -/
@[simp]
theorem expFamMean_apply (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) (i : ι) :
    expFamMean ν T θ i = ∫ y, T y i ∂expFamMeasure ν T θ := by
  rw [expFamMean_def, expFamCoordEquiv_symm_apply]
  simp only [expFamFinStat_apply, Equiv.symm_apply_apply]

/-- Covariance matrix `Cov_θ[T]` transported from `ProbabilityTheory.expFamilyCovMatrix` (L2027).
-/
noncomputable def expFamCovMatrix (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    expFamilyCovMatrix ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ)
      (Fintype.equivFin ι i) (Fintype.equivFin ι j)

/-- Unfolding lemma for `expFamCovMatrix`. -/
theorem expFamCovMatrix_def (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) :
    expFamCovMatrix ν T θ =
      Matrix.of fun i j ↦
        expFamilyCovMatrix ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ)
          (Fintype.equivFin ι i) (Fintype.equivFin ι j) := by
  rfl

/-- Entrywise evaluation of `expFamCovMatrix`. -/
@[simp]
theorem expFamCovMatrix_apply (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) (i j : ι) :
    expFamCovMatrix ν T θ i j =
      expFamilyCovMatrix ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ)
        (Fintype.equivFin ι i) (Fintype.equivFin ι j) := by
  rw [expFamCovMatrix_def]; rfl

section BasicProperties

variable {ν : Measure 𝓨} {T : 𝓨 → EuclideanSpace ℝ ι} {θ : EuclideanSpace ℝ ι}

/-- Positivity of the partition integral `∫ exp ⟪θ, T y⟫ ∂ν` on `expFamNatDomain ν T`. -/
theorem integral_exp_inner_pos [NeZero ν] (hθ : θ ∈ expFamNatDomain ν T) :
    0 < ∫ y, Real.exp ⟪θ, T y⟫_ℝ ∂ν :=
  MeasureTheory.integral_exp_pos (integrable_exp_inner_of_mem_expFamNatDomain hθ)

/-- Positivity of `expFamNorm ν T θ` on `expFamNatDomain ν T`. -/
theorem expFamNorm_pos [NeZero ν] (hθ : θ ∈ expFamNatDomain ν T) : 0 < expFamNorm ν T θ := by
  rw [expFamNorm_def]; exact inv_pos.mpr (integral_exp_inner_pos hθ)

/-- Exponential of `expFamCumulant` recovers the partition integral on `expFamNatDomain ν T`. -/
theorem exp_expFamCumulant [NeZero ν] (hθ : θ ∈ expFamNatDomain ν T) :
    Real.exp (expFamCumulant ν T θ) = ∫ y, Real.exp ⟪θ, T y⟫_ℝ ∂ν := by
  rw [expFamCumulant_def]; exact Real.exp_log (integral_exp_inner_pos hθ)

/-- Positivity of `expFamDensity ν T θ y` on `expFamNatDomain ν T`. -/
theorem expFamDensity_pos [NeZero ν] (hθ : θ ∈ expFamNatDomain ν T) (y : 𝓨) :
    0 < expFamDensity ν T θ y := by
  rw [expFamDensity_eq_norm_mul_exp hθ]; exact mul_pos (expFamNorm_pos hθ) (Real.exp_pos _)

/-- Exact log-likelihood identity `expFamLogLik ν T y θ = ⟪θ, T y⟫ - expFamCumulant ν T θ`. -/
theorem expFamLogLik_eq_inner_sub_cumulant (_hθ : θ ∈ expFamNatDomain ν T) (y : 𝓨) :
    expFamLogLik ν T y θ = ⟪θ, T y⟫_ℝ - expFamCumulant ν T θ := by
  rw [expFamLogLik_def, ProbabilityTheory.expFamilyLogLik_apply, ← inner_eq_sum_expFamFinStat,
    ← expFamCumulant_eq_logPartition]

/-- `expFamMeasure ν T θ` is a probability measure for `θ ∈ expFamNatDomain ν T`. -/
theorem isProbabilityMeasure_expFamMeasure (hθ : θ ∈ expFamNatDomain ν T) :
    IsProbabilityMeasure (expFamMeasure ν T θ) := by
  rw [expFamNatDomain_def] at hθ
  rw [expFamMeasure_def]
  exact isProbabilityMeasure_expFamilyMeasure (fun _ ↦ zero_le_one) hθ

/-- At `θ = 0`, `expFamMeasure ν T 0 = ν` when `ν` is a probability measure. -/
@[simp]
theorem expFamMeasure_zero [IsProbabilityMeasure ν] : expFamMeasure ν T 0 = ν := by
  have hZ : partitionFn ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) 0 = 1 := by
    rw [partitionFn_def]
    simp [expFamilyIntegrand_apply]
  have hA : logPartition ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) 0 = 0 := by
    rw [logPartition_apply, hZ, Real.log_one]
  rw [expFamMeasure_def, expFamilyMeasure_def]
  have hpdf : (fun x ↦ ENNReal.ofReal
      (expFamilyPDFReal ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι 0) x)) =
      fun _ ↦ (1 : ℝ≥0∞) := by
    ext x
    rw [map_zero, expFamilyPDFReal_apply, hA]
    simp
  rw [hpdf]
  change ν.withDensity 1 = ν
  exact withDensity_one

/-- Real-valued change-of-measure integral formula for `expFamMeasure ν T θ`. -/
theorem integral_expFamMeasure_real (hT : Measurable T) (g : 𝓨 → ℝ) :
    ∫ y, g y ∂(expFamMeasure ν T θ) = ∫ y, expFamDensity ν T θ y * g y ∂ν := by
  simp_rw [expFamMeasure_def, expFamDensity_def]
  exact integral_expFamilyMeasure_eq measurable_const (fun _ ↦ zero_le_one)
    (measurable_expFamFinStat hT) (expFamCoordEquiv ι θ) g

/-- Change-of-measure integral formula for `expFamMeasure ν T θ`. -/
theorem integral_expFamMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : Measurable T) (g : 𝓨 → E) :
    ∫ y, g y ∂(expFamMeasure ν T θ) = ∫ y, expFamDensity ν T θ y • g y ∂ν := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal
      (expFamilyPDFReal ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ) y)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_expFamilyPDFReal ν measurable_const (measurable_expFamFinStat hT) _)
  rw [expFamMeasure_def, expFamilyMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (expFamilyPDFReal_nonneg ν _ _ zero_le_one), expFamDensity_def]

/-- Real-valued integrability characterization under `expFamMeasure ν T θ` via density. -/
theorem integrable_expFamMeasure_real_iff (hT : Measurable T) (g : 𝓨 → ℝ) :
    Integrable g (expFamMeasure ν T θ) ↔
      Integrable (fun y ↦ expFamDensity ν T θ y * g y) ν := by
  simp_rw [expFamMeasure_def, expFamDensity_def]
  exact ProbabilityTheory.integrable_expFamilyMeasure_iff measurable_const (fun _ ↦ zero_le_one)
    (measurable_expFamFinStat hT) (expFamCoordEquiv ι θ)

/-- Integrability characterization under `expFamMeasure ν T θ` on `expFamNatDomain ν T`. -/
theorem integrable_expFamMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hθ : θ ∈ expFamNatDomain ν T) (g : 𝓨 → E) :
    Integrable g (expFamMeasure ν T θ) ↔ Integrable (fun y ↦ Real.exp ⟪θ, T y⟫_ℝ • g y) ν := by
  rw [expFamMeasure_eq_tilted hθ]
  exact integrable_tilted_iff (integrable_exp_inner_of_mem_expFamNatDomain hθ) g

end BasicProperties

end Definitions

/-! ### 2. Moments, Domain Geometry, and Calculus via `ExponentialFamily.Basic` -/

section MomentsAndCalculus

variable {ι 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]

private lemma isOpen_coordImage_interior (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι) :
    IsOpen ((expFamCoordEquiv ι) '' interior (expFamNatDomain ν T)) := by
  have heq : (expFamCoordEquiv ι) '' interior (expFamNatDomain ν T) =
      (expFamCoordEquiv ι).symm ⁻¹' interior (expFamNatDomain ν T) := by
    ext η
    refine ⟨?_, fun h ↦
      ⟨(expFamCoordEquiv ι).symm η, h, (expFamCoordEquiv ι).apply_symm_apply η⟩⟩
    rintro ⟨θ, hθ, rfl⟩
    simpa using hθ
  rw [heq]
  exact isOpen_interior.preimage (expFamCoordEquiv ι).symm.continuous

private lemma coordImage_interior_subset (ν : Measure 𝓨) (T : 𝓨 → EuclideanSpace ℝ ι) :
    (expFamCoordEquiv ι) '' interior (expFamNatDomain ν T) ⊆
      naturalParamDomain ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) := by
  rintro η ⟨θ, hθ, rfl⟩
  have hmem : θ ∈ expFamNatDomain ν T := interior_subset hθ
  rwa [expFamNatDomain_def] at hmem

/-- Integrability of `T` under `expFamMeasure ν T θ` for `θ ∈ interior (expFamNatDomain ν T)`. -/
theorem integrable_stat_expFamMeasure {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    Integrable T (expFamMeasure ν T θ) := by
  classical
  have hcoord : ∀ j : Fin (Fintype.card ι),
      Integrable (fun y ↦ expFamFinStat T y j) (expFamMeasure ν T θ) := fun j ↦ by
    simpa only [← expFamMeasure_def] using
      ProbabilityTheory.integrable_coord_expFamilyMeasure (μ := ν) (a := fun _ ↦ (1 : ℝ))
        measurable_const (fun _ ↦ zero_le_one) (measurable_expFamFinStat hT)
        (isOpen_coordImage_interior ν T) (coordImage_interior_subset ν T)
        (Set.mem_image_of_mem _ hθ) j
  have hint_fin : Integrable (expFamFinStat T) (expFamMeasure ν T θ) :=
    integrable_pi_iff.mpr hcoord
  exact ((expFamCoordEquiv ι).symm.toContinuousLinearMap.integrable_comp hint_fin).congr
    (ae_of_all _ fun y ↦ (expFamCoordEquiv ι).symm_apply_apply (T y))

/-- `MemLp T 2 (expFamMeasure ν T θ)` at interior parameters. -/
theorem memLp_two_stat_expFamMeasure {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    MemLp T 2 (expFamMeasure ν T θ) := by
  refine (memLp_two_iff_integrable_sq_norm hT.aestronglyMeasurable).mpr ?_
  have hsq : (fun y ↦ ‖T y‖ ^ 2) = fun y ↦ ∑ i : ι, T y i * T y i := by
    ext y
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hsq]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have h := ProbabilityTheory.integrable_coord_mul_coord_expFamilyMeasure (μ := ν)
    (a := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one)
    (measurable_expFamFinStat hT) (isOpen_coordImage_interior ν T)
    (coordImage_interior_subset ν T) (Set.mem_image_of_mem _ hθ)
    (Fintype.equivFin ι i) (Fintype.equivFin ι i)
  simpa only [expFamFinStat_apply, Equiv.symm_apply_apply, ← expFamMeasure_def] using h

/-- `expFamMean ν T θ` equals the Bochner integral `∫ y, T y ∂(expFamMeasure ν T θ)` at interior
parameters. -/
theorem expFamMean_eq_integral {ν : Measure 𝓨} {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T)
    {θ : EuclideanSpace ℝ ι} (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    expFamMean ν T θ = ∫ y, T y ∂(expFamMeasure ν T θ) := by
  have hint := integrable_stat_expFamMeasure hT hθ
  ext i
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
  simp only [EuclideanSpace.coe_proj] at hproj
  rw [expFamMean_apply, hproj]

/-- `expFamCovMatrix ν T θ` agrees with `TauCeti.covMatrix ((expFamMeasure ν T θ).map T)` at
interior parameters. -/
theorem expFamCovMatrix_eq_tauCeti_covMatrix {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    expFamCovMatrix ν T θ = TauCeti.covMatrix ((expFamMeasure ν T θ).map T) := by
  have _ := isProbabilityMeasure_expFamMeasure (interior_subset hθ)
  have hL2 := memLp_two_stat_expFamMeasure hT hθ
  have hcoord (k : ι) : MemLp (fun y ↦ T y k) 2 (expFamMeasure ν T θ) := by
    simpa only [EuclideanSpace.coe_proj] using
      hL2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  ext i j
  rw [expFamCovMatrix_apply,
    ProbabilityTheory.expFamilyCovMatrix_eq_integral_mul_sub measurable_const (fun _ ↦ zero_le_one)
      (measurable_expFamFinStat hT) (isOpen_coordImage_interior ν T)
      (coordImage_interior_subset ν T) (Set.mem_image_of_mem _ hθ),
    TauCeti.covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hT.aemeasurable,
    covariance_eq_sub (hcoord i) (hcoord j)]
  simp only [expFamFinStat_apply, Equiv.symm_apply_apply, expFamilyMeanParam_apply,
    ← expFamMeasure_def, Pi.mul_apply]

/-- `expFamLogLik ν T · θ` is integrable under `expFamMeasure ν T θ₀`. -/
theorem integrable_expFamLogLik_expFamMeasure {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ₀ θ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) (hθ : θ ∈ expFamNatDomain ν T) :
    Integrable (fun y ↦ expFamLogLik ν T y θ) (expFamMeasure ν T θ₀) := by
  have _ := isProbabilityMeasure_expFamMeasure (interior_subset hθ₀)
  rw [show (fun y ↦ expFamLogLik ν T y θ) = fun y ↦ innerSL ℝ θ (T y) - expFamCumulant ν T θ by
    ext y; rw [expFamLogLik_eq_inner_sub_cumulant hθ, innerSL_apply_apply]]
  exact ((innerSL ℝ θ).integrable_comp (integrable_stat_expFamMeasure hT hθ₀)).sub
    (integrable_const _)

/-- First derivative (gradient) of `expFamCumulant ν T` at an interior parameter:
`∇ expFamCumulant ν T θ = expFamMean ν T θ` (Eq. L2023). -/
theorem hasGradientAt_expFamCumulant {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    HasGradientAt (expFamCumulant ν T) (expFamMean ν T θ) θ := by
  have hlog := ProbabilityTheory.hasFDerivAt_logPartition (μ := ν) (a := fun _ ↦ (1 : ℝ))
    measurable_const (fun _ ↦ zero_le_one) (measurable_expFamFinStat hT)
    (isOpen_coordImage_interior ν T) (coordImage_interior_subset ν T)
    (Set.mem_image_of_mem _ hθ)
  have heq : expFamCumulant ν T =
      logPartition ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) ∘ expFamCoordEquiv ι :=
    funext fun τ ↦ expFamCumulant_eq_logPartition ν T τ
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine (hlog.comp θ (expFamCoordEquiv ι).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  rw [inner_eq_sum_expFamCoordEquiv (expFamMean ν T θ) v]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : expFamCoordEquiv ι (expFamMean ν T θ) j =
      expFamilyMeanParam ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ) j := by
    rw [expFamMean_def, expFamMeasure_def, expFamilyMeanParam_def,
      (expFamCoordEquiv ι).apply_symm_apply]
  rw [hj, mul_comm]

/-- Gradient of `log (expFamNorm ν T θ) = -expFamMean ν T θ` at interior points (Eq. L2023). -/
theorem hasGradientAt_log_expFamNorm {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    HasGradientAt (fun θ' ↦ Real.log (expFamNorm ν T θ')) (-expFamMean ν T θ) θ := by
  have heq : (fun θ' ↦ Real.log (expFamNorm ν T θ')) = fun θ' ↦ -expFamCumulant ν T θ' :=
    funext (log_expFamNorm ν T)
  rw [heq, hasGradientAt_iff_hasFDerivAt, map_neg]
  exact (hasGradientAt_expFamCumulant hT hθ).hasFDerivAt.neg

/-- Continuity of `expFamCumulant ν T` on `interior (expFamNatDomain ν T)`. -/
theorem continuousOn_expFamCumulant {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) :
    ContinuousOn (expFamCumulant ν T) (interior (expFamNatDomain ν T)) :=
  fun _ hθ ↦ (hasGradientAt_expFamCumulant hT hθ).continuousAt.continuousWithinAt

/-- Second-order calculus of exponential families: `fderiv ℝ (expFamMean ν T) θ` equals
`Matrix.toEuclideanCLM (𝕜 := ℝ) (expFamCovMatrix ν T θ)` at interior parameters (Eq. L2027). -/
theorem hasFDerivAt_expFamMean [DecidableEq ι] {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    HasFDerivAt (expFamMean ν T) (Matrix.toEuclideanCLM (𝕜 := ℝ) (expFamCovMatrix ν T θ)) θ := by
  have hpi : HasFDerivAt
      (expFamilyMeanParam ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T))
      (ContinuousLinearMap.pi fun j : Fin (Fintype.card ι) ↦
        ∑ i : Fin (Fintype.card ι),
          expFamilyCovMatrix ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ) i j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Fintype.card ι) ↦ ℝ) i)
      (expFamCoordEquiv ι θ) :=
    hasFDerivAt_pi.mpr fun j ↦ ProbabilityTheory.hasFDerivAt_expFamilyMeanParam (μ := ν)
      (a := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one)
      (measurable_expFamFinStat hT) (isOpen_coordImage_interior ν T)
      (coordImage_interior_subset ν T) (Set.mem_image_of_mem _ hθ) j
  have heq : expFamMean ν T = (expFamCoordEquiv ι).symm ∘
      expFamilyMeanParam ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) ∘ expFamCoordEquiv ι := by
    ext τ i
    rw [Function.comp_apply, Function.comp_apply, expFamMean_apply, expFamCoordEquiv_symm_apply,
      expFamilyMeanParam_apply]
    simp [expFamFinStat_apply, expFamMeasure_def]
  rw [heq]
  have hcomp := (expFamCoordEquiv ι).symm.hasFDerivAt.comp θ
    (hpi.comp θ (expFamCoordEquiv ι).hasFDerivAt)
  refine hcomp.congr_fderiv ?_
  ext h a
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    expFamCoordEquiv_symm_apply, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, expFamCoordEquiv_apply,
    Matrix.toEuclideanCLM_apply]
  rw [Matrix.toLpLin_apply]
  change ∑ x, expFamilyCovMatrix ν (fun _ ↦ 1) (expFamFinStat T) (expFamCoordEquiv ι θ) x
      (Fintype.equivFin ι a) * h ((Fintype.equivFin ι).symm x) =
    (expFamCovMatrix ν T θ *ᵥ h.ofLp) a
  rw [Matrix.mulVec, dotProduct, ← (Fintype.equivFin ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [expFamilyCovMatrix_comm, expFamCovMatrix_apply, Equiv.apply_symm_apply]

/-- `expFamCovMatrix ν T θ` is positive semidefinite at every interior parameter. -/
theorem posSemidef_expFamCovMatrix {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ interior (expFamNatDomain ν T)) :
    (expFamCovMatrix ν T θ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, expFamCovMatrix_apply]
    exact expFamilyCovMatrix_comm ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ)
      (Fintype.equivFin ι j) (Fintype.equivFin ι i)
  · let y : Fin (Fintype.card ι) → ℝ := fun j ↦ x ((Fintype.equivFin ι).symm j)
    have hsum : star x ⬝ᵥ (expFamCovMatrix ν T θ).mulVec x =
        ∑ p : Fin (Fintype.card ι), ∑ q : Fin (Fintype.card ι),
          y p * expFamilyCovMatrix ν (fun _ ↦ (1 : ℝ)) (expFamFinStat T) (expFamCoordEquiv ι θ)
            p q * y q := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      rw [← (Fintype.equivFin ι).symm.sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← (Fintype.equivFin ι).symm.sum_comp]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [y, expFamCovMatrix_apply, mul_assoc]
    rw [hsum]
    exact ProbabilityTheory.dotProduct_mulVec_expFamilyCovMatrix_nonneg (μ := ν)
      (a := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one)
      (measurable_expFamFinStat hT) (isOpen_coordImage_interior ν T)
      (coordImage_interior_subset ν T) (Set.mem_image_of_mem _ hθ) y

/-- Coordinate formula for `expFamCovMatrix ν T θ i j` at interior parameters. -/
theorem expFamCovMatrix_apply_eq {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {θ : EuclideanSpace ℝ ι}
    (hθ : θ ∈ interior (expFamNatDomain ν T)) (i j : ι) :
    expFamCovMatrix ν T θ i j =
      (∫ y, Real.exp ⟪θ, T y⟫_ℝ ∂ν)⁻¹ * (∫ y, Real.exp ⟪θ, T y⟫_ℝ * (T y i * T y j) ∂ν) -
        expFamMean ν T θ i * expFamMean ν T θ j := by
  have hθ_mem : θ ∈ expFamNatDomain ν T := interior_subset hθ
  rw [expFamNatDomain_def] at hθ_mem
  rw [expFamCovMatrix_apply,
    ProbabilityTheory.expFamilyCovMatrix_eq_integral_mul_sub measurable_const (fun _ ↦ zero_le_one)
      (measurable_expFamFinStat hT) (isOpen_coordImage_interior ν T)
      (coordImage_interior_subset ν T) (Set.mem_image_of_mem _ hθ),
    ProbabilityTheory.integral_expFamilyMeasure_eq_div measurable_const (fun _ ↦ zero_le_one)
      (measurable_expFamFinStat hT) hθ_mem,
    partitionFn_def]
  simp only [expFamFinStat_apply, Equiv.symm_apply_apply, expFamilyIntegrand_eq_exp_inner,
    expFamilyMeanParam_apply, ← expFamMeasure_def, ← expFamMean_apply]

end MomentsAndCalculus

/-! ### 3. `C¹` Smoothness of Mean and Covariance Maps (L2027) -/

section CovarianceSmoothness

variable {ι 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]

private def expFamCorner {q : ℕ} (η₀ : Fin q → ℝ) (δ : ℝ) (s : Finset (Fin q)) :
    Fin q → ℝ :=
  fun j ↦ η₀ j + if j ∈ s then δ else -δ

private lemma expFamCorner_mem_of_ball {q : ℕ} {Ω : Set (Fin q → ℝ)} {η : Fin q → ℝ} {r δ : ℝ}
    (hball : Metric.ball η r ⊆ Ω) (hδ : 0 ≤ δ) (h3 : 3 * δ ≤ r) (hr : 0 < r)
    (s : Finset (Fin q)) : expFamCorner η δ s ∈ Ω := by
  have hnorm : ‖expFamCorner η δ s - η‖ ≤ δ := by
    rw [pi_norm_le_iff_of_nonneg hδ]
    intro j
    simp only [expFamCorner, Pi.sub_apply, add_sub_cancel_left]
    split_ifs <;> simp [abs_of_nonneg hδ]
  exact hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hnorm.trans_lt (by linarith))

omit [MeasurableSpace 𝓨] in
private lemma exp_sum_le_sum_expFamCorner {q : ℕ} (T' : 𝓨 → Fin q → ℝ) {η₀ η : Fin q → ℝ}
    {δ : ℝ} (hη : ‖η - η₀‖ ≤ δ) (y : 𝓨) :
    expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y ≤
      ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
        expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' (expFamCorner η₀ δ s) y := by
  have hcoord : ∀ j : Fin q,
      Real.exp ((η j - η₀ j) * T' y j) ≤ Real.exp (δ * T' y j) + Real.exp (-δ * T' y j) := by
    intro j
    have hj : |η j - η₀ j| ≤ δ := (norm_le_pi_norm (η - η₀) j).trans hη
    rcases le_total 0 (T' y j) with ht | ht
    · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hj) ht),
        Real.exp_pos (-δ * T' y j)]
    · have hneg : -(η j - η₀ j) ≤ δ := (neg_le_abs _).trans hj
      linarith [Real.exp_le_exp.mpr (by nlinarith : (η j - η₀ j) * T' y j ≤ -δ * T' y j),
        Real.exp_pos (δ * T' y j)]
  have hprod : Real.exp (∑ j : Fin q, (η j - η₀ j) * T' y j) ≤
      ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
        Real.exp (∑ j : Fin q, (if j ∈ s then δ else -δ) * T' y j) := by
    rw [Real.exp_sum]
    calc ∏ j : Fin q, Real.exp ((η j - η₀ j) * T' y j)
        ≤ ∏ j : Fin q, (Real.exp (δ * T' y j) + Real.exp (-δ * T' y j)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ hcoord j
      _ = ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
            (∏ j ∈ s, Real.exp (δ * T' y j)) *
              (∏ j ∈ Finset.univ \ s, Real.exp (-δ * T' y j)) :=
          Finset.prod_add (fun j ↦ Real.exp (δ * T' y j)) (fun j ↦ Real.exp (-δ * T' y j)) _
      _ = ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
            Real.exp (∑ j : Fin q, (if j ∈ s then δ else -δ) * T' y j) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
          congr 1
          rw [← Finset.sum_sdiff (Finset.mem_powerset.mp hs), add_comm]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2])
            (Finset.sum_congr rfl fun j hj ↦ by simp [hj])
  calc expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y
      = expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η₀ y *
          Real.exp (∑ j : Fin q, (η j - η₀ j) * T' y j) := by
        simp only [expFamilyIntegrand_apply, one_mul, ← Real.exp_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η₀ y *
          ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
            Real.exp (∑ j : Fin q, (if j ∈ s then δ else -δ) * T' y j) :=
        mul_le_mul_of_nonneg_left hprod (expFamilyIntegrand_nonneg zero_le_one)
    _ = ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
          expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' (expFamCorner η₀ δ s) y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [expFamilyIntegrand_apply, one_mul, expFamCorner, ← Real.exp_add,
          ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma nonneg_mul_pow_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    a * b ^ m ≤ a ^ (m + 1) + b ^ (m + 1) := by
  rcases le_total a b with hab | hba
  · have h1 : a * b ^ m ≤ b ^ (m + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hab (pow_nonneg hb m)
    linarith [pow_nonneg ha (m + 1)]
  · have h1 : a * b ^ m ≤ a ^ (m + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba m) ha
    linarith [pow_nonneg hb (m + 1)]

omit [MeasurableSpace 𝓨] in
private lemma abs_mul_coord_le {q : ℕ} (T' : 𝓨 → Fin q → ℝ) {g : 𝓨 → ℝ} {m : ℕ} {Cg : ℝ}
    (hCg : 0 ≤ Cg) (hg_bd : ∀ y, |g y| ≤ Cg * (1 + ∑ k : Fin q, |T' y k| ^ m))
    (j : Fin q) (y : 𝓨) :
    |g y * T' y j| ≤ (Cg * ((q : ℝ) + 2)) * (1 + ∑ k : Fin q, |T' y k| ^ (m + 1)) := by
  have h1 : |g y * T' y j| ≤ Cg * (|T' y j| + ∑ k : Fin q, |T' y j| * |T' y k| ^ m) := by
    rw [abs_mul]
    calc |g y| * |T' y j|
        ≤ (Cg * (1 + ∑ k : Fin q, |T' y k| ^ m)) * |T' y j| :=
          mul_le_mul_of_nonneg_right (hg_bd y) (abs_nonneg _)
      _ = Cg * (|T' y j| + ∑ k : Fin q, |T' y j| * |T' y k| ^ m) := by
          rw [mul_assoc, one_add_mul, Finset.sum_mul]
          congr 1; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h2 : |T' y j| ≤ 1 + |T' y j| ^ (m + 1) := by
    rcases le_or_gt |T' y j| 1 with hle | hgt
    · linarith [pow_nonneg (abs_nonneg (T' y j)) (m + 1)]
    · have hpow : |T' y j| ≤ |T' y j| ^ (m + 1) := le_self_pow₀ hgt.le (Nat.add_one_ne_zero m)
      linarith
  have h3 : ∑ k : Fin q, |T' y j| * |T' y k| ^ m ≤
      (q : ℝ) * |T' y j| ^ (m + 1) + ∑ k : Fin q, |T' y k| ^ (m + 1) := by
    calc ∑ k : Fin q, |T' y j| * |T' y k| ^ m
        ≤ ∑ k : Fin q, (|T' y j| ^ (m + 1) + |T' y k| ^ (m + 1)) :=
          Finset.sum_le_sum fun k _ ↦ nonneg_mul_pow_le_add_pow (abs_nonneg _) (abs_nonneg _) m
      _ = (q : ℝ) * |T' y j| ^ (m + 1) + ∑ k : Fin q, |T' y k| ^ (m + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hj_le : |T' y j| ^ (m + 1) ≤ ∑ k : Fin q, |T' y k| ^ (m + 1) :=
    Finset.single_le_sum (f := fun k : Fin q ↦ |T' y k| ^ (m + 1))
      (fun k _ ↦ pow_nonneg (abs_nonneg _) (m + 1)) (Finset.mem_univ j)
  have hsum_nn : 0 ≤ ∑ k : Fin q, |T' y k| ^ (m + 1) :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _
  calc |g y * T' y j|
      ≤ Cg * (1 + |T' y j| ^ (m + 1) +
          ((q : ℝ) * |T' y j| ^ (m + 1) + ∑ k : Fin q, |T' y k| ^ (m + 1))) :=
        h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h3) hCg)
    _ ≤ Cg * (1 + ∑ k : Fin q, |T' y k| ^ (m + 1) +
          ((q : ℝ) * ∑ k : Fin q, |T' y k| ^ (m + 1) +
            ∑ k : Fin q, |T' y k| ^ (m + 1))) := by gcongr
    _ ≤ (Cg * ((q : ℝ) + 2)) * (1 + ∑ k : Fin q, |T' y k| ^ (m + 1)) := by
        have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith

private noncomputable def finStatLinear {q : ℕ} (T' : 𝓨 → Fin q → ℝ) (y : 𝓨) :
    (Fin q → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin q, T' y j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j

omit [MeasurableSpace 𝓨] in
private lemma finStatLinear_apply {q : ℕ} (T' : 𝓨 → Fin q → ℝ) (y : 𝓨) (v : Fin q → ℝ) :
    finStatLinear T' y v = ∑ j : Fin q, v j * T' y j := by
  simp only [finStatLinear, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_comm]

omit [MeasurableSpace 𝓨] in
private lemma norm_finStatLinear_le {q : ℕ} (T' : 𝓨 → Fin q → ℝ) (y : 𝓨) :
    ‖finStatLinear T' y‖ ≤ ∑ j : Fin q, |T' y j| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_)
  rw [one_mul, ContinuousLinearMap.proj_apply]
  exact norm_le_pi_norm v j

private lemma integrable_mul_poly_exp {ν : Measure 𝓨} {T : 𝓨 → EuclideanSpace ℝ ι}
    (hT : Measurable T) {g : 𝓨 → ℝ} (hg : Measurable g) {m : ℕ} {Cg : ℝ} (_hCg : 0 ≤ Cg)
    (hg_bd : ∀ y, |g y| ≤ Cg * (1 + ∑ k : Fin (Fintype.card ι), |expFamFinStat T y k| ^ m))
    {η : Fin (Fintype.card ι) → ℝ}
    (hη : η ∈ (expFamCoordEquiv ι) '' interior (expFamNatDomain ν T)) :
    Integrable (fun y ↦ g y * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) (expFamFinStat T) η y) ν := by
  let T' := expFamFinStat T
  have hT' := measurable_expFamFinStat hT
  have h0 : Integrable (fun y ↦ 1 * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y) ν := by
    have hmem : η ∈ naturalParamDomain ν (fun _ ↦ (1 : ℝ)) T' := coordImage_interior_subset ν T hη
    simpa only [one_mul] using hmem.1
  have hk : Integrable (fun y ↦
      ∑ k : Fin (Fintype.card ι), |T' y k| ^ m * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y)
      ν :=
    integrable_finsetSum Finset.univ fun k _ ↦
      ProbabilityTheory.integrable_abs_coord_mul_expFamilyIntegrand measurable_const
        (fun _ ↦ zero_le_one) hT' (isOpen_coordImage_interior ν T)
        (coordImage_interior_subset ν T) hη k m
  have hdom : Integrable (fun y ↦ Cg * (1 * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y +
      ∑ k : Fin (Fintype.card ι), |T' y k| ^ m * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y))
      ν :=
    (h0.add hk).const_mul Cg
  have hm : AEStronglyMeasurable
      (fun y ↦ g y * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y) ν :=
    (hg.mul (measurable_expFamilyIntegrand measurable_const hT' η)).aestronglyMeasurable
  refine hdom.mono' hm (ae_of_all _ fun y ↦ ?_)
  change |g y * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y| ≤ _
  rw [abs_mul, abs_of_nonneg (expFamilyIntegrand_nonneg (a := fun _ ↦ (1 : ℝ)) (T := T')
    (η := η) (x := y) zero_le_one)]
  have h1 := mul_le_mul_of_nonneg_right (hg_bd y)
    (expFamilyIntegrand_nonneg (a := fun _ ↦ (1 : ℝ)) (T := T') (η := η) (x := y) zero_le_one)
  refine h1.trans_eq ?_
  rw [mul_assoc, one_add_mul, Finset.sum_mul, one_mul]

private lemma hasFDerivAt_integral_mul_poly_exp {ν : Measure 𝓨} {T : 𝓨 → EuclideanSpace ℝ ι}
    (hT : Measurable T) {g : 𝓨 → ℝ} (hg : Measurable g) {m : ℕ} {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg_bd : ∀ y, |g y| ≤ Cg * (1 + ∑ k : Fin (Fintype.card ι), |expFamFinStat T y k| ^ m))
    {η₀ : Fin (Fintype.card ι) → ℝ}
    (hη₀ : η₀ ∈ (expFamCoordEquiv ι) '' interior (expFamNatDomain ν T)) :
    HasFDerivAt
      (fun η ↦ ∫ y, g y * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) (expFamFinStat T) η y ∂ν)
      (∑ j : Fin (Fintype.card ι),
        (∫ y, (g y * expFamFinStat T y j) *
            expFamilyIntegrand (fun _ ↦ (1 : ℝ)) (expFamFinStat T) η₀ y ∂ν) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Fintype.card ι) ↦ ℝ) j)
      η₀ := by
  let q := Fintype.card ι
  let T' := expFamFinStat T
  have hT' := measurable_expFamFinStat hT
  let Ω := (expFamCoordEquiv ι) '' interior (expFamNatDomain ν T)
  have hΩ_open : IsOpen Ω := isOpen_coordImage_interior ν T
  have hΩ_sub : Ω ⊆ naturalParamDomain ν (fun _ ↦ (1 : ℝ)) T' := coordImage_interior_subset ν T
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open η₀ hη₀
  set δ : ℝ := r / 3
  have hδ : 0 < δ := by positivity
  have h3δ : 3 * δ ≤ r := by dsimp only [δ]; linarith
  let F : (Fin q → ℝ) → 𝓨 → ℝ :=
    fun η y ↦ g y * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y
  let F' : (Fin q → ℝ) → 𝓨 → (Fin q → ℝ) →L[ℝ] ℝ :=
    fun η y ↦ (g y * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y) • finStatLinear T' y
  let corner := expFamCorner η₀ δ
  let bound : 𝓨 → ℝ := fun y ↦
    ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
      ∑ j : Fin q, Cg * (|T' y j| + ∑ k : Fin q, (|T' y j| ^ (m + 1) + |T' y k| ^ (m + 1))) *
        expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' (corner s) y
  have hF_meas : ∀ᶠ η in 𝓝 η₀, AEStronglyMeasurable (F η) ν :=
    Eventually.of_forall fun η ↦
      (hg.mul (measurable_expFamilyIntegrand measurable_const hT' η)).aestronglyMeasurable
  have hc_int : ∀ j : Fin q,
      Integrable (fun y ↦ (g y * T' y j) * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η₀ y) ν :=
    fun j ↦ integrable_mul_poly_exp hT (hg.mul ((measurable_pi_apply j).comp hT'))
      (mul_nonneg hCg (by positivity)) (abs_mul_coord_le T' hCg hg_bd j) hη₀
  have hF'_eq : F' η₀ = fun y ↦
      ∑ j : Fin q, ((g y * T' y j) * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η₀ y) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j := by
    ext y v
    simp only [F', finStatLinear_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hF'_meas : AEStronglyMeasurable (F' η₀) ν := by
    rw [hF'_eq]
    induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact aestronglyMeasurable_zero
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact ((hc_int j).aestronglyMeasurable.smul_const _).add ih
  have hint_eq : ∫ y, F' η₀ y ∂ν =
      ∑ j : Fin q, (∫ y, (g y * T' y j) * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η₀ y ∂ν) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j := by
    rw [hF'_eq, integral_finsetSum Finset.univ fun j _ ↦ (hc_int j).smul_const _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_smul_const _ _
  have h_bound : ∀ᵐ y ∂ν, ∀ η ∈ Metric.ball η₀ δ, ‖F' η y‖ ≤ bound y := by
    refine ae_of_all _ fun y η hη ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hη
    have hprod_le : |g y| * ∑ j : Fin q, |T' y j| ≤
        ∑ j : Fin q, Cg * (|T' y j| + ∑ k : Fin q, (|T' y j| ^ (m + 1) + |T' y k| ^ (m + 1))) := by
      calc |g y| * ∑ j : Fin q, |T' y j|
          ≤ Cg * (1 + ∑ k : Fin q, |T' y k| ^ m) * ∑ j : Fin q, |T' y j| :=
            mul_le_mul_of_nonneg_right (hg_bd y) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        _ = ∑ j : Fin q, Cg * (|T' y j| + ∑ k : Fin q, |T' y j| * |T' y k| ^ m) := by
            rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [one_add_mul, Finset.sum_mul]
            congr 1; congr 1
            exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        _ ≤ ∑ j : Fin q, Cg * (|T' y j| + ∑ k : Fin q, (|T' y j| ^ (m + 1) + |T' y k| ^ (m + 1))) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦
                nonneg_mul_pow_le_add_pow (abs_nonneg _) (abs_nonneg _) m)) hCg
    have hnorm_F' : ‖F' η y‖ =
        |g y| * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y * ‖finStatLinear T' y‖ := by
      dsimp only [F']
      rw [norm_smul, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (expFamilyIntegrand_nonneg (a := fun _ ↦ (1 : ℝ)) (T := T') (η := η)
          (x := y) zero_le_one)]
    calc ‖F' η y‖
        = expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y * (|g y| * ‖finStatLinear T' y‖) := by
          rw [hnorm_F']; ring
      _ ≤ (∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
            expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' (corner s) y) *
            (|g y| * ∑ j : Fin q, |T' y j|) :=
          mul_le_mul (exp_sum_le_sum_expFamCorner T' hη.le y)
            (mul_le_mul_of_nonneg_left (norm_finStatLinear_le T' y) (abs_nonneg _))
            (by positivity) (Finset.sum_nonneg fun _ _ ↦ expFamilyIntegrand_nonneg zero_le_one)
      _ ≤ (∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
            expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' (corner s) y) *
            ∑ j : Fin q, Cg *
              (|T' y j| + ∑ k : Fin q, (|T' y j| ^ (m + 1) + |T' y k| ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left hprod_le
            (Finset.sum_nonneg fun _ _ ↦ expFamilyIntegrand_nonneg zero_le_one)
      _ = bound y := by
          dsimp only [bound]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h_bound_int : Integrable bound ν := by
    refine integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    have hs_mem := expFamCorner_mem_of_ball hball hδ.le h3δ hr s
    have h1 : Integrable (fun y ↦ |T' y j| * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' (corner s) y)
        ν := by
      simpa only [pow_one] using ProbabilityTheory.integrable_abs_coord_mul_expFamilyIntegrand
        measurable_const (fun _ ↦ zero_le_one) hT' hΩ_open hΩ_sub hs_mem j 1
    have h2 : Integrable (fun y ↦
        (∑ k : Fin q, (|T' y j| ^ (m + 1) + |T' y k| ^ (m + 1))) *
          expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' (corner s) y) ν := by
      simp_rw [Finset.sum_mul, add_mul]
      refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
      exact (ProbabilityTheory.integrable_abs_coord_mul_expFamilyIntegrand measurable_const
        (fun _ ↦ zero_le_one) hT' hΩ_open hΩ_sub hs_mem j (m + 1)).add
        (ProbabilityTheory.integrable_abs_coord_mul_expFamilyIntegrand measurable_const
          (fun _ ↦ zero_le_one) hT' hΩ_open hΩ_sub hs_mem k (m + 1))
    refine ((h1.add h2).const_mul Cg).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  have h_diff : ∀ᵐ y ∂ν, ∀ η ∈ Metric.ball η₀ δ, HasFDerivAt (fun x ↦ F x y) (F' η y) η := by
    refine ae_of_all _ fun y η _ ↦ ?_
    have hlin : HasFDerivAt (fun η' : Fin q → ℝ ↦ ∑ j : Fin q, η' j * T' y j)
        (finStatLinear T' y) η := by
      rw [show (fun η' : Fin q → ℝ ↦ ∑ j : Fin q, η' j * T' y j) =
          fun η' ↦ finStatLinear T' y η' from funext fun η' ↦ (finStatLinear_apply T' y η').symm]
      exact (finStatLinear T' y).hasFDerivAt
    have hexp : HasFDerivAt (fun η' ↦ expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η' y)
        (expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y • finStatLinear T' y) η := by
      simpa only [expFamilyIntegrand_apply, one_mul] using hlin.exp
    convert hexp.const_mul (g y) using 1
    ext v
    simp only [F', smul_apply, smul_eq_mul]; ring
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds η₀ hδ)
    hF_meas (integrable_mul_poly_exp hT hg hCg hg_bd hη₀) hF'_meas h_bound h_bound_int h_diff
  rwa [hint_eq] at hres

private lemma contDiffOn_one_integral_mul_exp_inner {ν : Measure 𝓨}
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) {g : 𝓨 → ℝ} (hg : Measurable g)
    {m : ℕ} {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg_bd : ∀ y, |g y| ≤ Cg * (1 + ∑ k : Fin (Fintype.card ι), |expFamFinStat T y k| ^ m)) :
    ContDiffOn ℝ 1 (fun θ ↦ ∫ y, Real.exp ⟪θ, T y⟫_ℝ * g y ∂ν)
      (interior (expFamNatDomain ν T)) := by
  let q := Fintype.card ι
  let T' := expFamFinStat T
  have hT' := measurable_expFamFinStat hT
  let Ω := (expFamCoordEquiv ι) '' interior (expFamNatDomain ν T)
  have hΩ_open : IsOpen Ω := isOpen_coordImage_interior ν T
  let I_g : (Fin q → ℝ) → ℝ :=
    fun η ↦ ∫ y, g y * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y ∂ν
  have hI_diff : ContDiffOn ℝ 1 I_g Ω := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ_open]
    refine ⟨fun η hη ↦ (hasFDerivAt_integral_mul_poly_exp hT hg hCg hg_bd
        hη).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    have hf_eq : Set.EqOn (fderiv ℝ I_g) (fun η ↦ ∑ j : Fin q,
        (∫ y, (g y * T' y j) * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y ∂ν) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j) Ω :=
      fun η hη ↦ (hasFDerivAt_integral_mul_poly_exp hT hg hCg hg_bd hη).fderiv
    refine ContinuousOn.congr ?_ hf_eq
    have hterm : ∀ j : Fin q, ContinuousOn
        (fun η ↦ (∫ y, (g y * T' y j) * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y ∂ν) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j) Ω := fun j ↦ by
      have hc : ContinuousOn
          (fun η ↦ ∫ y, (g y * T' y j) * expFamilyIntegrand (fun _ ↦ (1 : ℝ)) T' η y ∂ν) Ω :=
        fun η hη ↦
          (hasFDerivAt_integral_mul_poly_exp hT (hg.mul ((measurable_pi_apply j).comp hT'))
            (mul_nonneg hCg (by positivity)) (abs_mul_coord_le T' hCg hg_bd j)
            hη).continuousAt.continuousWithinAt
      exact hc.smul continuousOn_const
    induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousOn_const
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hterm j).add ih
  have hcomp : ContDiffOn ℝ 1 (I_g ∘ expFamCoordEquiv ι) (interior (expFamNatDomain ν T)) :=
    hI_diff.comp (expFamCoordEquiv ι).toContinuousLinearMap.contDiff.contDiffOn
      fun θ hθ ↦ Set.mem_image_of_mem _ hθ
  refine hcomp.congr fun θ _ ↦ ?_
  dsimp only [Function.comp_def, I_g]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [expFamilyIntegrand_eq_exp_inner, mul_comm]

/-- `C¹` smoothness of `expFamMean ν T` on `interior (expFamNatDomain ν T)`. -/
theorem contDiffOn_expFamMean {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) :
    ContDiffOn ℝ 1 (expFamMean ν T) (interior (expFamNatDomain ν T)) := by
  have hZ : ContDiffOn ℝ 1 (fun θ ↦ ∫ y, Real.exp ⟪θ, T y⟫_ℝ ∂ν)
      (interior (expFamNatDomain ν T)) := by
    simpa only [mul_one] using contDiffOn_one_integral_mul_exp_inner (ν := ν) hT
      (g := fun _ ↦ (1 : ℝ)) measurable_const (m := 0) (Cg := 1) zero_le_one
      (fun _ ↦ by simp)
  have hcoord : ∀ i : ι, ContDiffOn ℝ 1 (fun θ ↦ expFamMean ν T θ i)
      (interior (expFamNatDomain ν T)) := fun i ↦ by
    have hMi : ContDiffOn ℝ 1 (fun θ ↦ ∫ y, Real.exp ⟪θ, T y⟫_ℝ * T y i ∂ν)
        (interior (expFamNatDomain ν T)) := by
      refine contDiffOn_one_integral_mul_exp_inner (ν := ν) hT
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hT) (m := 1) (Cg := 1)
        zero_le_one fun y ↦ ?_
      rw [one_mul]
      have hi : |T y i| = |expFamFinStat T y (Fintype.equivFin ι i)| ^ 1 := by
        simp [expFamFinStat_apply]
      rw [hi]
      exact le_add_of_nonneg_of_le zero_le_one
        (Finset.single_le_sum (f := fun k : Fin (Fintype.card ι) ↦ |expFamFinStat T y k| ^ 1)
          (fun k _ ↦ pow_nonneg (abs_nonneg _) 1) (Finset.mem_univ (Fintype.equivFin ι i)))
    refine ((hZ.inv fun θ hθ ↦ (integral_exp_inner_pos (interior_subset hθ)).ne').mul
      hMi).congr fun θ hθ ↦ ?_
    dsimp only [Pi.inv_apply]
    rw [expFamMean_apply, integral_expFamMeasure_real hT, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [expFamDensity_eq_norm_mul_exp (interior_subset hθ), expFamNorm_def, mul_assoc]
  have hpi : ContDiffOn ℝ 1
      (fun θ (j : Fin (Fintype.card ι)) ↦ expFamMean ν T θ ((Fintype.equivFin ι).symm j))
      (interior (expFamNatDomain ν T)) :=
    contDiffOn_pi.mpr fun j ↦ hcoord ((Fintype.equivFin ι).symm j)
  have hres := (expFamCoordEquiv ι).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hpi
  refine hres.congr fun θ _ ↦ ?_
  ext a
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, expFamCoordEquiv_symm_apply,
    Equiv.symm_apply_apply]

/-- Continuity of `expFamMean ν T` on `interior (expFamNatDomain ν T)`. -/
theorem continuousOn_expFamMean {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) :
    ContinuousOn (expFamMean ν T) (interior (expFamNatDomain ν T)) :=
  (contDiffOn_expFamMean hT).continuousOn

/-- `C¹` smoothness of each entry `θ ↦ expFamCovMatrix ν T θ i j` on
`interior (expFamNatDomain ν T)`. -/
theorem contDiffOn_expFamCovMatrix_apply {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (i j : ι) :
    ContDiffOn ℝ 1 (fun θ ↦ expFamCovMatrix ν T θ i j) (interior (expFamNatDomain ν T)) := by
  have hZ : ContDiffOn ℝ 1 (fun θ ↦ ∫ y, Real.exp ⟪θ, T y⟫_ℝ ∂ν)
      (interior (expFamNatDomain ν T)) := by
    simpa only [mul_one] using contDiffOn_one_integral_mul_exp_inner (ν := ν) hT
      (g := fun _ ↦ (1 : ℝ)) measurable_const (m := 0) (Cg := 1) zero_le_one
      (fun _ ↦ by simp)
  have hg_meas : Measurable (fun y ↦ T y i * T y j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hT).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hT)
  have hg_bd (y : 𝓨) :
      |T y i * T y j| ≤
        (2 : ℝ) * (1 + ∑ k : Fin (Fintype.card ι), |expFamFinStat T y k| ^ 2) := by
    have h1 : |T y i * T y j| ≤ |T y i| ^ 2 + |T y j| ^ 2 := by
      rw [abs_mul]
      rcases le_total |T y i| |T y j| with h | h <;>
        nlinarith [sq_nonneg |T y i|, sq_nonneg |T y j|]
    have hi : |T y i| ^ 2 ≤ ∑ k : Fin (Fintype.card ι), |expFamFinStat T y k| ^ 2 := by
      simpa [expFamFinStat_apply] using Finset.single_le_sum
        (fun k _ ↦ pow_nonneg (abs_nonneg (expFamFinStat T y k)) 2)
        (Finset.mem_univ (Fintype.equivFin ι i))
    have hj : |T y j| ^ 2 ≤ ∑ k : Fin (Fintype.card ι), |expFamFinStat T y k| ^ 2 := by
      simpa [expFamFinStat_apply] using Finset.single_le_sum
        (fun k _ ↦ pow_nonneg (abs_nonneg (expFamFinStat T y k)) 2)
        (Finset.mem_univ (Fintype.equivFin ι j))
    linarith
  have hM2 := contDiffOn_one_integral_mul_exp_inner (ν := ν) hT hg_meas (m := 2) (Cg := 2)
    zero_le_two hg_bd
  have hprod := (hZ.inv fun θ hθ ↦ (integral_exp_inner_pos (interior_subset hθ)).ne').mul hM2
  have hmean_i : ContDiffOn ℝ 1 (fun θ ↦ expFamMean ν T θ i) (interior (expFamNatDomain ν T)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (contDiffOn_expFamMean hT)
  have hmean_j : ContDiffOn ℝ 1 (fun θ ↦ expFamMean ν T θ j) (interior (expFamNatDomain ν T)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn (contDiffOn_expFamMean hT)
  refine (hprod.sub (hmean_i.mul hmean_j)).congr fun θ hθ ↦ ?_
  simp only [Pi.inv_apply]
  exact expFamCovMatrix_apply_eq hT hθ i j

/-- Continuity of `expFamCovMatrix ν T` on `interior (expFamNatDomain ν T)`. -/
theorem continuousOn_expFamCovMatrix {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) :
    ContinuousOn (expFamCovMatrix ν T) (interior (expFamNatDomain ν T)) :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (contDiffOn_expFamCovMatrix_apply hT i j).continuousOn

/-- Continuity of `θ ↦ gradient (fun θ' ↦ expFamCovMatrix ν T θ' i j) θ` on
`interior (expFamNatDomain ν T)`. -/
theorem continuousOn_gradient_expFamCovMatrix_apply {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (i j : ι) :
    ContinuousOn (fun θ ↦ gradient (fun θ' ↦ expFamCovMatrix ν T θ' i j) θ)
      (interior (expFamNatDomain ν T)) := by
  have h1 := contDiffOn_expFamCovMatrix_apply (ν := ν) hT i j
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior] at h1
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp_continuousOn
    (contDiffOn_zero.mp h1.2.2)

end CovarianceSmoothness

end Papers.arxiv_2507_17697
