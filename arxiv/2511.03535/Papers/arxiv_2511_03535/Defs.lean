module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Asymptotics of the maximum
   likelihood estimator of the location parameter of Pearson Type VII distribution",
   arXiv:2511.03535, https://arxiv.org/abs/2511.03535v2, DOI:
   https://doi.org/10.1007/s13171-026-00438-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PearsonVII
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Core Definitions and Analytic Preliminaries for the Pearson Type VII Location MLE

Formalizes the location maximum likelihood estimator, empirical and population negative
log-likelihoods, Fréchet mean sets, score kernel and its derivatives, asymptotic constants,
location-shift equivariance, measurable MLE existence, non-vacuity of the i.i.d. Pearson Type VII
model, and core Lipschitz, derivative, symmetry, and exact expectation identities.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2511_03535

/-! ### 1. Empirical and Expected Loss, Fréchet Mean Set, Score Kernel, and Constants -/

section CoreDefs

variable {Ω : Type*}

/-- Empirical negative log-likelihood on a finite sample vector `x : Fin n → ℝ`. -/
def sampleNegLogLik {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + (x i - t) ^ 2)
theorem sampleNegLogLik_def {n : ℕ} (x : Fin n → ℝ) :
    sampleNegLogLik x = fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + (x i - t) ^ 2) := by rfl
@[simp] theorem sampleNegLogLik_apply {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    sampleNegLogLik x t = (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + (x i - t) ^ 2) := by rfl

/-- Empirical negative log-likelihood `L_n(t)(ω)` for a random sample sequence `X`. -/
def empNegLogLik (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (1 + (X i ω - t) ^ 2)
theorem empNegLogLik_def (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) :
    empNegLogLik X n t = fun ω ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (1 + (X i ω - t) ^ 2) := by rfl
@[simp] theorem empNegLogLik_apply (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    empNegLogLik X n t ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (1 + (X i ω - t) ^ 2) := by rfl

/-- Expected loss function `F_m(t) = ∫ log(1 + (x - t)^2) dν_m(x)`. -/
def expectedLoss (m t : ℝ) : ℝ :=
  ∫ x, Real.log (1 + (x - t) ^ 2) ∂pearsonVIIMeasure m 0 1
theorem expectedLoss_def (m : ℝ) :
    expectedLoss m = fun t ↦ ∫ x, Real.log (1 + (x - t) ^ 2) ∂pearsonVIIMeasure m 0 1 := by rfl
@[simp] theorem expectedLoss_apply (m t : ℝ) :
    expectedLoss m t = ∫ x, Real.log (1 + (x - t) ^ 2) ∂pearsonVIIMeasure m 0 1 := by rfl

/-- Exponentiated expected loss `exp(F_m(t))`. -/
def expExpectedLoss (m t : ℝ) : ℝ := Real.exp (expectedLoss m t)
theorem expExpectedLoss_def (m : ℝ) :
    expExpectedLoss m = fun t ↦ Real.exp (expectedLoss m t) := by rfl
theorem expExpectedLoss_apply (m t : ℝ) :
    expExpectedLoss m t = Real.exp (expectedLoss m t) := by rfl

/-- Fréchet mean (global minimizer) set of a real-valued function `f`. -/
def frechetMeanSet (f : ℝ → ℝ) : Set ℝ := {t : ℝ | ∀ s : ℝ, f t ≤ f s}
theorem frechetMeanSet_def (f : ℝ → ℝ) :
    frechetMeanSet f = {t : ℝ | ∀ s : ℝ, f t ≤ f s} := by rfl
@[simp] theorem mem_frechetMeanSet_iff {f : ℝ → ℝ} {t : ℝ} :
    t ∈ frechetMeanSet f ↔ ∀ s : ℝ, f t ≤ f s := by rfl

/-- Score kernel `D(x, t) = (x - t) / (1 + (x - t)^2)`. -/
def scoreKernel (x t : ℝ) : ℝ := (x - t) / (1 + (x - t) ^ 2)
theorem scoreKernel_def (x : ℝ) :
    scoreKernel x = fun t ↦ (x - t) / (1 + (x - t) ^ 2) := by rfl
@[simp] theorem scoreKernel_apply (x t : ℝ) :
    scoreKernel x t = (x - t) / (1 + (x - t) ^ 2) := by rfl

/-- First derivative of `scoreKernel` in `t`: `((x - t)^2 - 1) / (1 + (x - t)^2)^2`. -/
def scoreKernelDeriv (x t : ℝ) : ℝ := ((x - t) ^ 2 - 1) / (1 + (x - t) ^ 2) ^ 2
theorem scoreKernelDeriv_def (x : ℝ) :
    scoreKernelDeriv x = fun t ↦ ((x - t) ^ 2 - 1) / (1 + (x - t) ^ 2) ^ 2 := by rfl
@[simp] theorem scoreKernelDeriv_apply (x t : ℝ) :
    scoreKernelDeriv x t = ((x - t) ^ 2 - 1) / (1 + (x - t) ^ 2) ^ 2 := by rfl

/-- Second derivative of `scoreKernel` in `t`: `2(x - t)((x - t)^2 - 3) / (1 + (x - t)^2)^3`. -/
def scoreKernelDeriv2 (x t : ℝ) : ℝ :=
  2 * (x - t) * ((x - t) ^ 2 - 3) / (1 + (x - t) ^ 2) ^ 3
theorem scoreKernelDeriv2_def (x : ℝ) :
    scoreKernelDeriv2 x = fun t ↦
      2 * (x - t) * ((x - t) ^ 2 - 3) / (1 + (x - t) ^ 2) ^ 3 := by rfl
@[simp] theorem scoreKernelDeriv2_apply (x t : ℝ) :
    scoreKernelDeriv2 x t = 2 * (x - t) * ((x - t) ^ 2 - 3) / (1 + (x - t) ^ 2) ^ 3 := by rfl

/-- Empirical score function `D_n(t)(ω)`. -/
def empScore (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, scoreKernel (X i ω) t
theorem empScore_def (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) :
    empScore X n t = fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, scoreKernel (X i ω) t := by rfl
theorem empScore_apply (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    empScore X n t ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, scoreKernel (X i ω) t := by rfl

/-- Derivative of the empirical score function `D_n'(t)(ω)`. -/
def empScoreDeriv (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, scoreKernelDeriv (X i ω) t
theorem empScoreDeriv_def (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) :
    empScoreDeriv X n t = fun ω ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, scoreKernelDeriv (X i ω) t := by rfl
theorem empScoreDeriv_apply (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    empScoreDeriv X n t ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, scoreKernelDeriv (X i ω) t := by rfl

/-- Expected score `G_m(t) = ∫ D(x, t) dν_m(x)`. -/
def expectedScore (m t : ℝ) : ℝ := ∫ x, scoreKernel x t ∂pearsonVIIMeasure m 0 1
theorem expectedScore_def (m : ℝ) :
    expectedScore m = fun t ↦ ∫ x, scoreKernel x t ∂pearsonVIIMeasure m 0 1 := by rfl
theorem expectedScore_apply (m t : ℝ) :
    expectedScore m t = ∫ x, scoreKernel x t ∂pearsonVIIMeasure m 0 1 := by rfl

/-- Derivative of expected score `G_m'(t) = ∫ ∂_t D(x, t) dν_m(x)`. -/
def expectedScoreDeriv (m t : ℝ) : ℝ := ∫ x, scoreKernelDeriv x t ∂pearsonVIIMeasure m 0 1
theorem expectedScoreDeriv_def (m : ℝ) :
    expectedScoreDeriv m = fun t ↦ ∫ x, scoreKernelDeriv x t ∂pearsonVIIMeasure m 0 1 := by rfl
theorem expectedScoreDeriv_apply (m t : ℝ) :
    expectedScoreDeriv m t = ∫ x, scoreKernelDeriv x t ∂pearsonVIIMeasure m 0 1 := by rfl

/-- Variance of the score kernel `H_m(t) = E[D(X, t)^2] - G_m(t)^2`. -/
def scoreVariance (m t : ℝ) : ℝ :=
  (∫ x, scoreKernel x t ^ 2 ∂pearsonVIIMeasure m 0 1) - expectedScore m t ^ 2
theorem scoreVariance_def (m : ℝ) :
    scoreVariance m = fun t ↦
      (∫ x, scoreKernel x t ^ 2 ∂pearsonVIIMeasure m 0 1) - expectedScore m t ^ 2 := by rfl
theorem scoreVariance_apply (m t : ℝ) :
    scoreVariance m t =
      (∫ x, scoreKernel x t ^ 2 ∂pearsonVIIMeasure m 0 1) - expectedScore m t ^ 2 := by rfl

/-- Fisher information `I_m = m(2m - 1) / (m + 1)` for a single observation. -/
def fisherInfo (m : ℝ) : ℝ := m * (2 * m - 1) / (m + 1)
theorem fisherInfo_def : fisherInfo = fun m ↦ m * (2 * m - 1) / (m + 1) := by rfl
@[simp] theorem fisherInfo_apply (m : ℝ) : fisherInfo m = m * (2 * m - 1) / (m + 1) := by rfl

/-- Asymptotic variance `(m + 1) / (m(2m - 1)) = I_m⁻¹` of `√n (θhat_n - θ)`. -/
def asympVar (m : ℝ) : ℝ := (m + 1) / (m * (2 * m - 1))
theorem asympVar_def : asympVar = fun m ↦ (m + 1) / (m * (2 * m - 1)) := by rfl
@[simp] theorem asympVar_apply (m : ℝ) : asympVar m = (m + 1) / (m * (2 * m - 1)) := by rfl

/-- Exponential moment parameter `λ_m = (m - 1/2) / 2`. -/
def lambdaM (m : ℝ) : ℝ := (m - 1 / 2) / 2
theorem lambdaM_def : lambdaM = fun m ↦ (m - 1 / 2) / 2 := by rfl
@[simp] theorem lambdaM_apply (m : ℝ) : lambdaM m = (m - 1 / 2) / 2 := by rfl

/-- Gap parameter `δ_m(r) = (F_m(r) - F_m(0)) / 4`. -/
def deltaM (m r : ℝ) : ℝ := (expectedLoss m r - expectedLoss m 0) / 4
theorem deltaM_def (m : ℝ) :
    deltaM m = fun r ↦ (expectedLoss m r - expectedLoss m 0) / 4 := by rfl
theorem deltaM_apply (m r : ℝ) :
    deltaM m r = (expectedLoss m r - expectedLoss m 0) / 4 := by rfl

/-- Threshold parameter `λ_m(r) = min(λ_m, δ_m(r)) / 2`. -/
def lambdaMOfR (m r : ℝ) : ℝ := min (lambdaM m) (deltaM m r) / 2
theorem lambdaMOfR_def (m : ℝ) :
    lambdaMOfR m = fun r ↦ min (lambdaM m) (deltaM m r) / 2 := by rfl
theorem lambdaMOfR_apply (m r : ℝ) :
    lambdaMOfR m r = min (lambdaM m) (deltaM m r) / 2 := by rfl

/-- Integrability exponent parameter `λ_m' = min(1, (2m - 1) / 4)`. -/
def lambdaMPrime (m : ℝ) : ℝ := min 1 ((2 * m - 1) / 4)
theorem lambdaMPrime_def : lambdaMPrime = fun m ↦ min 1 ((2 * m - 1) / 4) := by rfl
@[simp] theorem lambdaMPrime_apply (m : ℝ) :
    lambdaMPrime m = min 1 ((2 * m - 1) / 4) := by rfl

/-- Tail decay exponent `c_m' = λ_m' - (λ_m')^2 / 4`. -/
def cMPrime (m : ℝ) : ℝ := lambdaMPrime m - lambdaMPrime m ^ 2 / 4
theorem cMPrime_def : cMPrime = fun m ↦ lambdaMPrime m - lambdaMPrime m ^ 2 / 4 := by rfl
theorem cMPrime_apply (m : ℝ) : cMPrime m = lambdaMPrime m - lambdaMPrime m ^ 2 / 4 := by rfl

end CoreDefs

/-! ### 2. Location MLE, Equivariance, Measurable Selection, and Non-Vacuity -/

section LocationMLE

variable {Ω : Type*}

/-- A measurable function `θhat : (Fin n → ℝ) → ℝ` is a location MLE for `PVII_m(·, 1)` if it
maximizes the sample likelihood `t ↦ ∏ i, f_m(x_i - t)` for every sample `x`. -/
def IsLocationMLE (m : ℝ) (n : ℕ) (θhat : (Fin n → ℝ) → ℝ) : Prop :=
  Measurable θhat ∧
    ∀ x : Fin n → ℝ, ∀ t : ℝ,
      ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - t) ≤
        ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - θhat x)

theorem isLocationMLE_iff {m : ℝ} {n : ℕ} {θhat : (Fin n → ℝ) → ℝ} :
    IsLocationMLE m n θhat ↔
      Measurable θhat ∧
        ∀ x : Fin n → ℝ, ∀ t : ℝ,
          ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - t) ≤
            ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - θhat x) := by rfl

theorem IsLocationMLE.measurable {m : ℝ} {n : ℕ} {θhat : (Fin n → ℝ) → ℝ}
    (h : IsLocationMLE m n θhat) : Measurable θhat := h.1

theorem IsLocationMLE.max_likelihood {m : ℝ} {n : ℕ} {θhat : (Fin n → ℝ) → ℝ}
    (h : IsLocationMLE m n θhat) (x : Fin n → ℝ) (t : ℝ) :
    ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - t) ≤
      ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - θhat x) := h.2 x t

/-- Evaluation of a family of estimators `θhat` on the first `n` observations of `X`. -/
def mleEval (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  θhat n (fun i : Fin n ↦ X i ω)
theorem mleEval_def (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) :
    mleEval θhat X n = fun ω ↦ θhat n (fun i : Fin n ↦ X i ω) := by rfl
@[simp] theorem mleEval_apply (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : mleEval θhat X n ω = θhat n (fun i : Fin n ↦ X i ω) := by rfl

theorem measurable_mleEval [MeasurableSpace Ω] {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hθ : Measurable (θhat n)) (hX : ∀ i, Measurable (X i)) :
    Measurable (mleEval θhat X n) := by
  rw [mleEval_def]
  exact hθ.comp (Measurable.of_eval fun i : Fin n ↦ hX i)

/-- A family of estimators `θhat n` is a location MLE family if each `θhat n` (`n ≥ 1`) is a
location MLE. -/
def IsLocationMLEFamily (m : ℝ) (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsLocationMLE m n (θhat n)
theorem isLocationMLEFamily_iff {m : ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} :
    IsLocationMLEFamily m θhat ↔ ∀ n : ℕ, 1 ≤ n → IsLocationMLE m n (θhat n) := by rfl

/-- Location-shifted estimator family used to reduce arbitrary `θ : ℝ` to `θ = 0`. -/
def shiftEstimator (θ : ℝ) (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  θhat n (fun i ↦ x i + θ) - θ
theorem shiftEstimator_def (θ : ℝ) (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (n : ℕ) :
    shiftEstimator θ θhat n = fun x ↦ θhat n (fun i ↦ x i + θ) - θ := by rfl
@[simp] theorem shiftEstimator_apply (θ : ℝ) (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (n : ℕ) (x : Fin n → ℝ) : shiftEstimator θ θhat n x = θhat n (fun i ↦ x i + θ) - θ := by rfl

theorem isLocationMLE_shift {m θ : ℝ} {n : ℕ} {θhat : (Fin n → ℝ) → ℝ}
    (h : IsLocationMLE m n θhat) :
    IsLocationMLE m n (fun x ↦ θhat (fun i ↦ x i + θ) - θ) := by
  rw [isLocationMLE_iff]
  have hshift : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ x i + θ) :=
    Measurable.of_eval fun i ↦
      (measurable_pi_apply i : Measurable fun x : Fin n → ℝ ↦ x i).add_const θ
  refine ⟨(h.measurable.comp hshift).sub_const θ, fun x t ↦ ?_⟩
  have hmax := h.max_likelihood (fun i ↦ x i + θ) (t + θ)
  have hL : ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - t) =
      ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i + θ - (t + θ)) :=
    Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  have hR : ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i + θ - θhat (fun i ↦ x i + θ)) =
      ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - (θhat (fun i ↦ x i + θ) - θ)) :=
    Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  rw [hL, ← hR]; exact hmax

theorem isLocationMLEFamily_shift {m θ : ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (h : IsLocationMLEFamily m θhat) :
    IsLocationMLEFamily m (shiftEstimator θ θhat) := fun n hn ↦ by
  rw [shiftEstimator_def]; exact isLocationMLE_shift (h n hn)

theorem mleEval_shiftEstimator (θ : ℝ) (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mleEval (shiftEstimator θ θhat) (fun i ω ↦ X i ω - θ) n ω = mleEval θhat X n ω - θ := by
  simp only [mleEval_apply, shiftEstimator_apply, sub_add_cancel]

/-- Subtracting `θ` maps `PVII_m(θ, 1)` to `PVII_m(0, 1)`. -/
theorem hasLaw_sub_of_pearsonVIIMeasure [MeasurableSpace Ω] {P : Measure Ω} {m θ : ℝ}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) (i : ℕ) :
    P.map (fun ω ↦ X i ω - θ) = pearsonVIIMeasure m 0 1 := by
  have hcomp : P.map (fun ω ↦ X i ω - θ) = (P.map (X i)).map (fun x ↦ x - θ) :=
    (Measure.map_map (measurable_id.sub_const θ) (hX i)).symm
  rw [hcomp, hlaw i, pearsonVIIMeasure_map_sub, sub_self]

/-- Subtracting a constant preserves mutual independence. -/
theorem iIndepFun_sub_const [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hInd : iIndepFun X P) (θ : ℝ) : iIndepFun (fun i ω ↦ X i ω - θ) P :=
  hInd.comp (fun _ x ↦ x - θ) (fun _ ↦ measurable_id.sub_const θ)

/-- Random variables with a common pushforward law are identically distributed. -/
theorem identDistrib_of_map_eq [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = μ) (i j : ℕ) :
    IdentDistrib (X i) (X j) P P :=
  ⟨(hX i).aemeasurable, (hX j).aemeasurable, (hlaw i).trans (hlaw j).symm⟩

private lemma prod_pearsonVIIPDFReal_le_iff {m : ℝ} (hm : 1 / 2 < m) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℝ) (t s : ℝ) :
    ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - s) ≤
      ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - t) ↔
      sampleNegLogLik x t ≤ sampleNegLogLik x s := by
  have hpos : ∀ r : ℝ, 0 < ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - r) := fun r ↦
    Finset.prod_pos fun i _ ↦ pearsonVIIPDFReal_pos hm zero_lt_one _
  have hlog : ∀ r : ℝ, Real.log (∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - r)) =
      (n : ℝ) * Real.log (pearsonVIIConst m) - (m * (n : ℝ)) * sampleNegLogLik x r := fun r ↦ by
    rw [Real.log_prod fun i _ ↦ (pearsonVIIPDFReal_pos hm zero_lt_one _).ne']
    have hterm : ∀ i : Fin n, Real.log (pearsonVIIPDFReal m 0 1 (x i - r)) =
        Real.log (pearsonVIIConst m) - m * Real.log (1 + (x i - r) ^ 2) := fun i ↦ by
      rw [pearsonVIIPDFReal_of_pos hm zero_lt_one, sub_zero, div_one, div_one,
        Real.log_mul (pearsonVIIConst_pos hm).ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
        Real.log_rpow (by positivity)]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, sampleNegLogLik_apply]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  rw [← Real.log_le_log_iff (hpos s) (hpos t), hlog s, hlog t]
  have hmn : 0 < m * (n : ℝ) := mul_pos (by linarith) (Nat.cast_pos.mpr (by omega))
  constructor <;> intro h <;> nlinarith

private lemma sampleNegLogLik_eq_empNegLogLik (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    sampleNegLogLik (fun i : Fin n ↦ X i ω) t = empNegLogLik X n t ω := by
  rw [sampleNegLogLik_apply, empNegLogLik_apply,
    Fin.sum_univ_eq_sum_range (fun i ↦ Real.log (1 + (X i ω - t) ^ 2)) n]

private lemma continuous_sampleNegLogLik_uncurry (n : ℕ) :
    Continuous (fun p : (Fin n → ℝ) × ℝ ↦ sampleNegLogLik p.1 p.2) := by
  simp_rw [sampleNegLogLik_apply]
  refine continuous_const.mul ?_
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (Continuous.log (by fun_prop) fun p ↦
      (by positivity : (0 : ℝ) < 1 + (p.1 a - p.2) ^ 2).ne').add ih

private lemma abs_le_of_sampleNegLogLik_le {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) {B t : ℝ}
    (h : sampleNegLogLik x t ≤ B) :
    |t| ≤ |x ⟨0, hn⟩| + Real.sqrt (Real.exp ((n : ℝ) * B)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsum : Real.log (1 + (x ⟨0, hn⟩ - t) ^ 2) ≤
      ∑ i : Fin n, Real.log (1 + (x i - t) ^ 2) :=
    Finset.single_le_sum (f := fun i : Fin n ↦ Real.log (1 + (x i - t) ^ 2))
      (fun i _ ↦ Real.log_nonneg (by nlinarith [sq_nonneg (x i - t)]))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have hle : Real.log (1 + (x ⟨0, hn⟩ - t) ^ 2) ≤ (n : ℝ) * B := by
    rw [sampleNegLogLik_apply] at h
    have hmul := mul_le_mul_of_nonneg_left h hn0.le
    rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at hmul
    linarith
  have hexp : 1 + (x ⟨0, hn⟩ - t) ^ 2 ≤ Real.exp ((n : ℝ) * B) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 + (x ⟨0, hn⟩ - t) ^ 2)]
    exact Real.exp_le_exp.mpr hle
  have hsq : |x ⟨0, hn⟩ - t| ≤ Real.sqrt (Real.exp ((n : ℝ) * B)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have htri : |t| ≤ |x ⟨0, hn⟩| + |x ⟨0, hn⟩ - t| := by
    simpa [sub_sub_cancel] using abs_sub (x ⟨0, hn⟩) (x ⟨0, hn⟩ - t)
  linarith

private lemma frechetMeanSet_sampleNegLogLik_props {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    (frechetMeanSet (sampleNegLogLik x)).Nonempty ∧
      IsClosed (frechetMeanSet (sampleNegLogLik x)) ∧
      BddBelow (frechetMeanSet (sampleNegLogLik x)) := by
  have hcont : Continuous (sampleNegLogLik x) :=
    (continuous_sampleNegLogLik_uncurry n).comp (continuous_const.prodMk continuous_id)
  let R : ℝ := |x ⟨0, hn⟩| + Real.sqrt (Real.exp ((n : ℝ) * sampleNegLogLik x 0))
  have hR : 0 ≤ R := by positivity
  have hsub : frechetMeanSet (sampleNegLogLik x) ⊆ Icc (-R) R := fun t ht ↦
    abs_le.mp (abs_le_of_sampleNegLogLik_le hn x (ht 0))
  have hne : (frechetMeanSet (sampleNegLogLik x)).Nonempty := by
    obtain ⟨t₀, _, hmin⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
      ⟨0, by constructor <;> linarith⟩ hcont.continuousOn
    refine ⟨t₀, fun s ↦ ?_⟩
    by_cases hs : s ∈ Icc (-R) R
    · exact hmin hs
    · have hlt : sampleNegLogLik x 0 < sampleNegLogLik x s := by
        by_contra hnot
        exact hs (abs_le.mp (abs_le_of_sampleNegLogLik_le hn x (not_lt.mp hnot)))
      exact (hmin ⟨by linarith, by linarith⟩).trans hlt.le
  have hcl : IsClosed (frechetMeanSet (sampleNegLogLik x)) := by
    have : frechetMeanSet (sampleNegLogLik x) =
        ⋂ s : ℝ, {t : ℝ | sampleNegLogLik x t ≤ sampleNegLogLik x s} := by
      ext t; simp [frechetMeanSet_def]
    rw [this]; exact isClosed_iInter fun s ↦ isClosed_le hcont continuous_const
  exact ⟨hne, hcl, bddBelow_Icc.mono hsub⟩

private def minLocationMLE (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  sInf (frechetMeanSet (sampleNegLogLik x))

private lemma minLocationMLE_mem {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    minLocationMLE n x ∈ frechetMeanSet (sampleNegLogLik x) := by
  obtain ⟨hne, hcl, hbdd⟩ := frechetMeanSet_sampleNegLogLik_props hn x
  exact hcl.csInf_mem hne hbdd

private lemma minLocationMLE_le_iff {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) (a : ℝ) :
    minLocationMLE n y ≤ a ↔ ∃ t ∈ frechetMeanSet (sampleNegLogLik y), t ≤ a :=
  ⟨fun hle ↦ ⟨minLocationMLE n y, minLocationMLE_mem hn y, hle⟩,
    fun ⟨_, ht, hta⟩ ↦ (csInf_le (frechetMeanSet_sampleNegLogLik_props hn y).2.2 ht).trans hta⟩

private def sampleRadius {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) : ℝ :=
  |y ⟨0, hn⟩| + Real.sqrt (Real.exp ((n : ℝ) * sampleNegLogLik y 0))

private lemma continuous_sampleRadius {n : ℕ} (hn : 1 ≤ n) :
    Continuous (sampleRadius hn) := by
  unfold sampleRadius
  have h0 : Continuous (fun y : Fin n → ℝ ↦ sampleNegLogLik y 0) :=
    (continuous_sampleNegLogLik_uncurry n).comp (continuous_id.prodMk continuous_const)
  exact ((continuous_apply ⟨0, hn⟩).abs).add
    (Real.continuous_sqrt.comp (Real.continuous_exp.comp (continuous_const.mul h0)))

private lemma tendsto_sampleNegLogLik {n : ℕ} {m : Filter (Fin n → ℝ)} {x : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} {t₀ : ℝ}
    (hm_x : Tendsto (fun y : Fin n → ℝ ↦ y) m (𝓝 x))
    (hm_f : Tendsto f m (𝓝 t₀)) :
    Tendsto (fun y ↦ sampleNegLogLik y (f y)) m (𝓝 (sampleNegLogLik x t₀)) := by
  simp_rw [sampleNegLogLik_apply]
  refine tendsto_const_nhds.mul ?_
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hcoord : Tendsto (fun y : Fin n → ℝ ↦ y i) m (𝓝 (x i)) :=
      ((continuous_apply i).tendsto x).comp hm_x
    exact ((((hcoord.sub hm_f).pow 2).const_add 1).log
      (by positivity : (1 : ℝ) + (x i - t₀) ^ 2 ≠ 0)).add ih

private lemma minLocationMLE_le_of_tendsto_filter {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    {m : Filter (Fin n → ℝ)} [m.NeBot] {x : Fin n → ℝ} {t₀ : ℝ}
    (hm_x : Tendsto (fun y : Fin n → ℝ ↦ y) m (𝓝 x))
    (hm_t : Tendsto (minLocationMLE n) m (𝓝 t₀))
    (hm_le : ∀ᶠ y in m, minLocationMLE n y ≤ a) :
    minLocationMLE n x ≤ a := by
  refine (minLocationMLE_le_iff hn x a).mpr ⟨t₀, fun s ↦ ?_, le_of_tendsto hm_t hm_le⟩
  exact le_of_tendsto_of_tendsto (tendsto_sampleNegLogLik hm_x hm_t)
    (tendsto_sampleNegLogLik hm_x tendsto_const_nhds)
    (Eventually.of_forall fun y ↦ minLocationMLE_mem hn y s)

private lemma isClosed_minLocationMLE_preimage_Iic {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    IsClosed (minLocationMLE n ⁻¹' Iic a) := by
  rw [isClosed_iff_clusterPt]
  intro x hx
  set B : ℝ := sampleRadius hn x + 1
  have hU : {y : Fin n → ℝ | sampleRadius hn y < B} ∈ 𝓝 x :=
    ((continuous_sampleRadius hn).tendsto x).eventually (gt_mem_nhds (lt_add_one _))
  let l : Filter (Fin n → ℝ) := 𝓝 x ⊓ 𝓟 (minLocationMLE n ⁻¹' Iic a)
  have hl_ne : l.NeBot := hx
  have hl_mem : ∀ᶠ y in l, minLocationMLE n y ∈ Icc (-B) B := by
    filter_upwards [Filter.mem_inf_of_left hU] with y hy
    have hbd : |minLocationMLE n y| ≤ sampleRadius hn y :=
      abs_le_of_sampleNegLogLik_le hn y (minLocationMLE_mem hn y 0)
    exact abs_le.mp (hbd.trans (le_of_lt hy))
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_mapClusterPt
    (Filter.tendsto_principal.mpr hl_mem)
  let m : Filter (Fin n → ℝ) := l ⊓ Filter.comap (minLocationMLE n) (𝓝 t₀)
  have hm_ne : m.NeBot := by
    rw [MapClusterPt, ClusterPt, ← Filter.push_pull'] at ht₀
    have hmap : (Filter.map (minLocationMLE n) m).NeBot := by
      simpa [m, inf_comm] using ht₀
    exact Filter.NeBot.of_map hmap
  exact @minLocationMLE_le_of_tendsto_filter n hn a m hm_ne x t₀
    (inf_le_left.trans inf_le_left)
    (Filter.tendsto_comap.mono_left inf_le_right)
    (Filter.mem_inf_of_left (Filter.mem_inf_of_right (Filter.mem_principal_self _)))

/-- Existence of a measurable location MLE for every `m > 1 / 2` and sample size `n ≥ 1`. -/
theorem exists_isLocationMLE {m : ℝ} (hm : 1 / 2 < m) {n : ℕ} (hn : 1 ≤ n) :
    ∃ θhat : (Fin n → ℝ) → ℝ, IsLocationMLE m n θhat :=
  ⟨minLocationMLE n,
    measurable_of_Iic fun a ↦ (isClosed_minLocationMLE_preimage_Iic hn a).measurableSet,
    fun x t ↦ (prod_pearsonVIIPDFReal_le_iff hm hn x (minLocationMLE n x) t).mpr
      (minLocationMLE_mem hn x t)⟩

/-- Existence of a measurable location MLE family for every `m > 1 / 2`. -/
theorem exists_isLocationMLEFamily {m : ℝ} (hm : 1 / 2 < m) :
    ∃ θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ, IsLocationMLEFamily m θhat := by
  classical
  refine ⟨fun n ↦ if h : 1 ≤ n then (exists_isLocationMLE hm h).choose else fun _ ↦ 0, ?_⟩
  intro n hn; simp only [hn, ↓reduceDIte]; exact (exists_isLocationMLE hm hn).choose_spec

/-- Non-vacuity witness: for every `m > 1 / 2` and `θ : ℝ`, there exists a probability space
carrying an i.i.d. `PVII_m(θ, 1)` sequence together with a measurable location MLE family. -/
theorem exists_pearsonVII_iid_model {m : ℝ} (hm : 1 / 2 < m) (θ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧
        ∃ (X : ℕ → Ω → ℝ) (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ),
          (∀ i, Measurable (X i)) ∧
            iIndepFun X P ∧
              (∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) ∧
                IsLocationMLEFamily m θhat := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m θ 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ pearsonVIIMeasure m θ 1)
  obtain ⟨θhat, hMLE⟩ := exists_isLocationMLEFamily hm
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, fun i ω ↦ ω i, θhat,
    fun i ↦ measurable_pi_apply i,
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ pearsonVIIMeasure m θ 1),
    fun i ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ pearsonVIIMeasure m θ 1) i, hMLE⟩

/-- Every location MLE evaluation belongs to the Fréchet mean set of `empNegLogLik`. -/
theorem mleEval_mem_frechetMeanSet {m : ℝ} (hm : 1 / 2 < m) {n : ℕ} (hn : 1 ≤ n)
    {θhat : ∀ k : ℕ, (Fin k → ℝ) → ℝ} (hMLE : IsLocationMLE m n (θhat n))
    (X : ℕ → Ω → ℝ) (ω : Ω) :
    mleEval θhat X n ω ∈ frechetMeanSet (fun t ↦ empNegLogLik X n t ω) := by
  rw [mem_frechetMeanSet_iff]; intro s
  rw [← sampleNegLogLik_eq_empNegLogLik, ← sampleNegLogLik_eq_empNegLogLik]
  exact (prod_pearsonVIIPDFReal_le_iff hm hn (fun i : Fin n ↦ X i ω) _ s).mp
    (hMLE.max_likelihood (fun i : Fin n ↦ X i ω) s)

/-- For `n ≥ 1`, the Fréchet mean set of `empNegLogLik` is nonempty. -/
theorem frechetMeanSet_empNegLogLik_nonempty {n : ℕ} (hn : 1 ≤ n)
    (X : ℕ → Ω → ℝ) (ω : Ω) :
    (frechetMeanSet (fun t ↦ empNegLogLik X n t ω)).Nonempty := by
  have hfun : (fun t ↦ empNegLogLik X n t ω) = sampleNegLogLik (fun i : Fin n ↦ X i ω) :=
    funext fun t ↦ (sampleNegLogLik_eq_empNegLogLik X n t ω).symm
  rw [hfun]
  exact (frechetMeanSet_sampleNegLogLik_props hn (fun i : Fin n ↦ X i ω)).1

end LocationMLE

/-! ### 3. Elementary Inequalities, Derivatives, Symmetry, and Exact Evaluations -/

section AnalyticBounds

variable {Ω : Type*}

private lemma continuous_scoreKernel_x (t : ℝ) : Continuous (fun x ↦ scoreKernel x t) := by
  simp_rw [scoreKernel_apply]
  exact (continuous_id.sub continuous_const).div (by fun_prop) fun x ↦ by positivity

private lemma continuous_scoreKernelDeriv_x (t : ℝ) :
    Continuous (fun x ↦ scoreKernelDeriv x t) := by
  simp_rw [scoreKernelDeriv_apply]
  exact (((continuous_id.sub continuous_const).pow 2).sub continuous_const).div
    (by fun_prop) fun x ↦ by positivity

private lemma hasDerivAt_sub_self_left (x t : ℝ) : HasDerivAt (fun s ↦ x - s) (-1) t := by
  simpa using (hasDerivAt_id t).const_sub x

/-- Subadditivity lower bound `log(1 + x^2) + log(1 + y^2) ≥ (1 / 2) log(1 + (x + y)^2)`. -/
theorem log_one_add_sq_add_ge (x y : ℝ) :
    Real.log (1 + x ^ 2) + Real.log (1 + y ^ 2) ≥ (1 / 2) * Real.log (1 + (x + y) ^ 2) := by
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hxy : 0 < 1 + (x + y) ^ 2 := by positivity
  have hpoly : 1 + (x + y) ^ 2 ≤ ((1 + x ^ 2) * (1 + y ^ 2)) ^ 2 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x * y), sq_nonneg (x ^ 2 + y ^ 2)]
  have hlog := Real.log_le_log hxy hpoly
  rw [Real.log_pow, Real.log_mul hx.ne' hy.ne'] at hlog
  push_cast at hlog; linarith

/-- Uniform bound `|D(x, t)| ≤ 1 / 2`. -/
theorem abs_scoreKernel_le (x t : ℝ) : |scoreKernel x t| ≤ 1 / 2 := by
  rw [scoreKernel_apply, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + (x - t) ^ 2),
    div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x - t| - 1), sq_abs (x - t)]

/-- Uniform bound `|∂_t D(x, t)| ≤ 1`. -/
theorem abs_scoreKernelDeriv_le (x t : ℝ) : |scoreKernelDeriv x t| ≤ 1 := by
  rw [scoreKernelDeriv_apply, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + (x - t) ^ 2) ^ 2),
    div_le_one (by positivity), abs_le]
  constructor <;> nlinarith [sq_nonneg (x - t)]

/-- Uniform bound `|∂_t^2 D(x, t)| ≤ 3`. -/
theorem abs_scoreKernelDeriv2_le (x t : ℝ) : |scoreKernelDeriv2 x t| ≤ 3 := by
  set u : ℝ := x - t
  rw [scoreKernelDeriv2_apply, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + u ^ 2) ^ 3),
    div_le_iff₀ (by positivity), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : 2 * |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  have h2 : |u ^ 2 - 3| ≤ 3 * (1 + u ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]
  have h3 : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
  nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity), sq_nonneg (1 + u ^ 2)]

/-- Derivative of `s ↦ log(1 + (x - s)^2)` at `t` is `-2 D(x, t)`. -/
theorem hasDerivAt_log_one_add_sq (x t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (1 + (x - s) ^ 2)) (-2 * scoreKernel x t) t := by
  have hlog := (((hasDerivAt_sub_self_left x t).pow 2).const_add 1).log
    (by positivity : 1 + (x - t) ^ 2 ≠ 0)
  convert hlog using 1; simp only [scoreKernel_apply, Pi.pow_apply]; ring

/-- Derivative of `s ↦ D(x, s)` at `t` is `scoreKernelDeriv x t`. -/
theorem hasDerivAt_scoreKernel (x t : ℝ) :
    HasDerivAt (fun s ↦ scoreKernel x s) (scoreKernelDeriv x t) t := by
  simp_rw [scoreKernel_apply]
  have hsub := hasDerivAt_sub_self_left x t
  have hdiv := hsub.div ((hsub.pow 2).const_add 1) (by positivity : 1 + (x - t) ^ 2 ≠ 0)
  convert hdiv using 1; simp only [scoreKernelDeriv_apply, Pi.pow_apply]; ring

/-- Derivative of `s ↦ scoreKernelDeriv x s` at `t` is `scoreKernelDeriv2 x t`. -/
theorem hasDerivAt_scoreKernelDeriv (x t : ℝ) :
    HasDerivAt (fun s ↦ scoreKernelDeriv x s) (scoreKernelDeriv2 x t) t := by
  simp_rw [scoreKernelDeriv_apply]
  have hsub := hasDerivAt_sub_self_left x t
  have hdiv := ((hsub.pow 2).sub_const 1).div (((hsub.pow 2).const_add 1).pow 2)
    (by positivity : (1 + (x - t) ^ 2) ^ 2 ≠ 0)
  convert hdiv using 1; simp only [scoreKernelDeriv2_apply, Pi.pow_apply]
  have hpos : 1 + (x - t) ^ 2 ≠ 0 := by positivity
  field_simp [hpos]; ring

/-- Derivative of `s ↦ empNegLogLik X n s ω` at `t` is `-2 * empScore X n t ω`. -/
theorem hasDerivAt_empNegLogLik (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    HasDerivAt (fun s ↦ empNegLogLik X n s ω) (-2 * empScore X n t ω) t := by
  simp_rw [empNegLogLik_apply]
  have hsum := HasDerivAt.fun_sum (u := Finset.range n)
    fun i _ ↦ hasDerivAt_log_one_add_sq (X i ω) t
  convert hsum.const_mul (n : ℝ)⁻¹ using 1; rw [empScore_apply, ← Finset.mul_sum]; ring

/-- Derivative of `s ↦ empScore X n s ω` at `t` is `empScoreDeriv X n t ω`. -/
theorem hasDerivAt_empScore (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    HasDerivAt (fun s ↦ empScore X n s ω) (empScoreDeriv X n t ω) t := by
  simp_rw [empScore_apply]
  have hsum := HasDerivAt.fun_sum (u := Finset.range n)
    fun i _ ↦ hasDerivAt_scoreKernel (X i ω) t
  convert hsum.const_mul (n : ℝ)⁻¹ using 1; rw [empScoreDeriv_apply]

/-- Every minimizer of `empNegLogLik` solves the likelihood equation `empScore = 0`. -/
theorem frechetMeanSet_empNegLogLik_subset_score_zero {X : ℕ → Ω → ℝ} {n : ℕ} {t : ℝ} {ω : Ω}
    (ht : t ∈ frechetMeanSet (fun s ↦ empNegLogLik X n s ω)) :
    empScore X n t ω = 0 := by
  have hmin : IsLocalMin (fun s ↦ empNegLogLik X n s ω) t :=
    Filter.Eventually.of_forall fun s ↦ ht s
  have h0 := hmin.hasDerivAt_eq_zero (hasDerivAt_empNegLogLik X n t ω)
  linarith

/-- Lipschitz bound `|log(1 + x^2) - log(1 + y^2)| ≤ |x - y|`. -/
theorem abs_log_one_add_sq_sub_le (x y : ℝ) :
    |Real.log (1 + x ^ 2) - Real.log (1 + y ^ 2)| ≤ |x - y| := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun r ↦ Real.log (1 + r ^ 2)) (2 * u / (1 + u ^ 2)) u :=
    fun u ↦ by
      simpa [pow_one] using ((hasDerivAt_pow 2 u).const_add 1).log
        (by positivity : 1 + u ^ 2 ≠ 0)
  have hbound : ∀ u ∈ (univ : Set ℝ), ‖2 * u / (1 + u ^ 2)‖ ≤ (1 : ℝ) := fun u _ ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 2),
      div_le_one (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hderiv u).hasDerivWithinAt) hbound (mem_univ y) (mem_univ x)

/-- Lipschitz bound for `empNegLogLik` in `t`. -/
theorem abs_empNegLogLik_sub_le (X : ℕ → Ω → ℝ) (n : ℕ) (t s : ℝ) (ω : Ω) :
    |empNegLogLik X n t ω - empNegLogLik X n s ω| ≤ |t - s| := by
  by_cases hn : n = 0
  · subst hn; simp [empNegLogLik_apply]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [empNegLogLik_apply, empNegLogLik_apply, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (inv_pos.mpr hn0)]
  calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
          (Real.log (1 + (X i ω - t) ^ 2) - Real.log (1 + (X i ω - s) ^ 2))|
      ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          |Real.log (1 + (X i ω - t) ^ 2) - Real.log (1 + (X i ω - s) ^ 2)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn0.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, |t - s| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn0.le)
        calc |Real.log (1 + (X i ω - t) ^ 2) - Real.log (1 + (X i ω - s) ^ 2)|
            ≤ |(X i ω - t) - (X i ω - s)| := abs_log_one_add_sq_sub_le _ _
          _ = |t - s| := by rw [show (X i ω - t) - (X i ω - s) = -(t - s) by ring, abs_neg]
    _ = |t - s| := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn0.ne', one_mul]

/-- Lipschitz bound for `expectedLoss` in `t`. -/
theorem abs_expectedLoss_sub_le (m t s : ℝ) :
    |expectedLoss m t - expectedLoss m s| ≤ |t - s| := by
  by_cases hm : 1 / 2 < m
  · have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
      isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
    rw [expectedLoss_apply, expectedLoss_apply, ← integral_sub
      (integrable_log_one_add_sq_pearsonVIIMeasure hm t)
      (integrable_log_one_add_sq_pearsonVIIMeasure hm s)]
    have hle : ∀ x : ℝ, ‖Real.log (1 + (x - t) ^ 2) - Real.log (1 + (x - s) ^ 2)‖ ≤ |t - s| :=
      fun x ↦ by
        rw [Real.norm_eq_abs]
        calc |Real.log (1 + (x - t) ^ 2) - Real.log (1 + (x - s) ^ 2)|
            ≤ |(x - t) - (x - s)| := abs_log_one_add_sq_sub_le _ _
          _ = |t - s| := by rw [show (x - t) - (x - s) = -(t - s) by ring, abs_neg]
    have hbd := norm_integral_le_of_norm_le_const (μ := pearsonVIIMeasure m 0 1)
      (Eventually.of_forall hle)
    rw [Real.norm_eq_abs, Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at hbd
    exact hbd
  · have hzero : pearsonVIIMeasure m 0 1 = 0 := pearsonVIIMeasure_of_not_pos (fun h ↦ hm h.1)
    simp [expectedLoss_apply, hzero]

/-- Lipschitz bound `|D(x, t) - D(x, s)| ≤ |t - s|`. -/
theorem abs_scoreKernel_sub_le (x t s : ℝ) : |scoreKernel x t - scoreKernel x s| ≤ |t - s| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hasDerivAt_scoreKernel x u).hasDerivWithinAt)
    (fun u _ ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernelDeriv_le x u)
    (mem_univ s) (mem_univ t)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h

/-- Lipschitz bound `|∂_t D(x, t) - ∂_t D(x, s)| ≤ 3 |t - s|`. -/
theorem abs_scoreKernelDeriv_sub_le (x t s : ℝ) :
    |scoreKernelDeriv x t - scoreKernelDeriv x s| ≤ 3 * |t - s| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hasDerivAt_scoreKernelDeriv x u).hasDerivWithinAt)
    (fun u _ ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernelDeriv2_le x u)
    (mem_univ s) (mem_univ t)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h

/-- Second-order Taylor remainder bound `|D(x, t) - D(x, 0) - t ∂_t D(x, 0)| ≤ 3 t^2`. -/
theorem scoreKernel_taylor_bound (x t : ℝ) :
    |scoreKernel x t - scoreKernel x 0 - t * scoreKernelDeriv x 0| ≤ 3 * t ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ scoreKernel x u - scoreKernel x 0 - u * scoreKernelDeriv x 0
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ u : ℝ, HasDerivAt g (scoreKernelDeriv x u - scoreKernelDeriv x 0) u :=
    fun u ↦ by
      simpa [g] using ((hasDerivAt_scoreKernel x u).sub_const (scoreKernel x 0)).fun_sub
        ((hasDerivAt_id u).mul_const (scoreKernelDeriv x 0))
  have hbound : ∀ u ∈ Icc (min 0 t) (max 0 t),
      ‖scoreKernelDeriv x u - scoreKernelDeriv x 0‖ ≤ 3 * |t| := fun u ⟨hlo, hhi⟩ ↦ by
    rw [Real.norm_eq_abs]
    have hu : |u| ≤ |t| := abs_le.mpr
      ⟨(le_min (neg_nonpos.mpr (abs_nonneg t)) (neg_abs_le t)).trans hlo,
        hhi.trans (max_le (abs_nonneg t) (le_abs_self t))⟩
    calc |scoreKernelDeriv x u - scoreKernelDeriv x 0|
        ≤ 3 * |u - 0| := abs_scoreKernelDeriv_sub_le x u 0
      _ = 3 * |u| := by rw [sub_zero]
      _ ≤ 3 * |t| := by linarith
  have hmv := (convex_Icc (min 0 t) (max 0 t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hderiv u).hasDerivWithinAt) hbound
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  calc |scoreKernel x t - scoreKernel x 0 - t * scoreKernelDeriv x 0|
      ≤ 3 * |t| * |t| := hmv
    _ = 3 * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Evenness of `expectedLoss`: `F_m(-t) = F_m(t)`. -/
theorem expectedLoss_neg (m t : ℝ) : expectedLoss m (-t) = expectedLoss m t := by
  rw [expectedLoss_apply, expectedLoss_apply]
  conv_lhs => rw [← pearsonVIIMeasure_map_neg m 1]
  rw [integral_map measurable_neg.aemeasurable
    (Continuous.aestronglyMeasurable <| Continuous.log (by fun_prop) fun x ↦
      (by positivity : (0 : ℝ) < 1 + (x - -t) ^ 2).ne')]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [show (-x - -t) ^ 2 = (x - t) ^ 2 by ring]

/-- Oddness of `expectedScore`: `G_m(-t) = -G_m(t)`. -/
theorem expectedScore_neg (m t : ℝ) : expectedScore m (-t) = -expectedScore m t := by
  rw [expectedScore_apply, expectedScore_apply]
  conv_lhs => rw [← pearsonVIIMeasure_map_neg m 1]
  rw [integral_map measurable_neg.aemeasurable (continuous_scoreKernel_x (-t)).aestronglyMeasurable,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [scoreKernel_apply]
  have hsq : (-x - -t) ^ 2 = (x - t) ^ 2 := by ring
  rw [hsq, ← neg_div]; congr 1; ring

/-- At `t = 0`, `G_m(0) = 0`. -/
theorem expectedScore_zero {m : ℝ} (hm : 1 / 2 < m) : expectedScore m 0 = 0 := by
  rw [expectedScore_apply]
  simpa [scoreKernel_apply] using integral_div_one_add_sq_pearsonVIIMeasure hm

/-- Exact evaluation `E[D(X, 0)^2] = (2m - 1) / (4m(m + 1))`. -/
theorem integral_scoreKernel_sq_zero {m : ℝ} (hm : 1 / 2 < m) :
    ∫ x, scoreKernel x 0 ^ 2 ∂pearsonVIIMeasure m 0 1 = (2 * m - 1) / (4 * m * (m + 1)) := by
  simpa [scoreKernel_apply] using integral_sq_div_one_add_sq_sq_pearsonVIIMeasure hm

/-- Exact evaluation `G_m'(0) = -(2m - 1) / (2(m + 1))`. -/
theorem expectedScoreDeriv_zero {m : ℝ} (hm : 1 / 2 < m) :
    expectedScoreDeriv m 0 = -((2 * m - 1) / (2 * (m + 1))) := by
  rw [expectedScoreDeriv_apply]
  simpa [scoreKernelDeriv_apply] using integral_sq_sub_one_div_one_add_sq_sq_pearsonVIIMeasure hm

/-- Exact evaluation `H_m(0) = (2m - 1) / (4m(m + 1))`. -/
theorem scoreVariance_zero {m : ℝ} (hm : 1 / 2 < m) :
    scoreVariance m 0 = (2 * m - 1) / (4 * m * (m + 1)) := by
  rw [scoreVariance_apply, integral_scoreKernel_sq_zero hm, expectedScore_zero hm]; ring

/-- Fisher information identity `4 m^2 E[D(X, 0)^2] = I_m`. -/
theorem fisherInfo_eq_four_m_sq_mul {m : ℝ} (hm : 1 / 2 < m) :
    4 * m ^ 2 * (∫ x, scoreKernel x 0 ^ 2 ∂pearsonVIIMeasure m 0 1) = fisherInfo m := by
  rw [integral_scoreKernel_sq_zero hm, fisherInfo_apply]
  have hm0 : m ≠ 0 := by linarith
  have hm1 : m + 1 ≠ 0 := by linarith
  field_simp [hm0, hm1]

/-- Derivative of `expectedLoss`: `F_m'(t) = -2 G_m(t)`. -/
theorem hasDerivAt_expectedLoss {m : ℝ} (hm : 1 / 2 < m) (t : ℝ) :
    HasDerivAt (expectedLoss m) (-2 * expectedScore m t) t := by
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := pearsonVIIMeasure m 0 1)
    (F := fun s x ↦ Real.log (1 + (x - s) ^ 2)) (F' := fun s x ↦ -2 * scoreKernel x s)
    (bound := fun _ ↦ (1 : ℝ)) (s := univ) (x₀ := t) Filter.univ_mem
    (Eventually.of_forall fun s ↦ Continuous.aestronglyMeasurable <|
      Continuous.log (by fun_prop) fun x ↦ (by positivity : (0 : ℝ) < 1 + (x - s) ^ 2).ne')
    (integrable_log_one_add_sq_pearsonVIIMeasure hm t)
    (continuous_const.mul (continuous_scoreKernel_x t)).aestronglyMeasurable
    (Eventually.of_forall fun x s _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_scoreKernel_le x s])
    (integrable_const (1 : ℝ))
    (Eventually.of_forall fun x s _ ↦ hasDerivAt_log_one_add_sq x s)
  have h2 := h1.2
  rw [integral_const_mul] at h2
  simpa [expectedLoss_def, expectedScore_apply] using h2

/-- Derivative of `expectedScore`: `G_m'(t) = ∫ ∂_t D(x, t) dν_m(x)`. -/
theorem hasDerivAt_expectedScore {m : ℝ} (_hm : 1 / 2 < m) (t : ℝ) :
    HasDerivAt (expectedScore m) (expectedScoreDeriv m t) t := by
  have hInt : Integrable (fun x ↦ scoreKernel x t) (pearsonVIIMeasure m 0 1) :=
    Integrable.of_bound (continuous_scoreKernel_x t).aestronglyMeasurable (1 / 2)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernel_le x t)
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := pearsonVIIMeasure m 0 1)
    (F := fun s x ↦ scoreKernel x s) (F' := fun s x ↦ scoreKernelDeriv x s)
    (bound := fun _ ↦ (1 : ℝ)) (s := univ) (x₀ := t) Filter.univ_mem
    (Eventually.of_forall fun s ↦ (continuous_scoreKernel_x s).aestronglyMeasurable)
    hInt (continuous_scoreKernelDeriv_x t).aestronglyMeasurable
    (Eventually.of_forall fun x s _ ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernelDeriv_le x s)
    (integrable_const (1 : ℝ))
    (Eventually.of_forall fun x s _ ↦ hasDerivAt_scoreKernel x s)
  simpa [expectedScore_def, expectedScoreDeriv_apply] using h1.2

/-- Continuity of `expectedScoreDeriv m`. -/
theorem continuous_expectedScoreDeriv {m : ℝ} (_hm : 1 / 2 < m) :
    Continuous (expectedScoreDeriv m) := by
  rw [expectedScoreDeriv_def]
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun t ↦ (continuous_scoreKernelDeriv_x t).aestronglyMeasurable)
    (fun t ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_scoreKernelDeriv_le x t)
    (integrable_const 1)
    (Eventually.of_forall fun x ↦ by
      simp_rw [scoreKernelDeriv_apply]
      exact (((continuous_const.sub continuous_id).pow 2).sub continuous_const).div
        (by fun_prop) fun t ↦ by positivity)

end AnalyticBounds

end Papers.arxiv_2511_03535

end
