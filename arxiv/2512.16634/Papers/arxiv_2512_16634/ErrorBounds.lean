module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Michel, "Wasserstein error bounds for aggregations of continuous-time Markov chains",
arXiv:2512.16634 (2025-12-18), https://arxiv.org/abs/2512.16634. Original paper copyright (c)
2025 Fabian Michel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2512_16634.RicciCurvature
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Real.DiniIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Wasserstein Error Bounds for Continuous-Time Markov Chain Aggregations

This module formalizes Sections 3.1.2, 3.1.3, 3.1.5, and 3.1.7 (`\eqref{eq:err_bnds_modified}`) of
Fabian Michel, *"Wasserstein error bounds for aggregations of continuous-time Markov chains"*
(`arXiv:2512.16634`), establishing:

1. **CTMC approximation error growth**: right-derivative formula and attainment at `u = 0⁺` for
   `W₁((π ᵥ* exp(u • Θ)) ᵥ* A, (π ᵥ* A) ᵥ* exp(u • Q))`, plus row-wise and matrix-norm bounds.
2. **Overall CTMC error bounds**: `ctmcTransient` and `ctmcApproxTransient`, continuity on
   `[0, ∞)`, right-derivative existence for all `t ≥ 0`, differential growth bounds with `K(Q)`,
   `underline{k}(Q)`, and `underline{κ}(Q)` (and matrix-norm relaxations), integrated linear and
   exponential Grönwall bounds, Duhamel integral bounds, and discrete-metric TV recovery.
3. **Improved local linear error bound**: `localExactRicciUpperBound` and
   `localLinearRicciUpperBound`, sharpening `linearRicciUpperBound Q` in accumulated and overall
   CTMC bounds.

## Main declarations

* **Approximation error growth**: `Papers.«arxiv-2512.16634».hasDerivAt_vecMul_exp_smul_vecMul`,
  `Papers.«arxiv-2512.16634».hasDerivWithinAt_wassersteinVec_approx_Zero`,
  `Papers.«arxiv-2512.16634».hasDerivWithinAt_Ici_wassersteinVec_approx_Zero`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_approx_eq`,
  `Papers.«arxiv-2512.16634».exists_isBoundedLipPot_derivWithin_wassersteinVec_approx_eq`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_approx_le_rowWassersteinNorm`,
  `Papers.«arxiv-2512.16634».dotProduct_rowWassersteinNorm_le_wassersteinMatrixNorm_toReal`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_approx_le_wassersteinMatrixNorm`.
* **CTMC transients, continuity, and right-derivative bounds**:
  `Papers.«arxiv-2512.16634».ctmcTransient`, `Papers.«arxiv-2512.16634».ctmcApproxTransient`,
  `Papers.«arxiv-2512.16634».abs_wassersteinVec_sub_le`,
  `Papers.«arxiv-2512.16634».abs_wassersteinVec_sub_le_half_stateDiam_mul_l1`,
  `Papers.«arxiv-2512.16634».continuousOn_wassersteinVec_of_isProbDist`,
  `Papers.«arxiv-2512.16634».continuousOn_wassersteinVec_ctmc`,
  `Papers.«arxiv-2512.16634».hasDerivWithinAt_wassersteinVec_ctmc`,
  `Papers.«arxiv-2512.16634».hasDerivWithinAt_Ici_wassersteinVec_ctmc`,
  `Papers.«arxiv-2512.16634».derivWithin_Ici_eq_Ioi_wassersteinVec_ctmc`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_ctmc_le_add`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_ctmc_le_linearRicciUpperBound`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_ctmc_le_minRicciLowerBound`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_ctmc_le_minRicciCurvatureCTMC`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_ctmc_le_matrixNorm_linearRicciUpperBound`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_ctmc_le_matrixNorm_minRicciLowerBound`,
  `derivWithin_wassersteinVec_ctmc_le_matrixNorm_of_le_minRicciCurvatureCTMC`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_ctmc_le_matrixNorm_minRicciCurvatureCTMC`.
* **CTMC integrated, TV, Grönwall, and Duhamel bounds**:
  `Papers.«arxiv-2512.16634».wassersteinVec_ctmc_le_integral_rowNorm_add_linearRicciUpperBound`,
  `Papers.«arxiv-2512.16634».wassersteinVec_ctmc_le_matrixNorm_add_linearRicciUpperBound`,
  `Papers.«arxiv-2512.16634».tvDistVec_ctmc_le_of_discrete`,
  `Papers.«arxiv-2512.16634».half_l1_ctmc_le_of_discrete`,
  `Papers.«arxiv-2512.16634».wassersteinVec_ctmc_le_gronwallBound`,
  `Papers.«arxiv-2512.16634».wassersteinVec_ctmc_le_exp_of_le_minRicciCurvatureCTMC`,
  `Papers.«arxiv-2512.16634».wassersteinVec_ctmc_le_exp_minRicciCurvatureCTMC`,
  `Papers.«arxiv-2512.16634».wassersteinVec_ctmc_le_exp_minRicciLowerBound`,
  `Papers.«arxiv-2512.16634».wassersteinVec_ctmc_le_duhamel_of_le_minRicciCurvatureCTMC`,
  `Papers.«arxiv-2512.16634».wassersteinVec_ctmc_le_duhamel_minRicciCurvatureCTMC`,
  `Papers.«arxiv-2512.16634».wassersteinVec_ctmc_le_duhamel_minRicciLowerBound`.
* **Improved local linear error bounds**: `Papers.«arxiv-2512.16634».localExactRicciUpperBound`,
  `Papers.«arxiv-2512.16634».localLinearRicciUpperBound`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_exp_smul_le_localExactRicciUpperBound`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_exp_smul_le_localLinearRicciUpperBound`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_ctmc_le_localExactRicciUpperBound`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_ctmc_le_localLinearRicciUpperBound`,
  `Papers.«arxiv-2512.16634».wassersteinVec_ctmc_le_integral_localExactRicciUpperBound`,
  `Papers.«arxiv-2512.16634».wassersteinVec_ctmc_le_integral_localLinearRicciUpperBound`.

## Source correspondence

`main.tex`, `arXiv:2512.16634`
(Sections 3.1.2, 3.1.3, 3.1.5, 3.1.7, and `\eqref{eq:intro_central_result}`):
* `\label{sssec:approx_error_growth}`, `\label{cor:wdderiv_approxdyn}`,
  `\label{cor:wdderiv_approxdyn_bound}`: `hasDerivWithinAt_wassersteinVec_approx_Zero`,
  `hasDerivWithinAt_Ici_wassersteinVec_approx_Zero`, `derivWithin_wassersteinVec_approx_eq`,
  `exists_isBoundedLipPot_derivWithin_wassersteinVec_approx_eq`,
  `derivWithin_wassersteinVec_approx_le_rowWassersteinNorm`,
  `derivWithin_wassersteinVec_approx_le_wassersteinMatrixNorm`.
* `\label{thm:wasserstein_error_growth_bound}`, `\eqref{eq:intro_central_result}`,
  `\eqref{eq:err_bnds_modified}`: `continuousOn_wassersteinVec_ctmc`,
  `hasDerivWithinAt_wassersteinVec_ctmc`, `hasDerivWithinAt_Ici_wassersteinVec_ctmc`,
  `derivWithin_wassersteinVec_ctmc_le_linearRicciUpperBound`,
  `derivWithin_wassersteinVec_ctmc_le_minRicciLowerBound`,
  `derivWithin_wassersteinVec_ctmc_le_minRicciCurvatureCTMC`,
  `derivWithin_wassersteinVec_ctmc_le_matrixNorm_linearRicciUpperBound`,
  `derivWithin_wassersteinVec_ctmc_le_matrixNorm_minRicciLowerBound`,
  `derivWithin_wassersteinVec_ctmc_le_matrixNorm_of_le_minRicciCurvatureCTMC`,
  `derivWithin_wassersteinVec_ctmc_le_matrixNorm_minRicciCurvatureCTMC`.
* Integrated time-`t` bounds, discrete TV recovery, and `\eqref{eq:werror_growth_integrated}`:
  `wassersteinVec_ctmc_le_integral_rowNorm_add_linearRicciUpperBound`,
  `wassersteinVec_ctmc_le_matrixNorm_add_linearRicciUpperBound`, `tvDistVec_ctmc_le_of_discrete`,
  `half_l1_ctmc_le_of_discrete`, `wassersteinVec_ctmc_le_gronwallBound`,
  `wassersteinVec_ctmc_le_exp_of_le_minRicciCurvatureCTMC`,
  `wassersteinVec_ctmc_le_exp_minRicciCurvatureCTMC`,
  `wassersteinVec_ctmc_le_exp_minRicciLowerBound`,
  `wassersteinVec_ctmc_le_duhamel_of_le_minRicciCurvatureCTMC`,
  `wassersteinVec_ctmc_le_duhamel_minRicciCurvatureCTMC`,
  `wassersteinVec_ctmc_le_duhamel_minRicciLowerBound`.
* `\label{sssec:curv_improvement}`: `localExactRicciUpperBound`, `localLinearRicciUpperBound`,
  `localExactRicciUpperBound_le_localLinearRicciUpperBound`,
  `localLinearRicciUpperBound_le_linearRicciUpperBound`,
  `derivWithin_wassersteinVec_exp_smul_le_localExactRicciUpperBound`,
  `derivWithin_wassersteinVec_exp_smul_le_localLinearRicciUpperBound`,
  `derivWithin_wassersteinVec_ctmc_le_localExactRicciUpperBound`,
  `derivWithin_wassersteinVec_ctmc_le_localLinearRicciUpperBound`,
  `wassersteinVec_ctmc_le_integral_localExactRicciUpperBound`,
  `wassersteinVec_ctmc_le_integral_localLinearRicciUpperBound`.

-/

@[expose] public section

open scoped BigOperators Matrix Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16634

/-! ### 1. CTMC approximation error growth -/

section ApproxErrorGrowth

private lemma hasDerivAt_vecMul_const {SBar S : Type*} [Fintype SBar] {g : ℝ → SBar → ℝ}
    {g' : SBar → ℝ} {t : ℝ} (hg : HasDerivAt g g' t) (A : Matrix SBar S ℝ) :
    HasDerivAt (fun u ↦ g u ᵥ* A) (g' ᵥ* A) t := by
  rw [hasDerivAt_pi]
  exact fun j ↦ HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hg i).mul_const (A i j)

private lemma vecMul_sub_vecMul_eq {SBar S : Type*} [Fintype SBar] [Fintype S] (π : SBar → ℝ)
    (Θ : Matrix SBar SBar ℝ) (A : Matrix SBar S ℝ) (Q : Matrix S S ℝ) :
    (π ᵥ* Θ) ᵥ* A - (π ᵥ* A) ᵥ* Q = π ᵥ* (Θ * A - A * Q) := by
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_sub]

/-- Two-sided derivative of `u ↦ (π ᵥ* exp (u • Θ)) ᵥ* A` at any `t : ℝ`. -/
theorem hasDerivAt_vecMul_exp_smul_vecMul {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
    (π : SBar → ℝ) (Θ : Matrix SBar SBar ℝ) (A : Matrix SBar S ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (π ᵥ* NormedSpace.exp (u • Θ)) ᵥ* A)
      (((π ᵥ* NormedSpace.exp (t • Θ)) ᵥ* Θ) ᵥ* A) t :=
  hasDerivAt_vecMul_const (hasDerivAt_vecMul_exp_smul π Θ t) A

section ApproxZero
variable {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
  [Fintype S] [Nonempty S] [DecidableEq S] [PseudoMetricSpace S]
  {π : SBar → ℝ} {Θ : Matrix SBar SBar ℝ} {A : Matrix SBar S ℝ} {Q : Matrix S S ℝ}

/-- Right-derivative existence and value at `u = 0⁺` for the approximation error growth
`u ↦ wassersteinVec ((π ᵥ* exp (u • Θ)) ᵥ* A) ((π ᵥ* A) ᵥ* exp (u • Q))`. -/
theorem hasDerivWithinAt_wassersteinVec_approx_Zero (hπ : IsProbDist π) (hΘ : Θ.IsMarkovGenerator)
    (hA : IsStochasticMatrix A) (hQ : Q.IsMarkovGenerator) :
    HasDerivWithinAt
      (fun u : ℝ ↦ wassersteinVec ((π ᵥ* NormedSpace.exp (u • Θ)) ᵥ* A)
        ((π ᵥ* A) ᵥ* NormedSpace.exp (u • Q)))
      (sSup {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ (π ᵥ* (Θ * A - A * Q)) ⬝ᵥ f = r})
      (Set.Ioi 0) 0 := by
  have hp : ∀ u ≥ (0 : ℝ), IsProbDist ((π ᵥ* NormedSpace.exp (u • Θ)) ᵥ* A) := fun _ hu ↦
    isProbDist_vecMul_of_isStochasticMatrix (isProbDist_vecMul_exp_smul hπ hΘ hu) hA
  have hq : ∀ u ≥ (0 : ℝ), IsProbDist ((π ᵥ* A) ᵥ* NormedSpace.exp (u • Q)) := fun _ hu ↦
    isProbDist_vecMul_exp_smul (isProbDist_vecMul_of_isStochasticMatrix hπ hA) hQ hu
  have hdp : HasDerivWithinAt (fun u : ℝ ↦ (π ᵥ* NormedSpace.exp (u • Θ)) ᵥ* A)
      ((π ᵥ* Θ) ᵥ* A) (Set.Ioi 0) 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one] using
      (hasDerivAt_vecMul_exp_smul_vecMul π Θ A 0).hasDerivWithinAt
  have hdq : HasDerivWithinAt (fun u : ℝ ↦ (π ᵥ* A) ᵥ* NormedSpace.exp (u • Q))
      ((π ᵥ* A) ᵥ* Q) (Set.Ioi 0) 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one] using
      (hasDerivAt_vecMul_exp_smul (π ᵥ* A) Q 0).hasDerivWithinAt
  have hder := hasDerivWithinAt_wassersteinVec hp hq hdp hdq
  have hπA := isProbDist_vecMul_of_isStochasticMatrix hπ hA
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one] at hder
  rw [optimalPotentialsDerivSup_self hπA.nonneg] at hder
  simpa only [vecMul_sub_vecMul_eq] using hder

/-- Right-derivative existence on `[0, ∞)` at `u = 0` for the CTMC approximation error. -/
theorem hasDerivWithinAt_Ici_wassersteinVec_approx_Zero (hπ : IsProbDist π)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hQ : Q.IsMarkovGenerator) :
    HasDerivWithinAt
      (fun u : ℝ ↦ wassersteinVec ((π ᵥ* NormedSpace.exp (u • Θ)) ᵥ* A)
        ((π ᵥ* A) ᵥ* NormedSpace.exp (u • Q)))
      (sSup {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ (π ᵥ* (Θ * A - A * Q)) ⬝ᵥ f = r})
      (Set.Ici 0) 0 :=
  (hasDerivWithinAt_wassersteinVec_approx_Zero hπ hΘ hA hQ).Ici_of_Ioi

/-- Exact formula for the right derivative at `u = 0⁺` of the CTMC approximation error. -/
theorem derivWithin_wassersteinVec_approx_eq (hπ : IsProbDist π) (hΘ : Θ.IsMarkovGenerator)
    (hA : IsStochasticMatrix A) (hQ : Q.IsMarkovGenerator) :
    derivWithin (fun u : ℝ ↦ wassersteinVec ((π ᵥ* NormedSpace.exp (u • Θ)) ᵥ* A)
        ((π ᵥ* A) ᵥ* NormedSpace.exp (u • Q))) (Set.Ioi 0) 0 =
      sSup {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ (π ᵥ* (Θ * A - A * Q)) ⬝ᵥ f = r} :=
  (hasDerivWithinAt_wassersteinVec_approx_Zero hπ hΘ hA hQ).derivWithin
    (uniqueDiffWithinAt_Ioi 0)

/-- Attainment of the supremum in the right-derivative formula for the CTMC approximation error. -/
theorem exists_isBoundedLipPot_derivWithin_wassersteinVec_approx_eq (hπ : IsProbDist π)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hQ : Q.IsMarkovGenerator) :
    ∃ f : S → ℝ, IsBoundedLipPot f ∧ (π ᵥ* (Θ * A - A * Q)) ⬝ᵥ f =
      derivWithin (fun u : ℝ ↦ wassersteinVec ((π ᵥ* NormedSpace.exp (u • Θ)) ᵥ* A)
        ((π ᵥ* A) ᵥ* NormedSpace.exp (u • Q))) (Set.Ioi 0) 0 := by
  have hπA := isProbDist_vecMul_of_isStochasticMatrix hπ hA
  obtain ⟨f, hf_mem, hf_eq⟩ := exists_mem_optimalPotentials_eq_optimalPotentialsDerivSup
    hπA.nonneg hπA.nonneg rfl ((π ᵥ* Θ) ᵥ* A) ((π ᵥ* A) ᵥ* Q)
  rw [optimalPotentials_self hπA.nonneg, Set.mem_ofPred_eq] at hf_mem
  rw [optimalPotentialsDerivSup_self hπA.nonneg] at hf_eq
  simp_rw [vecMul_sub_vecMul_eq] at hf_eq
  exact ⟨f, hf_mem, hf_eq.trans (derivWithin_wassersteinVec_approx_eq hπ hΘ hA hQ).symm⟩

/-- Row-wise Wasserstein norm upper bound on the right derivative of the CTMC approximation error.
-/
theorem derivWithin_wassersteinVec_approx_le_rowWassersteinNorm (hπ : IsProbDist π)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hQ : Q.IsMarkovGenerator) :
    derivWithin (fun u : ℝ ↦ wassersteinVec ((π ᵥ* NormedSpace.exp (u • Θ)) ᵥ* A)
        ((π ᵥ* A) ᵥ* NormedSpace.exp (u • Q))) (Set.Ioi 0) 0 ≤
      π ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q) := by
  rw [derivWithin_wassersteinVec_approx_eq hπ hΘ hA hQ]
  refine csSup_le ⟨0, 0, isBoundedLipPot_zero, dotProduct_zero _⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact vecMul_dotProduct_le_dotProduct_rowWassersteinNorm hπ.nonneg _ hf

end ApproxZero

/-- Pairing a probability distribution `π` with `rowWassersteinNorm D` for a zero-row-sum matrix `D`
is bounded above by `(wassersteinMatrixNorm D).toReal`. -/
theorem dotProduct_rowWassersteinNorm_le_wassersteinMatrixNorm_toReal {SBar S : Type*}
    [Fintype SBar] [Nonempty SBar] [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    {π : SBar → ℝ} (hπ : IsProbDist π) {D : Matrix SBar S ℝ} (hrow : ∀ i, ∑ j, D i j = 0) :
    π ⬝ᵥ rowWassersteinNorm D ≤ (wassersteinMatrixNorm D).toReal := by
  calc
    π ⬝ᵥ rowWassersteinNorm D ≤ ∑ i : SBar, π i * (wassersteinMatrixNorm D).toReal :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (rowWassersteinNorm_le_wassersteinMatrixNorm_toReal hrow i) (hπ.nonneg i)
    _ = (wassersteinMatrixNorm D).toReal := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]

/-- Wasserstein matrix-norm upper bound on the right derivative of the CTMC approximation error. -/
theorem derivWithin_wassersteinVec_approx_le_wassersteinMatrixNorm {SBar S : Type*} [Fintype SBar]
    [Nonempty SBar] [DecidableEq SBar] [Fintype S] [Nonempty S] [DecidableEq S]
    [PseudoMetricSpace S] {π : SBar → ℝ} (hπ : IsProbDist π) {Θ : Matrix SBar SBar ℝ}
    (hΘ : Θ.IsMarkovGenerator) {A : Matrix SBar S ℝ} (hA : IsStochasticMatrix A)
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    derivWithin (fun u : ℝ ↦ wassersteinVec ((π ᵥ* NormedSpace.exp (u • Θ)) ᵥ* A)
        ((π ᵥ* A) ᵥ* NormedSpace.exp (u • Q))) (Set.Ioi 0) 0 ≤
      (wassersteinMatrixNorm (Θ * A - A * Q)).toReal :=
  (derivWithin_wassersteinVec_approx_le_rowWassersteinNorm hπ hΘ hA hQ).trans
    (dotProduct_rowWassersteinNorm_le_wassersteinMatrixNorm_toReal hπ
      (sum_row_sub_mul_eq_zero_of_isMarkovGenerator hΘ hA hQ))

end ApproxErrorGrowth

/-! ### 2. CTMC transient curves, continuity, and overall error bounds -/

section CTMCTransientAndContinuity

section CTMCHelpers
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Transient distribution `p₀ ᵥ* NormedSpace.exp (t • Q)` of a CTMC at time `t`. -/
noncomputable def ctmcTransient (p₀ : S → ℝ) (Q : Matrix S S ℝ) (t : ℝ) : S → ℝ :=
  p₀ ᵥ* NormedSpace.exp (t • Q)

theorem ctmcTransient_def (p₀ : S → ℝ) (Q : Matrix S S ℝ) (t : ℝ) :
    ctmcTransient p₀ Q t = p₀ ᵥ* NormedSpace.exp (t • Q) := rfl

@[simp, grind =] theorem ctmcTransient_apply (p₀ : S → ℝ) (Q : Matrix S S ℝ) (t : ℝ) (s : S) :
    ctmcTransient p₀ Q t s = (p₀ ᵥ* NormedSpace.exp (t • Q)) s := rfl

@[simp, grind =] theorem ctmcTransient_zero (p₀ : S → ℝ) (Q : Matrix S S ℝ) :
    ctmcTransient p₀ Q 0 = p₀ := by simp [ctmcTransient_def]

/-- Semigroup property for `ctmcTransient`. -/
theorem ctmcTransient_add (p₀ : S → ℝ) (Q : Matrix S S ℝ) (s t : ℝ) :
    ctmcTransient p₀ Q (s + t) = ctmcTransient p₀ Q s ᵥ* NormedSpace.exp (t • Q) := by
  rw [ctmcTransient_def, ctmcTransient_def, Matrix.exp_add_smul, Matrix.vecMul_vecMul]

/-- For `t ≥ 0`, `ctmcTransient p₀ Q t` is a probability distribution. -/
theorem isProbDist_ctmcTransient {p₀ : S → ℝ} (hp₀ : IsProbDist p₀) {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) : IsProbDist (ctmcTransient p₀ Q t) :=
  ctmcTransient_def p₀ Q t ▸ isProbDist_vecMul_exp_smul hp₀ hQ ht

/-- Two-sided derivative of `t ↦ ctmcTransient p₀ Q t`. -/
theorem hasDerivAt_ctmcTransient (p₀ : S → ℝ) (Q : Matrix S S ℝ) (t : ℝ) :
    HasDerivAt (ctmcTransient p₀ Q) (ctmcTransient p₀ Q t ᵥ* Q) t :=
  hasDerivAt_vecMul_exp_smul p₀ Q t

/-- Continuity of `t ↦ ctmcTransient p₀ Q t` on `ℝ`. -/
theorem continuous_ctmcTransient (p₀ : S → ℝ) (Q : Matrix S S ℝ) :
    Continuous (ctmcTransient p₀ Q) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_ctmcTransient p₀ Q t).differentiableAt

end CTMCHelpers

section CTMCApproxHelpers
variable {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]

/-- Disaggregated approximate transient distribution `(π₀ ᵥ* NormedSpace.exp (t • Θ)) ᵥ* A`. -/
noncomputable def ctmcApproxTransient (π₀ : SBar → ℝ) (Θ : Matrix SBar SBar ℝ)
    (A : Matrix SBar S ℝ) (t : ℝ) : S → ℝ :=
  (π₀ ᵥ* NormedSpace.exp (t • Θ)) ᵥ* A

theorem ctmcApproxTransient_def (π₀ : SBar → ℝ) (Θ : Matrix SBar SBar ℝ)
    (A : Matrix SBar S ℝ) (t : ℝ) :
    ctmcApproxTransient π₀ Θ A t = (π₀ ᵥ* NormedSpace.exp (t • Θ)) ᵥ* A := rfl

@[simp, grind =] theorem ctmcApproxTransient_apply (π₀ : SBar → ℝ) (Θ : Matrix SBar SBar ℝ)
    (A : Matrix SBar S ℝ) (t : ℝ) (s : S) :
    ctmcApproxTransient π₀ Θ A t s = ((π₀ ᵥ* NormedSpace.exp (t • Θ)) ᵥ* A) s := rfl

@[simp, grind =] theorem ctmcApproxTransient_zero (π₀ : SBar → ℝ) (Θ : Matrix SBar SBar ℝ)
    (A : Matrix SBar S ℝ) : ctmcApproxTransient π₀ Θ A 0 = π₀ ᵥ* A := by
  simp [ctmcApproxTransient_def]

/-- Semigroup shift for `ctmcApproxTransient`. -/
theorem ctmcApproxTransient_add (π₀ : SBar → ℝ) (Θ : Matrix SBar SBar ℝ) (A : Matrix SBar S ℝ)
    (s t : ℝ) : ctmcApproxTransient π₀ Θ A (s + t) =
      (ctmcTransient π₀ Θ s ᵥ* NormedSpace.exp (t • Θ)) ᵥ* A := by
  simp only [ctmcApproxTransient_def, ctmcTransient_def, Matrix.exp_add_smul,
    ← Matrix.vecMul_vecMul]

/-- For `t ≥ 0`, `ctmcApproxTransient π₀ Θ A t` is a probability distribution. -/
theorem isProbDist_ctmcApproxTransient [Fintype S] {π₀ : SBar → ℝ} (hπ₀ : IsProbDist π₀)
    {Θ : Matrix SBar SBar ℝ} (hΘ : Θ.IsMarkovGenerator) {A : Matrix SBar S ℝ}
    (hA : IsStochasticMatrix A) {t : ℝ} (ht : 0 ≤ t) :
    IsProbDist (ctmcApproxTransient π₀ Θ A t) :=
  ctmcApproxTransient_def π₀ Θ A t ▸
    isProbDist_vecMul_of_isStochasticMatrix (isProbDist_vecMul_exp_smul hπ₀ hΘ ht) hA

/-- Two-sided derivative of `t ↦ ctmcApproxTransient π₀ Θ A t`. -/
theorem hasDerivAt_ctmcApproxTransient (π₀ : SBar → ℝ) (Θ : Matrix SBar SBar ℝ)
    (A : Matrix SBar S ℝ) (t : ℝ) :
    HasDerivAt (ctmcApproxTransient π₀ Θ A) ((ctmcTransient π₀ Θ t ᵥ* Θ) ᵥ* A) t :=
  hasDerivAt_vecMul_exp_smul_vecMul π₀ Θ A t

/-- Continuity of `t ↦ ctmcApproxTransient π₀ Θ A t` on `ℝ`. -/
theorem continuous_ctmcApproxTransient (π₀ : SBar → ℝ) (Θ : Matrix SBar SBar ℝ)
    (A : Matrix SBar S ℝ) : Continuous (ctmcApproxTransient π₀ Θ A) :=
  continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun i _ ↦
    (((continuous_apply i).comp (continuous_ctmcTransient π₀ Θ)).mul continuous_const)

end CTMCApproxHelpers

/-- Lipschitz-type bound for `wassersteinVec`:
`|W₁(p₁, q₁) - W₁(p₂, q₂)| ≤ W₁(p₁, p₂) + W₁(q₁, q₂)`. -/
theorem abs_wassersteinVec_sub_le {S : Type*} [Fintype S] [PseudoMetricSpace S]
    {p₁ p₂ q₁ q₂ : S → ℝ} (hp₁ : ∀ s, 0 ≤ p₁ s) (hp₂ : ∀ s, 0 ≤ p₂ s)
    (hq₁ : ∀ s, 0 ≤ q₁ s) (hq₂ : ∀ s, 0 ≤ q₂ s) (hm1 : ∑ s, p₁ s = ∑ s, q₁ s)
    (hmp : ∑ s, p₁ s = ∑ s, p₂ s) (hmq : ∑ s, q₁ s = ∑ s, q₂ s) :
    |wassersteinVec p₁ q₁ - wassersteinVec p₂ q₂| ≤
      wassersteinVec p₁ p₂ + wassersteinVec q₁ q₂ := by
  have hm2 : ∑ s, p₂ s = ∑ s, q₂ s := hmp.symm.trans (hm1.trans hmq)
  have h1 : wassersteinVec p₁ q₁ ≤
      wassersteinVec p₁ p₂ + wassersteinVec p₂ q₂ + wassersteinVec q₁ q₂ := by
    have ht1 := wassersteinVec_triangle hp₁ hp₂ hq₁ hmp (hmp.symm.trans hm1)
    have ht2 := wassersteinVec_triangle hp₂ hq₂ hq₁ hm2 hmq.symm
    rw [wassersteinVec_comm q₂ q₁] at ht2; linarith
  have h2 : wassersteinVec p₂ q₂ ≤
      wassersteinVec p₁ p₂ + wassersteinVec p₁ q₁ + wassersteinVec q₁ q₂ := by
    have ht1 := wassersteinVec_triangle hp₂ hp₁ hq₂ hmp.symm (hm1.trans hmq)
    have ht2 := wassersteinVec_triangle hp₁ hq₁ hq₂ hm1 hmq
    rw [wassersteinVec_comm p₂ p₁] at ht1; linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Diameter-$\ell^1$ difference bound for `wassersteinVec`. -/
theorem abs_wassersteinVec_sub_le_half_stateDiam_mul_l1 {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p₁ p₂ q₁ q₂ : S → ℝ} (hp₁ : ∀ s, 0 ≤ p₁ s)
    (hp₂ : ∀ s, 0 ≤ p₂ s) (hq₁ : ∀ s, 0 ≤ q₁ s) (hq₂ : ∀ s, 0 ≤ q₂ s)
    (hm1 : ∑ s, p₁ s = ∑ s, q₁ s) (hmp : ∑ s, p₁ s = ∑ s, p₂ s)
    (hmq : ∑ s, q₁ s = ∑ s, q₂ s) :
    |wassersteinVec p₁ q₁ - wassersteinVec p₂ q₂| ≤
      (stateDiam S / 2) * (∑ s, |p₁ s - p₂ s| + ∑ s, |q₁ s - q₂ s|) := by
  have hle := abs_wassersteinVec_sub_le hp₁ hp₂ hq₁ hq₂ hm1 hmp hmq
  have hp_bd := wassersteinVec_le_half_stateDiam_mul_l1 hp₁ hp₂ hmp
  have hq_bd := wassersteinVec_le_half_stateDiam_mul_l1 hq₁ hq₂ hmq
  linarith

private lemma tendsto_sum_abs_sub_zero {S : Type*} [Fintype S] {p : ℝ → S → ℝ} {I : Set ℝ}
    {t : ℝ} (hp : ContinuousWithinAt p I t) :
    Tendsto (fun u : ℝ ↦ ∑ s : S, |p t s - p u s|) (𝓝[I] t) (𝓝 0) := by
  have hsum : ∀ s : S, Tendsto (fun u : ℝ ↦ |p t s - p u s|) (𝓝[I] t) (𝓝 0) := fun s ↦ by
    simpa using ((tendsto_const_nhds (x := p t s)).sub
      ((continuousAt_apply s _).tendsto.comp hp)).abs
  simpa using tendsto_finsetSum Finset.univ fun s _ ↦ hsum s

/-- Continuity of `t ↦ wassersteinVec (p t) (q t)` on any set `I` where `p` and `q` are continuous
probability-distribution curves. -/
theorem continuousOn_wassersteinVec_of_isProbDist {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p q : ℝ → S → ℝ} {I : Set ℝ} (hp_cont : ContinuousOn p I)
    (hq_cont : ContinuousOn q I) (hp : ∀ t ∈ I, IsProbDist (p t))
    (hq : ∀ t ∈ I, IsProbDist (q t)) :
    ContinuousOn (fun t : ℝ ↦ wassersteinVec (p t) (q t)) I := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h_l1 : Tendsto (fun u : ℝ ↦
      (stateDiam S / 2) * (∑ s : S, |p t s - p u s| + ∑ s : S, |q t s - q u s|))
      (𝓝[I] t) (𝓝 0) := by
    simpa using ((tendsto_sum_abs_sub_zero (hp_cont t ht)).add
      (tendsto_sum_abs_sub_zero (hq_cont t ht))).const_mul (stateDiam S / 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_l1
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact abs_wassersteinVec_sub_le_half_stateDiam_mul_l1 (hp t ht).nonneg (hp u hu).nonneg
    (hq t ht).nonneg (hq u hu).nonneg ((hp t ht).sum_eq_one.trans (hq t ht).sum_eq_one.symm)
    ((hp t ht).sum_eq_one.trans (hp u hu).sum_eq_one.symm)
    ((hq t ht).sum_eq_one.trans (hq u hu).sum_eq_one.symm)

/-- Continuity of `t ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t)` on
`[0, ∞)`. -/
theorem continuousOn_wassersteinVec_ctmc {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
    [Fintype S] [Nonempty S] [DecidableEq S] [PseudoMetricSpace S] {π₀ : SBar → ℝ}
    (hπ₀ : IsProbDist π₀) {Θ : Matrix SBar SBar ℝ} (hΘ : Θ.IsMarkovGenerator)
    {A : Matrix SBar S ℝ} (hA : IsStochasticMatrix A) {p₀ : S → ℝ} (hp₀ : IsProbDist p₀)
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    ContinuousOn
      (fun t : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t))
      (Set.Ici 0) :=
  continuousOn_wassersteinVec_of_isProbDist (continuous_ctmcApproxTransient π₀ Θ A).continuousOn
    (continuous_ctmcTransient p₀ Q).continuousOn
    (fun _ ht ↦ isProbDist_ctmcApproxTransient hπ₀ hΘ hA ht)
    (fun _ ht ↦ isProbDist_ctmcTransient hp₀ hQ ht)

end CTMCTransientAndContinuity

section CTMCErrorDeriv
variable {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
  [Fintype S] [Nonempty S] [DecidableEq S] [PseudoMetricSpace S]
  {π₀ : SBar → ℝ} {Θ : Matrix SBar SBar ℝ} {A : Matrix SBar S ℝ} {p₀ : S → ℝ} {Q : Matrix S S ℝ}

/-- Existence and value of the right derivative on `(t, ∞)` of the CTMC Wasserstein error for
`t ≥ 0`. -/
theorem hasDerivWithinAt_wassersteinVec_ctmc (hπ₀ : IsProbDist π₀) (hΘ : Θ.IsMarkovGenerator)
    (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀) (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
      (optimalPotentialsDerivSup (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t)
        ((ctmcTransient π₀ Θ t ᵥ* Θ) ᵥ* A) (ctmcTransient p₀ Q t ᵥ* Q))
      (Set.Ioi t) t :=
  hasDerivWithinAt_wassersteinVec_at ht
    (fun _ hu ↦ isProbDist_ctmcApproxTransient hπ₀ hΘ hA hu)
    (fun _ hu ↦ isProbDist_ctmcTransient hp₀ hQ hu)
    (hasDerivAt_ctmcApproxTransient π₀ Θ A t).hasDerivWithinAt
    (hasDerivAt_ctmcTransient p₀ Q t).hasDerivWithinAt

/-- Existence and value of the right derivative on `[t, ∞)` of the CTMC Wasserstein error for
`t ≥ 0`. -/
theorem hasDerivWithinAt_Ici_wassersteinVec_ctmc (hπ₀ : IsProbDist π₀) (hΘ : Θ.IsMarkovGenerator)
    (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀) (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
      (optimalPotentialsDerivSup (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t)
        ((ctmcTransient π₀ Θ t ᵥ* Θ) ᵥ* A) (ctmcTransient p₀ Q t ᵥ* Q))
      (Set.Ici t) t :=
  (hasDerivWithinAt_wassersteinVec_ctmc hπ₀ hΘ hA hp₀ hQ ht).Ici_of_Ioi

/-- Equality of `derivWithin` on `Set.Ici t` and `Set.Ioi t` for the CTMC Wasserstein error. -/
theorem derivWithin_Ici_eq_Ioi_wassersteinVec_ctmc (hπ₀ : IsProbDist π₀) (hΘ : Θ.IsMarkovGenerator)
    (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀) (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) :
    derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ici t) t =
      derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ioi t) t := by
  rw [(hasDerivWithinAt_Ici_wassersteinVec_ctmc hπ₀ hΘ hA hp₀ hQ ht).derivWithin
      (uniqueDiffWithinAt_Ici t),
    (hasDerivWithinAt_wassersteinVec_ctmc hπ₀ hΘ hA hp₀ hQ ht).derivWithin
      (uniqueDiffWithinAt_Ioi t)]

/-- Fundamental error-splitting inequality for the right derivative of the CTMC Wasserstein error.
-/
theorem derivWithin_wassersteinVec_ctmc_le_add (hπ₀ : IsProbDist π₀) (hΘ : Θ.IsMarkovGenerator)
    (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀) (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) :
    derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ioi t) t ≤
      derivWithin (fun u : ℝ ↦
          wassersteinVec ((ctmcTransient π₀ Θ t ᵥ* NormedSpace.exp (u • Θ)) ᵥ* A)
            ((ctmcTransient π₀ Θ t ᵥ* A) ᵥ* NormedSpace.exp (u • Q))) (Set.Ioi 0) 0 +
        derivWithin (fun u : ℝ ↦
          wassersteinVec (ctmcApproxTransient π₀ Θ A t ᵥ* NormedSpace.exp (u • Q))
            (ctmcTransient p₀ Q t ᵥ* NormedSpace.exp (u • Q))) (Set.Ioi 0) 0 := by
  let W : ℝ → ℝ := fun u ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u)
  let F₁ : ℝ → ℝ := fun u ↦
    wassersteinVec ((ctmcTransient π₀ Θ t ᵥ* NormedSpace.exp (u • Θ)) ᵥ* A)
      ((ctmcTransient π₀ Θ t ᵥ* A) ᵥ* NormedSpace.exp (u • Q))
  let F₂ : ℝ → ℝ := fun u ↦
    wassersteinVec (ctmcApproxTransient π₀ Θ A t ᵥ* NormedSpace.exp (u • Q))
      (ctmcTransient p₀ Q t ᵥ* NormedSpace.exp (u • Q))
  have hπt := isProbDist_ctmcTransient hπ₀ hΘ ht
  have hpTilde_t := isProbDist_ctmcApproxTransient hπ₀ hΘ hA ht
  have hpt := isProbDist_ctmcTransient hp₀ hQ ht
  have hW_has := hasDerivWithinAt_wassersteinVec_ctmc hπ₀ hΘ hA hp₀ hQ ht
  have hF₁_has := hasDerivWithinAt_wassersteinVec_approx_Zero hπt hΘ hA hQ
  have hF₂_has := hasDerivWithinAt_wassersteinVec_exp_smul hpTilde_t hpt hQ
  have hshift_cont : ContinuousAt (fun u : ℝ ↦ t + u) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hshift : Tendsto (fun u : ℝ ↦ t + u) (𝓝[>] 0) (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hshift_cont.tendsto.mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun _ (hu : (0 : ℝ) < _) ↦ lt_add_of_pos_right t hu⟩
  have hW_sl : Tendsto (fun u : ℝ ↦ slope W t (t + u)) (𝓝[>] 0)
      (𝓝 (derivWithin W (Set.Ioi t) t)) := by
    rw [hW_has.derivWithin (uniqueDiffWithinAt_Ioi t)]
    rw [hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)] at hW_has
    exact hW_has.comp hshift
  have hF₁_sl : Tendsto (slope F₁ 0) (𝓝[>] 0) (𝓝 (derivWithin F₁ (Set.Ioi 0) 0)) := by
    rw [hF₁_has.derivWithin (uniqueDiffWithinAt_Ioi 0)]
    rw [hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)] at hF₁_has
    exact hF₁_has
  have hF₂_sl : Tendsto (slope F₂ 0) (𝓝[>] 0) (𝓝 (derivWithin F₂ (Set.Ioi 0) 0)) := by
    rw [hF₂_has.derivWithin (uniqueDiffWithinAt_Ioi 0)]
    rw [hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)] at hF₂_has
    exact hF₂_has
  have hF₁_0 : F₁ 0 = 0 := by
    simp only [F₁, zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one]
    exact wassersteinVec_self (isProbDist_vecMul_of_isStochasticMatrix hπt hA).nonneg
  have hF₂_0 : F₂ 0 = W t := by
    simp only [F₂, W, zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one]
  refine le_of_tendsto_of_tendsto hW_sl (hF₁_sl.add hF₂_sl) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  have hp₁ := isProbDist_ctmcApproxTransient hπ₀ hΘ hA (add_nonneg ht hu.le)
  have hp₂ := isProbDist_vecMul_exp_smul (isProbDist_vecMul_of_isStochasticMatrix hπt hA) hQ hu.le
  have hp₃ := isProbDist_ctmcTransient hp₀ hQ (add_nonneg ht hu.le)
  have htri : W (t + u) ≤ F₁ u + F₂ u := by
    calc
      W (t + u) ≤ wassersteinVec (ctmcApproxTransient π₀ Θ A (t + u))
          ((ctmcTransient π₀ Θ t ᵥ* A) ᵥ* NormedSpace.exp (u • Q)) +
          wassersteinVec ((ctmcTransient π₀ Θ t ᵥ* A) ᵥ* NormedSpace.exp (u • Q))
            (ctmcTransient p₀ Q (t + u)) :=
        wassersteinVec_triangle hp₁.nonneg hp₂.nonneg hp₃.nonneg
          (hp₁.sum_eq_one.trans hp₂.sum_eq_one.symm) (hp₂.sum_eq_one.trans hp₃.sum_eq_one.symm)
      _ = F₁ u + F₂ u := by rw [ctmcApproxTransient_add, ctmcTransient_add]; rfl
  simp only [slope_def_field, add_sub_cancel_left, sub_zero, hF₁_0, hF₂_0]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hu.le

end CTMCErrorDeriv

section CTMCErrorBounds
variable {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
  [Fintype S] [Nontrivial S] [DecidableEq S] [MetricSpace S]
  {π₀ : SBar → ℝ} {Θ : Matrix SBar SBar ℝ} {A : Matrix SBar S ℝ} {p₀ : S → ℝ} {Q : Matrix S S ℝ}

/-- Differential error bound using `K(Q)` (`linearRicciUpperBound Q`). -/
theorem derivWithin_wassersteinVec_ctmc_le_linearRicciUpperBound (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ioi t) t ≤
      ctmcTransient π₀ Θ t ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q) + linearRicciUpperBound Q :=
  (derivWithin_wassersteinVec_ctmc_le_add hπ₀ hΘ hA hp₀ hQ ht).trans <| add_le_add
    (derivWithin_wassersteinVec_approx_le_rowWassersteinNorm
      (isProbDist_ctmcTransient hπ₀ hΘ ht) hΘ hA hQ)
    (derivWithin_wassersteinVec_exp_smul_le_linearRicciUpperBound
      (isProbDist_ctmcApproxTransient hπ₀ hΘ hA ht) (isProbDist_ctmcTransient hp₀ hQ ht) hQ)

/-- Differential error bound using `underline{k}(Q)` (`minRicciLowerBound Q`). -/
theorem derivWithin_wassersteinVec_ctmc_le_minRicciLowerBound (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ioi t) t ≤
      ctmcTransient π₀ Θ t ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q) +
        wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) *
          (-minRicciLowerBound Q) := by
  have h2 := derivWithin_wassersteinVec_exp_smul_le_neg_minRicciLowerBound
    (isProbDist_ctmcApproxTransient hπ₀ hΘ hA ht) (isProbDist_ctmcTransient hp₀ hQ ht) hQ
  rw [mul_comm] at h2
  exact (derivWithin_wassersteinVec_ctmc_le_add hπ₀ hΘ hA hp₀ hQ ht).trans <| add_le_add
    (derivWithin_wassersteinVec_approx_le_rowWassersteinNorm
      (isProbDist_ctmcTransient hπ₀ hΘ ht) hΘ hA hQ) h2

/-- Differential error bound using `underline{κ}(Q)` (`minRicciCurvatureCTMC Q`). -/
theorem derivWithin_wassersteinVec_ctmc_le_minRicciCurvatureCTMC (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ioi t) t ≤
      ctmcTransient π₀ Θ t ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q) +
        wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) *
          (-minRicciCurvatureCTMC Q) := by
  have h2 := derivWithin_wassersteinVec_exp_smul_le_neg_minRicciCurvatureCTMC
    (isProbDist_ctmcApproxTransient hπ₀ hΘ hA ht) (isProbDist_ctmcTransient hp₀ hQ ht) hQ
  rw [mul_comm] at h2
  exact (derivWithin_wassersteinVec_ctmc_le_add hπ₀ hΘ hA hp₀ hQ ht).trans <| add_le_add
    (derivWithin_wassersteinVec_approx_le_rowWassersteinNorm
      (isProbDist_ctmcTransient hπ₀ hΘ ht) hΘ hA hQ) h2

/-- Modified matrix-norm differential error bound using `K(Q)`. -/
theorem derivWithin_wassersteinVec_ctmc_le_matrixNorm_linearRicciUpperBound [Nonempty SBar]
    (hπ₀ : IsProbDist π₀) (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A)
    (hp₀ : IsProbDist p₀) (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ioi t) t ≤
      (wassersteinMatrixNorm (Θ * A - A * Q)).toReal + linearRicciUpperBound Q :=
  (derivWithin_wassersteinVec_ctmc_le_linearRicciUpperBound hπ₀ hΘ hA hp₀ hQ ht).trans
    (add_le_add (dotProduct_rowWassersteinNorm_le_wassersteinMatrixNorm_toReal
      (isProbDist_ctmcTransient hπ₀ hΘ ht)
      (sum_row_sub_mul_eq_zero_of_isMarkovGenerator hΘ hA hQ)) le_rfl)

/-- Modified matrix-norm differential error bound using `underline{k}(Q)`. -/
theorem derivWithin_wassersteinVec_ctmc_le_matrixNorm_minRicciLowerBound [Nonempty SBar]
    (hπ₀ : IsProbDist π₀) (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A)
    (hp₀ : IsProbDist p₀) (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ioi t) t ≤
      (wassersteinMatrixNorm (Θ * A - A * Q)).toReal +
        wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) *
          (-minRicciLowerBound Q) :=
  (derivWithin_wassersteinVec_ctmc_le_minRicciLowerBound hπ₀ hΘ hA hp₀ hQ ht).trans
    (add_le_add (dotProduct_rowWassersteinNorm_le_wassersteinMatrixNorm_toReal
      (isProbDist_ctmcTransient hπ₀ hΘ ht)
      (sum_row_sub_mul_eq_zero_of_isMarkovGenerator hΘ hA hQ)) le_rfl)

/-- Central matrix-norm differential error bound for any `K_curv ≤ minRicciCurvatureCTMC Q`. -/
theorem derivWithin_wassersteinVec_ctmc_le_matrixNorm_of_le_minRicciCurvatureCTMC [Nonempty SBar]
    (hπ₀ : IsProbDist π₀) (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A)
    (hp₀ : IsProbDist p₀) (hQ : Q.IsMarkovGenerator) {K_curv : ℝ}
    (hK : K_curv ≤ minRicciCurvatureCTMC Q) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ioi t) t ≤
      (wassersteinMatrixNorm (Θ * A - A * Q)).toReal +
        wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) * (-K_curv) := by
  have hcurv := derivWithin_wassersteinVec_ctmc_le_minRicciCurvatureCTMC hπ₀ hΘ hA hp₀ hQ ht
  have hmat := dotProduct_rowWassersteinNorm_le_wassersteinMatrixNorm_toReal
    (isProbDist_ctmcTransient hπ₀ hΘ ht) (sum_row_sub_mul_eq_zero_of_isMarkovGenerator hΘ hA hQ)
  have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hK)
    (wassersteinVec_nonneg (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t))
  linarith

/-- Matrix-norm differential error bound specialized to `minRicciCurvatureCTMC Q`. -/
theorem derivWithin_wassersteinVec_ctmc_le_matrixNorm_minRicciCurvatureCTMC [Nonempty SBar]
    (hπ₀ : IsProbDist π₀) (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A)
    (hp₀ : IsProbDist p₀) (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ioi t) t ≤
      (wassersteinMatrixNorm (Θ * A - A * Q)).toReal +
        wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) *
          (-minRicciCurvatureCTMC Q) :=
  derivWithin_wassersteinVec_ctmc_le_matrixNorm_of_le_minRicciCurvatureCTMC
    hπ₀ hΘ hA hp₀ hQ le_rfl ht

end CTMCErrorBounds

section CTMCIntegratedBounds
variable {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
  [Fintype S] [Nonempty S] [DecidableEq S] [PseudoMetricSpace S]

private lemma ctmc_sub_le_intervalIntegral {π₀ : SBar → ℝ} (hπ₀ : IsProbDist π₀)
    {Θ : Matrix SBar SBar ℝ} (hΘ : Θ.IsMarkovGenerator) {A : Matrix SBar S ℝ}
    (hA : IsStochasticMatrix A) {p₀ : S → ℝ} (hp₀ : IsProbDist p₀) {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {g : ℝ → ℝ} (hg_cont : Continuous g) {t : ℝ} (ht : 0 ≤ t)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) t,
      derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ioi s) s ≤ g s) :
    wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      wassersteinVec (π₀ ᵥ* A) p₀ + ∫ s in (0 : ℝ)..t, g s := by
  let W : ℝ → ℝ := fun u ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u)
  have hW_cont : ContinuousOn W (Set.Icc 0 t) :=
    (continuousOn_wassersteinVec_ctmc hπ₀ hΘ hA hp₀ hQ).mono Set.Icc_subset_Ici_self
  have hW_dini : ∀ s ∈ Set.Ico (0 : ℝ) t, Real.lowerRightDini W s ≤ (g s : EReal) := by
    intro s hs
    have hder := hasDerivWithinAt_wassersteinVec_ctmc hπ₀ hΘ hA hp₀ hQ hs.1
    have hder' : HasDerivWithinAt W (derivWithin W (Set.Ioi s) s) (Set.Ioi s) s := by
      rw [hder.derivWithin (uniqueDiffWithinAt_Ioi s)]; exact hder
    rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hder').2, EReal.coe_le_coe_iff]
    exact hbound s hs
  have hsub := Real.sub_le_intervalIntegral_of_lowerRightDini_le ht hW_cont.lowerSemicontinuousOn
    hg_cont.continuousOn.upperSemicontinuousOn (hg_cont.intervalIntegrable 0 t) hW_dini
  have hW0 : W 0 = wassersteinVec (π₀ ᵥ* A) p₀ := by simp [W]
  linarith

private lemma continuous_dotProduct_ctmcTransient (π₀ : SBar → ℝ) (Θ : Matrix SBar SBar ℝ)
    (v : SBar → ℝ) : Continuous (fun s : ℝ ↦ ctmcTransient π₀ Θ s ⬝ᵥ v) :=
  continuous_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp (continuous_ctmcTransient π₀ Θ)).mul continuous_const

end CTMCIntegratedBounds

section CTMCIntegratedMetricBounds
variable {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]
  [Fintype S] [Nontrivial S] [DecidableEq S] [MetricSpace S]
  {π₀ : SBar → ℝ} {Θ : Matrix SBar SBar ℝ} {A : Matrix SBar S ℝ} {p₀ : S → ℝ} {Q : Matrix S S ℝ}

/-- Integrated row-norm and `K(Q)` linear error bound at time `t ≥ 0`. -/
theorem wassersteinVec_ctmc_le_integral_rowNorm_add_linearRicciUpperBound (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      wassersteinVec (π₀ ᵥ* A) p₀ +
        (∫ s in (0 : ℝ)..t, ctmcTransient π₀ Θ s ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q)) +
        t * linearRicciUpperBound Q := by
  let r : ℝ → ℝ := fun s ↦ ctmcTransient π₀ Θ s ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q)
  have hr_cont : Continuous r :=
    continuous_dotProduct_ctmcTransient π₀ Θ (rowWassersteinNorm (Θ * A - A * Q))
  have hsum_cont : Continuous (fun s ↦ r s + linearRicciUpperBound Q) :=
    hr_cont.add continuous_const
  have hle := ctmc_sub_le_intervalIntegral hπ₀ hΘ hA hp₀ hQ hsum_cont ht
    fun _ hs ↦ derivWithin_wassersteinVec_ctmc_le_linearRicciUpperBound hπ₀ hΘ hA hp₀ hQ hs.1
  have hint : ∫ s in (0 : ℝ)..t, (r s + linearRicciUpperBound Q) =
      (∫ s in (0 : ℝ)..t, r s) + t * linearRicciUpperBound Q := by
    rw [intervalIntegral.integral_add (hr_cont.intervalIntegrable 0 t) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  linarith

/-- Integrated matrix-norm and `K(Q)` linear error bound at time `t ≥ 0`. -/
theorem wassersteinVec_ctmc_le_matrixNorm_add_linearRicciUpperBound [Nonempty SBar]
    (hπ₀ : IsProbDist π₀) (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A)
    (hp₀ : IsProbDist p₀) (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      wassersteinVec (π₀ ᵥ* A) p₀ +
        t * ((wassersteinMatrixNorm (Θ * A - A * Q)).toReal + linearRicciUpperBound Q) := by
  have hle := ctmc_sub_le_intervalIntegral hπ₀ hΘ hA hp₀ hQ continuous_const ht
    fun s hs ↦ derivWithin_wassersteinVec_ctmc_le_matrixNorm_linearRicciUpperBound
      hπ₀ hΘ hA hp₀ hQ hs.1
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle

/-- Discrete-metric specialization: recovery of the total-variation error bound. -/
theorem tvDistVec_ctmc_le_of_discrete [Nonempty SBar]
    (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1) (hπ₀ : IsProbDist π₀) (hΘ : Θ.IsMarkovGenerator)
    (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀) (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) :
    tvDistVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      tvDistVec (π₀ ᵥ* A) p₀ + t * ((1 / 2 : ℝ) * linftyMatrixNorm (Θ * A - A * Q)) := by
  have hle := wassersteinVec_ctmc_le_matrixNorm_add_linearRicciUpperBound hπ₀ hΘ hA hp₀ hQ ht
  have hpTilde := isProbDist_ctmcApproxTransient hπ₀ hΘ hA ht
  have hp := isProbDist_ctmcTransient hp₀ hQ ht
  have hπA := isProbDist_vecMul_of_isStochasticMatrix hπ₀ hA
  rw [wassersteinVec_eq_tvDistVec_of_discrete hdisc hpTilde.nonneg hp.nonneg
        (hpTilde.sum_eq_one.trans hp.sum_eq_one.symm),
      wassersteinVec_eq_tvDistVec_of_discrete hdisc hπA.nonneg hp₀.nonneg
        (hπA.sum_eq_one.trans hp₀.sum_eq_one.symm),
      wassersteinMatrixNorm_toReal_eq_half_linftyMatrixNorm_of_discrete hdisc
        (sum_row_sub_mul_eq_zero_of_isMarkovGenerator hΘ hA hQ),
      linearRicciUpperBound_eq_zero_of_discrete hdisc hQ, add_zero] at hle
  exact hle

/-- Discrete-metric specialization in explicit $\ell^1$ form. -/
theorem half_l1_ctmc_le_of_discrete [Nonempty SBar]
    (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1) (hπ₀ : IsProbDist π₀) (hΘ : Θ.IsMarkovGenerator)
    (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀) (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ∑ s : S, |ctmcApproxTransient π₀ Θ A t s - ctmcTransient p₀ Q t s| ≤
      (1 / 2 : ℝ) * ∑ s : S, |(π₀ ᵥ* A) s - p₀ s| +
        t * ((1 / 2 : ℝ) * linftyMatrixNorm (Θ * A - A * Q)) := by
  simpa only [tvDistVec_apply] using tvDistVec_ctmc_le_of_discrete hdisc hπ₀ hΘ hA hp₀ hQ ht

/-- Grönwall-bound formulation of the integrated CTMC Wasserstein error growth bound for any
curvature lower bound `K_curv ≤ minRicciCurvatureCTMC Q`. -/
theorem wassersteinVec_ctmc_le_gronwallBound [Nonempty SBar] (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {K_curv : ℝ} (hK : K_curv ≤ minRicciCurvatureCTMC Q) {t : ℝ}
    (ht : 0 ≤ t) :
    wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      gronwallBound (wassersteinVec (π₀ ᵥ* A) p₀) (-K_curv)
        (wassersteinMatrixNorm (Θ * A - A * Q)).toReal t := by
  let W : ℝ → ℝ := fun u ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u)
  let W' : ℝ → ℝ := fun u ↦ derivWithin W (Set.Ioi u) u
  have hcont : ContinuousOn W (Set.Icc 0 t) :=
    (continuousOn_wassersteinVec_ctmc hπ₀ hΘ hA hp₀ hQ).mono Set.Icc_subset_Ici_self
  have hslope : ∀ x ∈ Set.Ico (0 : ℝ) t, ∀ r, W' x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (W z - W x) < r := fun x hx r hr ↦ by
    have hder_ici := hasDerivWithinAt_Ici_wassersteinVec_ctmc hπ₀ hΘ hA hp₀ hQ hx.1
    have hder_ioi := hasDerivWithinAt_wassersteinVec_ctmc hπ₀ hΘ hA hp₀ hQ hx.1
    have hder' : HasDerivWithinAt W (W' x) (Set.Ici x) x := by
      dsimp only [W']; rw [hder_ioi.derivWithin (uniqueDiffWithinAt_Ioi x)]; exact hder_ici
    simpa only [slope_def_module, smul_eq_mul] using hder'.liminf_right_slope_le hr
  have hbd : ∀ x ∈ Set.Ico (0 : ℝ) t,
      W' x ≤ (-K_curv) * W x + (wassersteinMatrixNorm (Θ * A - A * Q)).toReal := fun x hx ↦ by
    linarith [derivWithin_wassersteinVec_ctmc_le_matrixNorm_of_le_minRicciCurvatureCTMC
      hπ₀ hΘ hA hp₀ hQ hK hx.1]
  simpa only [sub_zero] using le_gronwallBound_of_liminf_deriv_right_le hcont hslope
    (by simp [W]) hbd t (Set.right_mem_Icc.mpr ht)

private lemma gronwallBound_neg_eq {δ K_curv ε t : ℝ} :
    gronwallBound δ (-K_curv) ε t =
      if K_curv ≠ 0 then (δ - ε / K_curv) * Real.exp (-K_curv * t) + ε / K_curv
      else δ + t * ε := by
  by_cases hK : K_curv = 0
  · subst hK; rw [neg_zero, gronwallBound_K0]; simp [mul_comm]
  · rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hK), ite_eq_left hK]; field_simp; ring

/-- Integrated exponential error bound for any `K_curv ≤ minRicciCurvatureCTMC Q`. -/
theorem wassersteinVec_ctmc_le_exp_of_le_minRicciCurvatureCTMC [Nonempty SBar]
    (hπ₀ : IsProbDist π₀) (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A)
    (hp₀ : IsProbDist p₀) (hQ : Q.IsMarkovGenerator) {K_curv : ℝ}
    (hK : K_curv ≤ minRicciCurvatureCTMC Q) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      if K_curv ≠ 0 then
        (wassersteinVec (π₀ ᵥ* A) p₀ - (wassersteinMatrixNorm (Θ * A - A * Q)).toReal / K_curv) *
            Real.exp (-K_curv * t) +
          (wassersteinMatrixNorm (Θ * A - A * Q)).toReal / K_curv
      else
        wassersteinVec (π₀ ᵥ* A) p₀ + t * (wassersteinMatrixNorm (Θ * A - A * Q)).toReal :=
  (wassersteinVec_ctmc_le_gronwallBound hπ₀ hΘ hA hp₀ hQ hK ht).trans_eq gronwallBound_neg_eq

/-- Integrated exponential error bound specialized to `minRicciCurvatureCTMC Q`. -/
theorem wassersteinVec_ctmc_le_exp_minRicciCurvatureCTMC [Nonempty SBar] (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      if minRicciCurvatureCTMC Q ≠ 0 then
        (wassersteinVec (π₀ ᵥ* A) p₀ -
            (wassersteinMatrixNorm (Θ * A - A * Q)).toReal / minRicciCurvatureCTMC Q) *
            Real.exp (-minRicciCurvatureCTMC Q * t) +
          (wassersteinMatrixNorm (Θ * A - A * Q)).toReal / minRicciCurvatureCTMC Q
      else
        wassersteinVec (π₀ ᵥ* A) p₀ + t * (wassersteinMatrixNorm (Θ * A - A * Q)).toReal :=
  wassersteinVec_ctmc_le_exp_of_le_minRicciCurvatureCTMC hπ₀ hΘ hA hp₀ hQ le_rfl ht

/-- Integrated exponential error bound specialized to `minRicciLowerBound Q`. -/
theorem wassersteinVec_ctmc_le_exp_minRicciLowerBound [Nonempty SBar] (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      if minRicciLowerBound Q ≠ 0 then
        (wassersteinVec (π₀ ᵥ* A) p₀ -
            (wassersteinMatrixNorm (Θ * A - A * Q)).toReal / minRicciLowerBound Q) *
            Real.exp (-minRicciLowerBound Q * t) +
          (wassersteinMatrixNorm (Θ * A - A * Q)).toReal / minRicciLowerBound Q
      else
        wassersteinVec (π₀ ᵥ* A) p₀ + t * (wassersteinMatrixNorm (Θ * A - A * Q)).toReal :=
  wassersteinVec_ctmc_le_exp_of_le_minRicciCurvatureCTMC hπ₀ hΘ hA hp₀ hQ
    (minRicciLowerBound_le_minRicciCurvatureCTMC hQ) ht

/-- Variation-of-constants (Duhamel) integral error bound keeping the transient row-norm pairing
inside the time integral, for any `K_curv ≤ minRicciCurvatureCTMC Q`. -/
theorem wassersteinVec_ctmc_le_duhamel_of_le_minRicciCurvatureCTMC (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {K_curv : ℝ} (hK : K_curv ≤ minRicciCurvatureCTMC Q) {t : ℝ}
    (ht : 0 ≤ t) :
    wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      wassersteinVec (π₀ ᵥ* A) p₀ * Real.exp (-K_curv * t) +
        ∫ s in (0 : ℝ)..t, Real.exp (-K_curv * (t - s)) *
          (ctmcTransient π₀ Θ s ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q)) := by
  let W : ℝ → ℝ := fun u ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u)
  let r : ℝ → ℝ := fun s ↦ ctmcTransient π₀ Θ s ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q)
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (K_curv * s) * W s
  let g : ℝ → ℝ := fun s ↦ Real.exp (K_curv * s) * r s
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (K_curv * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) := hexp_cont.continuousOn.mul
    ((continuousOn_wassersteinVec_ctmc hπ₀ hΘ hA hp₀ hQ).mono Set.Icc_subset_Ici_self)
  have hg_cont : Continuous g :=
    hexp_cont.mul (continuous_dotProduct_ctmcTransient π₀ Θ (rowWassersteinNorm (Θ * A - A * Q)))
  have hΦ_dini : ∀ s ∈ Set.Ico (0 : ℝ) t, Real.lowerRightDini Φ s ≤ (g s : EReal) := by
    intro s hs
    have hW_der := hasDerivWithinAt_wassersteinVec_ctmc hπ₀ hΘ hA hp₀ hQ hs.1
    have hW_der' : HasDerivWithinAt W (derivWithin W (Set.Ioi s) s) (Set.Ioi s) s := by
      rw [hW_der.derivWithin (uniqueDiffWithinAt_Ioi s)]; exact hW_der
    have hexp_der : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (K_curv * u))
        (K_curv * Real.exp (K_curv * s)) (Set.Ioi s) s :=
      (((hasDerivAt_id s).const_mul K_curv).exp.congr_deriv
        (by simp only [id_eq, mul_one]; ring)).hasDerivWithinAt
    have hcurv : derivWithin W (Set.Ioi s) s ≤ r s + W s * (-K_curv) := by
      have h1 := derivWithin_wassersteinVec_ctmc_le_minRicciCurvatureCTMC hπ₀ hΘ hA hp₀ hQ hs.1
      have h2 := mul_le_mul_of_nonneg_left (neg_le_neg hK)
        (wassersteinVec_nonneg (ctmcApproxTransient π₀ Θ A s) (ctmcTransient p₀ Q s))
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcurv (Real.exp_pos (K_curv * s)).le
    rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hexp_der.fun_mul hW_der')).2, EReal.coe_le_coe_iff]
    dsimp only [g]; linarith
  have hint_sub := Real.sub_le_intervalIntegral_of_lowerRightDini_le ht
    hΦ_cont.lowerSemicontinuousOn hg_cont.continuousOn.upperSemicontinuousOn
    (hg_cont.intervalIntegrable 0 t) hΦ_dini
  have hΦ0 : Φ 0 = wassersteinVec (π₀ ᵥ* A) p₀ := by simp [Φ, W]
  have hmul_back := mul_le_mul_of_nonneg_left (show Φ t ≤ wassersteinVec (π₀ ᵥ* A) p₀ +
    ∫ s in (0 : ℝ)..t, g s by linarith) (Real.exp_pos (-K_curv * t)).le
  have hlhs : Real.exp (-K_curv * t) * Φ t = W t := by
    dsimp only [Φ]
    rw [← mul_assoc, ← Real.exp_add, show -K_curv * t + K_curv * t = 0 by ring, Real.exp_zero,
      one_mul]
  have hrhs_int : Real.exp (-K_curv * t) * ∫ s in (0 : ℝ)..t, g s =
      ∫ s in (0 : ℝ)..t, Real.exp (-K_curv * (t - s)) * r s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hlhs, mul_add, mul_comm (Real.exp (-K_curv * t)), hrhs_int] at hmul_back
  exact hmul_back

/-- Duhamel integral error bound specialized to `minRicciCurvatureCTMC Q`. -/
theorem wassersteinVec_ctmc_le_duhamel_minRicciCurvatureCTMC (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      wassersteinVec (π₀ ᵥ* A) p₀ * Real.exp (-minRicciCurvatureCTMC Q * t) +
        ∫ s in (0 : ℝ)..t, Real.exp (-minRicciCurvatureCTMC Q * (t - s)) *
          (ctmcTransient π₀ Θ s ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q)) :=
  wassersteinVec_ctmc_le_duhamel_of_le_minRicciCurvatureCTMC hπ₀ hΘ hA hp₀ hQ le_rfl ht

/-- Duhamel integral error bound specialized to `minRicciLowerBound Q`. -/
theorem wassersteinVec_ctmc_le_duhamel_minRicciLowerBound (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      wassersteinVec (π₀ ᵥ* A) p₀ * Real.exp (-minRicciLowerBound Q * t) +
        ∫ s in (0 : ℝ)..t, Real.exp (-minRicciLowerBound Q * (t - s)) *
          (ctmcTransient π₀ Θ s ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q)) :=
  wassersteinVec_ctmc_le_duhamel_of_le_minRicciCurvatureCTMC hπ₀ hΘ hA hp₀ hQ
    (minRicciLowerBound_le_minRicciCurvatureCTMC hQ) ht

end CTMCIntegratedMetricBounds

/-! ### 3. Improved local linear error bound -/

section LocalCurvatureImprovement

/-- For any nontrivial finite type `S` and any `r : S`, `Finset.univ.erase r` is nonempty. -/
theorem univ_erase_nonempty {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S] (r : S) :
    (Finset.univ.erase r).Nonempty := by
  obtain ⟨s, hs⟩ := exists_ne r; exact ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩⟩

private lemma continuous_dotProduct_ctmcApproxTransient {SBar S : Type*} [Fintype SBar]
    [DecidableEq SBar] [Fintype S] (π₀ : SBar → ℝ) (Θ : Matrix SBar SBar ℝ)
    (A : Matrix SBar S ℝ) (v : S → ℝ) :
    Continuous (fun s : ℝ ↦ ctmcApproxTransient π₀ Θ A s ⬝ᵥ v) :=
  continuous_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp (continuous_ctmcApproxTransient π₀ Θ A)).mul continuous_const

variable {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S] [MetricSpace S]

/-- State-dependent local linear Ricci upper bound using exact CTMC Ricci curvature:
`max 0 (-min_{s ≠ r} dist r s * ricciCurvatureCTMC Q r s)`. -/
noncomputable def localExactRicciUpperBound (Q : Matrix S S ℝ) (r : S) : ℝ :=
  max 0 (-((Finset.univ.erase r).inf' (univ_erase_nonempty r) fun s ↦
    dist r s * ricciCurvatureCTMC Q r s))

theorem localExactRicciUpperBound_def (Q : Matrix S S ℝ) (r : S) :
    localExactRicciUpperBound Q r = max 0 (-((Finset.univ.erase r).inf' (univ_erase_nonempty r)
      fun s ↦ dist r s * ricciCurvatureCTMC Q r s)) := rfl

/-- `localExactRicciUpperBound Q r` is nonnegative. -/
theorem localExactRicciUpperBound_nonneg (Q : Matrix S S ℝ) (r : S) :
    0 ≤ localExactRicciUpperBound Q r := le_max_left 0 _

/-- For every `s ≠ r`, `-(dist r s * ricciCurvatureCTMC Q r s) ≤ localExactRicciUpperBound Q r`. -/
theorem neg_dist_mul_ricciCurvatureCTMC_le_localExactRicciUpperBound (Q : Matrix S S ℝ) {r s : S}
    (hsr : s ≠ r) : -(dist r s * ricciCurvatureCTMC Q r s) ≤ localExactRicciUpperBound Q r := by
  have hle := Finset.inf'_le (fun k ↦ dist r k * ricciCurvatureCTMC Q r k)
    (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩)
  rw [localExactRicciUpperBound_def]
  exact (neg_le_neg hle).trans (le_max_right 0 _)

/-- State-dependent local linear Ricci upper bound `K_loc(r)`:
`max 0 (-min_{s ≠ r} dist r s * ricciLowerBoundEntry Q r s)`. -/
noncomputable def localLinearRicciUpperBound (Q : Matrix S S ℝ) (r : S) : ℝ :=
  max 0 (-((Finset.univ.erase r).inf' (univ_erase_nonempty r) fun s ↦
    dist r s * ricciLowerBoundEntry Q r s))

theorem localLinearRicciUpperBound_def (Q : Matrix S S ℝ) (r : S) :
    localLinearRicciUpperBound Q r = max 0 (-((Finset.univ.erase r).inf' (univ_erase_nonempty r)
      fun s ↦ dist r s * ricciLowerBoundEntry Q r s)) := rfl

/-- `localLinearRicciUpperBound Q r` is nonnegative. -/
theorem localLinearRicciUpperBound_nonneg (Q : Matrix S S ℝ) (r : S) :
    0 ≤ localLinearRicciUpperBound Q r := le_max_left 0 _

/-- For every `s ≠ r`,
`-(dist r s * ricciLowerBoundEntry Q r s) ≤ localLinearRicciUpperBound Q r`. -/
theorem neg_dist_mul_ricciLowerBoundEntry_le_localLinearRicciUpperBound (Q : Matrix S S ℝ) {r s : S}
    (hsr : s ≠ r) :
    -(dist r s * ricciLowerBoundEntry Q r s) ≤ localLinearRicciUpperBound Q r := by
  have hle := Finset.inf'_le (fun k ↦ dist r k * ricciLowerBoundEntry Q r k)
    (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩)
  rw [localLinearRicciUpperBound_def]
  exact (neg_le_neg hle).trans (le_max_right 0 _)

/-- For a Markov generator `Q`, `localExactRicciUpperBound Q r ≤ localLinearRicciUpperBound Q r`. -/
theorem localExactRicciUpperBound_le_localLinearRicciUpperBound {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (r : S) :
    localExactRicciUpperBound Q r ≤ localLinearRicciUpperBound Q r := by
  rw [localExactRicciUpperBound_def, localLinearRicciUpperBound_def]
  refine max_le (le_max_left 0 _) ((neg_le_neg ?_).trans (le_max_right 0 _))
  refine Finset.le_inf' (univ_erase_nonempty r) _ fun s hs ↦ ?_
  have hne : r ≠ s := (Finset.mem_erase.mp hs).1.symm
  exact (Finset.inf'_le (fun k ↦ dist r k * ricciLowerBoundEntry Q r k) hs).trans
    (mul_le_mul_of_nonneg_left (ricciLowerBoundEntry_le_ricciCurvatureCTMC hQ (dist_pos.mpr hne))
      dist_nonneg)

/-- Each statewise constant `localLinearRicciUpperBound Q r` is bounded above by
`linearRicciUpperBound Q`. -/
theorem localLinearRicciUpperBound_le_linearRicciUpperBound (Q : Matrix S S ℝ) (r : S) :
    localLinearRicciUpperBound Q r ≤ linearRicciUpperBound Q := by
  rw [localLinearRicciUpperBound_def, linearRicciUpperBound_def]
  refine max_le (le_max_left 0 _) ((neg_le_neg ?_).trans (le_max_right 0 _))
  refine Finset.le_inf' (univ_erase_nonempty r) _ fun s hs ↦ ?_
  exact Finset.inf'_le (fun z : S × S ↦ dist z.1 z.2 * ricciLowerBoundEntry Q z.1 z.2)
    ((mem_offDiagPairs_iff r s).mpr (Finset.mem_erase.mp hs).1.symm)

/-- Under the discrete metric, `localLinearRicciUpperBound Q r = 0`. -/
theorem localLinearRicciUpperBound_eq_zero_of_discrete (hdisc : ∀ ⦃r s : S⦄, r ≠ s → dist r s = 1)
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (r : S) :
    localLinearRicciUpperBound Q r = 0 :=
  le_antisymm ((localLinearRicciUpperBound_le_linearRicciUpperBound Q r).trans_eq
    (linearRicciUpperBound_eq_zero_of_discrete hdisc hQ)) (localLinearRicciUpperBound_nonneg Q r)

/-- Improved accumulated-error derivative bound using `localExactRicciUpperBound`. -/
theorem derivWithin_wassersteinVec_exp_smul_le_localExactRicciUpperBound {p q : S → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    derivWithin (fun u : ℝ ↦
        wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)))
        (Set.Ioi 0) 0 ≤ p ⬝ᵥ localExactRicciUpperBound Q := by
  obtain ⟨γ, hγ, hγ_eq⟩ := exists_isDiscreteCoupling_wassersteinVec_eq hp.nonneg hq.nonneg
    (hp.sum_eq_one.trans hq.sum_eq_one.symm)
  refine (derivWithin_wassersteinVec_exp_smul_le_sum_ricci hp hq hQ hγ hγ_eq).trans ?_
  calc
    ∑ r : S, ∑ s ∈ Finset.univ.erase r, γ r s * dist r s * (-ricciCurvatureCTMC Q r s)
        ≤ ∑ r : S, ∑ s ∈ Finset.univ.erase r, γ r s * localExactRicciUpperBound Q r := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
          rw [mul_assoc, show dist r s * -ricciCurvatureCTMC Q r s =
              -(dist r s * ricciCurvatureCTMC Q r s) by ring]
          exact mul_le_mul_of_nonneg_left
            (neg_dist_mul_ricciCurvatureCTMC_le_localExactRicciUpperBound Q
              (Finset.mem_erase.mp hs).1) (hγ.nonneg r s)
    _ = ∑ r : S, (∑ s ∈ Finset.univ.erase r, γ r s) * localExactRicciUpperBound Q r :=
          Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul ..).symm
    _ ≤ ∑ r : S, p r * localExactRicciUpperBound Q r := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right ?_
            (localExactRicciUpperBound_nonneg Q r)
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r Finset.univ)
            fun s _ _ ↦ hγ.nonneg r s).trans_eq (hγ.sum_snd r)

/-- Improved accumulated-error derivative bound using `localLinearRicciUpperBound`. -/
theorem derivWithin_wassersteinVec_exp_smul_le_localLinearRicciUpperBound {p q : S → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    derivWithin (fun u : ℝ ↦
        wassersteinVec (p ᵥ* NormedSpace.exp (u • Q)) (q ᵥ* NormedSpace.exp (u • Q)))
        (Set.Ioi 0) 0 ≤ p ⬝ᵥ localLinearRicciUpperBound Q :=
  (derivWithin_wassersteinVec_exp_smul_le_localExactRicciUpperBound hp hq hQ).trans <|
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
      (localExactRicciUpperBound_le_localLinearRicciUpperBound hQ r) (hp.nonneg r)

/-- For any probability distribution `p`, `p ⬝ᵥ localLinearRicciUpperBound Q` improves on
`linearRicciUpperBound Q`. -/
theorem dotProduct_localLinearRicciUpperBound_le_linearRicciUpperBound {p : S → ℝ}
    (hp : IsProbDist p) (Q : Matrix S S ℝ) :
    p ⬝ᵥ localLinearRicciUpperBound Q ≤ linearRicciUpperBound Q := by
  calc
    p ⬝ᵥ localLinearRicciUpperBound Q ≤ ∑ r : S, p r * linearRicciUpperBound Q :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
        (localLinearRicciUpperBound_le_linearRicciUpperBound Q r) (hp.nonneg r)
    _ = linearRicciUpperBound Q := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

section LocalCTMC
variable {SBar : Type*} [Fintype SBar] [DecidableEq SBar]
  {π₀ : SBar → ℝ} {Θ : Matrix SBar SBar ℝ} {A : Matrix SBar S ℝ} {p₀ : S → ℝ} {Q : Matrix S S ℝ}

/-- Improved CTMC overall differential error bound using `localExactRicciUpperBound`. -/
theorem derivWithin_wassersteinVec_ctmc_le_localExactRicciUpperBound (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ioi t) t ≤
      ctmcTransient π₀ Θ t ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q) +
        ctmcApproxTransient π₀ Θ A t ⬝ᵥ localExactRicciUpperBound Q :=
  (derivWithin_wassersteinVec_ctmc_le_add hπ₀ hΘ hA hp₀ hQ ht).trans <| add_le_add
    (derivWithin_wassersteinVec_approx_le_rowWassersteinNorm
      (isProbDist_ctmcTransient hπ₀ hΘ ht) hΘ hA hQ)
    (derivWithin_wassersteinVec_exp_smul_le_localExactRicciUpperBound
      (isProbDist_ctmcApproxTransient hπ₀ hΘ hA ht) (isProbDist_ctmcTransient hp₀ hQ ht) hQ)

/-- Improved CTMC overall differential error bound using `localLinearRicciUpperBound`. -/
theorem derivWithin_wassersteinVec_ctmc_le_localLinearRicciUpperBound (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun u : ℝ ↦ wassersteinVec (ctmcApproxTransient π₀ Θ A u) (ctmcTransient p₀ Q u))
        (Set.Ioi t) t ≤
      ctmcTransient π₀ Θ t ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q) +
        ctmcApproxTransient π₀ Θ A t ⬝ᵥ localLinearRicciUpperBound Q :=
  (derivWithin_wassersteinVec_ctmc_le_add hπ₀ hΘ hA hp₀ hQ ht).trans <| add_le_add
    (derivWithin_wassersteinVec_approx_le_rowWassersteinNorm
      (isProbDist_ctmcTransient hπ₀ hΘ ht) hΘ hA hQ)
    (derivWithin_wassersteinVec_exp_smul_le_localLinearRicciUpperBound
      (isProbDist_ctmcApproxTransient hπ₀ hΘ hA ht) (isProbDist_ctmcTransient hp₀ hQ ht) hQ)

/-- Improved CTMC integrated error bound using `localExactRicciUpperBound`. -/
theorem wassersteinVec_ctmc_le_integral_localExactRicciUpperBound (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      wassersteinVec (π₀ ᵥ* A) p₀ + ∫ s in (0 : ℝ)..t,
        (ctmcTransient π₀ Θ s ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q) +
          ctmcApproxTransient π₀ Θ A s ⬝ᵥ localExactRicciUpperBound Q) := by
  have hg_cont : Continuous (fun s : ℝ ↦
      ctmcTransient π₀ Θ s ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q) +
        ctmcApproxTransient π₀ Θ A s ⬝ᵥ localExactRicciUpperBound Q) :=
    (continuous_dotProduct_ctmcTransient π₀ Θ (rowWassersteinNorm (Θ * A - A * Q))).add
      (continuous_dotProduct_ctmcApproxTransient π₀ Θ A (localExactRicciUpperBound Q))
  exact ctmc_sub_le_intervalIntegral hπ₀ hΘ hA hp₀ hQ hg_cont ht fun _ hs ↦
    derivWithin_wassersteinVec_ctmc_le_localExactRicciUpperBound hπ₀ hΘ hA hp₀ hQ hs.1

/-- Improved CTMC integrated error bound using `localLinearRicciUpperBound`. -/
theorem wassersteinVec_ctmc_le_integral_localLinearRicciUpperBound (hπ₀ : IsProbDist π₀)
    (hΘ : Θ.IsMarkovGenerator) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hQ : Q.IsMarkovGenerator) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec (ctmcApproxTransient π₀ Θ A t) (ctmcTransient p₀ Q t) ≤
      wassersteinVec (π₀ ᵥ* A) p₀ + ∫ s in (0 : ℝ)..t,
        (ctmcTransient π₀ Θ s ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q) +
          ctmcApproxTransient π₀ Θ A s ⬝ᵥ localLinearRicciUpperBound Q) := by
  have hg_cont : Continuous (fun s : ℝ ↦
      ctmcTransient π₀ Θ s ⬝ᵥ rowWassersteinNorm (Θ * A - A * Q) +
        ctmcApproxTransient π₀ Θ A s ⬝ᵥ localLinearRicciUpperBound Q) :=
    (continuous_dotProduct_ctmcTransient π₀ Θ (rowWassersteinNorm (Θ * A - A * Q))).add
      (continuous_dotProduct_ctmcApproxTransient π₀ Θ A (localLinearRicciUpperBound Q))
  exact ctmc_sub_le_intervalIntegral hπ₀ hΘ hA hp₀ hQ hg_cont ht fun _ hs ↦
    derivWithin_wassersteinVec_ctmc_le_localLinearRicciUpperBound hπ₀ hΘ hA hp₀ hQ hs.1

end LocalCTMC

end LocalCurvatureImprovement

end Papers.arxiv_2512_16634
