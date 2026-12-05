module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Weight Window Method for Global Time-Dependent Monte Carlo Particle Transport
   Calculations", arXiv:2512.19925v2, https://arxiv.org/abs/2512.19925v2, DOI:
   https://doi.org/10.1080/23324309.2026.2638248. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Papers.arxiv_2512_19925.Defs

import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-Time Discretization of the Hybrid LOSM System

Formalization of the temporal and spatial discretizations in Section 3 of Shaw and Anistratov
(`arXiv:2512.19925v2`), covering the
$\theta$-weighted semi-discrete LOSM equations, temporal truncation error bounds, finite-volume
cell/half-cell integrations backed by the canonical
`NumericalAnalysis.FiniteVolume.IntervalMesh1D` carrier, second-order spatial finite-volume
accuracy bounds, fully implicit and semi-implicit discrete HLOSM equations, and counterexamples to
printed sign and cross-section indexing discrepancies.

## Main declarations

* `paperThetaWeight_eq_thetaWeight`, `isThetaSemiDiscreteLOSM_iff`,
  `isThetaSemiDiscreteLOSM_eq_paperThetaWeight_iff`, `thetaLOSMBalanceResidual`,
  `thetaLOSMMomentResidual`, `thetaLOSMBalanceResidual_be_le`, `thetaLOSMMomentResidual_be_le`,
  `thetaLOSMBalanceResidual_cn_le`, `thetaLOSMMomentResidual_cn_le`,
  `closure_paperThetaWeight_cn_le`: $\theta$-weighted semi-discrete LOSM equations and $O(\Delta t)$
  / $O(\Delta t^2)$ truncation error bounds.
* `cellExtIdx`, `cellAvg`, `fvNodeAndAvgGrid`, `halfCellSigmaT_interior`, `halfCellSigmaT_nonneg`,
  `halfCellSigmaT_mul_halfCellWidth`, `integral_piecewiseSigmaT_halfCell`,
  `fv_balance_of_thetaSemiDiscrete`, `fv_balance_of_thetaSemiDiscrete_piecewiseQ`,
  `fv_moment_integral_of_thetaSemiDiscrete`, `fv_moment_of_thetaSemiDiscrete`,
  `fv_cellAvg_midpoint_error_le`, `fv_uniform_halfCell_centeredDiff_error_le`: finite-volume
  recalls, cell/half-cell integral derivations, and $O(\Delta x^2)$ spatial accuracy bounds.
* `DiscreteHLOSMParams.isAdmissible_of_nonneg_removal`, `DiscreteHLOSMParams.toSemiImplicit`,
  `isDiscreteHLOSMSol_iff`, `isSemiImplicitHLOSMSol_iff_toSemiImplicit`, `printedLosm1RHS`,
  `losm1_printed_sign_counterexample`, `halfCellSigmaTPrinted`,
  `halfCellSigmaT_printed_counterexample`: discrete HLOSM systems and printed-formula discrepancy
  counterexamples.

## Source correspondence

* Section 3 (`\label{sec:hybrid-ww-method}`, lines 237–300): `\eqref{theta-scheme}`,
  `\eqref{eqn:LOSM-theta-1}`, `\eqref{eqn:LOSM-theta-2}`, `\eqref{losm-disc}`, `\eqref{losm-0}`,
  `\eqref{losm-1}`, and `\eqref{losm-disc-bc}`.
* Section 3 (`\label{sec:hybrid-ww-method}`, lines 373–391): `\eqref{losm-disc-semi}`,
  `\eqref{losm-1-semi}`, and `\eqref{losm-disc-bc-semi}`.

## Formalization Notes

1. **First-moment `(\theta - 1)` flux difference sign (`\eqref{losm-1}`, `\eqref{losm-1-semi}`)**:
   Lines 273 and 384 of `arXiv:2512.19925v2` print
   `\frac{1}{3}(\phi_i^{n-1} - \phi_{i+1}^{n-1})` rather than
   `\frac{1}{3}(\phi_{i+1}^{n-1} - \phi_i^{n-1})`. Theorem `losm1_printed_sign_counterexample`
   exhibits the discrepancy on a stationary linear transport profile for both the fully implicit
   and semi-implicit formulations.
2. **Half-cell total cross section indexing (line 281)**:
   Line 281 of `arXiv:2512.19925v2` prints `\hat{\Sigma}_{t,i}^n` with `(i, i - 1)` indices
   alongside `\Delta\hat{x}_i = (\Delta x_{i+1} + \Delta x_i)/2` (line 282). `halfCellSigmaT`
   uses the adjacent `(i + 1, i)` indices matching `integral_piecewiseSigmaT_halfCell`, and
   `halfCellSigmaT_printed_counterexample` exhibits the discrepancy at `i = 1`.
-/

public section

namespace Papers.arxiv_2512_19925

open MeasureTheory Set Filter
open NumericalAnalysis.FiniteVolume
open scoped Topology Interval BigOperators Matrix

/-! ### 1. Theta-Weighted Semi-Discrete LOSM and Temporal Truncation Error -/

section ThetaSemiDiscrete

/-- Exact algebraic bridge between `paperThetaWeight` (`θ ∈ [0, 1]`) and
`NumericalAnalysis.thetaWeight` (`2 * θ - 1 ∈ [-1, 1]`). -/
theorem paperThetaWeight_eq_thetaWeight {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (a b : E) :
    paperThetaWeight θ a b = NumericalAnalysis.thetaWeight (2 * θ - 1) a b := by
  rw [paperThetaWeight_def, NumericalAnalysis.thetaWeight_def]
  have h1 : (1 + (2 * θ - 1)) / 2 = θ := by ring
  have h2 : (1 - (2 * θ - 1)) / 2 = 1 - θ := by ring
  rw [h1, h2]

@[simp, grind =] theorem paperThetaWeight_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) : paperThetaWeight 1 a b = b := by
  rw [paperThetaWeight_eq_thetaWeight]; norm_num [NumericalAnalysis.thetaWeight_one]

@[simp, grind =] theorem paperThetaWeight_inv_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) : paperThetaWeight (2 : ℝ)⁻¹ a b = (2 : ℝ)⁻¹ • (a + b) := by
  rw [paperThetaWeight_eq_thetaWeight]; norm_num [NumericalAnalysis.thetaWeight_zero]

theorem paperThetaWeight_half {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) : paperThetaWeight (1 / 2) a b = (1 / 2 : ℝ) • (a + b) := by
  simp only [one_div, paperThetaWeight_inv_two]

@[simp, grind =] theorem paperThetaWeight_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) : paperThetaWeight 0 a b = a := by
  rw [paperThetaWeight_eq_thetaWeight]; norm_num [NumericalAnalysis.thetaWeight_neg_one]

@[simp, grind =] theorem paperThetaWeight_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (a : E) : paperThetaWeight θ a a = a := by
  rw [paperThetaWeight_eq_thetaWeight, NumericalAnalysis.thetaWeight_self]

theorem paperThetaWeight_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (a₁ a₂ b₁ b₂ : E) :
    paperThetaWeight θ (a₁ + a₂) (b₁ + b₂) =
      paperThetaWeight θ a₁ b₁ + paperThetaWeight θ a₂ b₂ := by
  simp only [paperThetaWeight_eq_thetaWeight, NumericalAnalysis.thetaWeight_add]

theorem paperThetaWeight_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ c : ℝ) (a b : E) :
    paperThetaWeight θ (c • a) (c • b) = c • paperThetaWeight θ a b := by
  simp only [paperThetaWeight_eq_thetaWeight, NumericalAnalysis.thetaWeight_smul]

theorem isThetaSemiDiscreteLOSM_iff (S : Set ℝ) (v dt θ : ℝ)
    (σtPrev σtCurr σsPrev σsCurr σfPrev σfCurr νfPrev νfCurr qPrev qCurr : ℝ → ℝ)
    (φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr : ℝ → ℝ) :
    IsThetaSemiDiscreteLOSM S v dt θ σtPrev σtCurr σsPrev σsCurr σfPrev σfCurr νfPrev νfCurr
        qPrev qCurr φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr ↔
      (∀ x ∈ S, (1 / (v * dt)) * (φCurr x - φPrev x) +
          θ * (JxCurr x + (σtCurr x - σsCurr x - νfCurr x * σfCurr x) * φCurr x) =
        θ * qCurr x + (θ - 1) *
          (JxPrev x + (σtPrev x - σsPrev x - νfPrev x * σfPrev x) * φPrev x - qPrev x)) ∧
      (∀ x ∈ S, (1 / (v * dt)) * (JCurr x - JPrev x) +
          θ * ((1 / 3) * φxCurr x + σtCurr x * JCurr x) =
        θ * FxCurr x + (θ - 1) * ((1 / 3) * φxPrev x + σtPrev x * JPrev x - FxPrev x)) :=
  ⟨fun h ↦ ⟨h.balance, h.moment⟩, fun ⟨hb, hm⟩ ↦ ⟨hb, hm⟩⟩

/-- Equivalent formulation of `IsThetaSemiDiscreteLOSM` using `paperThetaWeight`. -/
theorem isThetaSemiDiscreteLOSM_eq_paperThetaWeight_iff (S : Set ℝ) (v dt θ : ℝ)
    (σtPrev σtCurr σsPrev σsCurr σfPrev σfCurr νfPrev νfCurr qPrev qCurr : ℝ → ℝ)
    (φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr : ℝ → ℝ) :
    IsThetaSemiDiscreteLOSM S v dt θ σtPrev σtCurr σsPrev σsCurr σfPrev σfCurr νfPrev νfCurr
        qPrev qCurr φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr ↔
      (∀ x ∈ S, (1 / (v * dt)) * (φCurr x - φPrev x) + paperThetaWeight θ
          (JxPrev x + (σtPrev x - σsPrev x - νfPrev x * σfPrev x) * φPrev x)
          (JxCurr x + (σtCurr x - σsCurr x - νfCurr x * σfCurr x) * φCurr x) =
        paperThetaWeight θ (qPrev x) (qCurr x)) ∧
      (∀ x ∈ S, (1 / (v * dt)) * (JCurr x - JPrev x) + paperThetaWeight θ
          ((1 / 3) * φxPrev x + σtPrev x * JPrev x)
          ((1 / 3) * φxCurr x + σtCurr x * JCurr x) =
        paperThetaWeight θ (FxPrev x) (FxCurr x)) := by
  rw [isThetaSemiDiscreteLOSM_iff]
  simp only [paperThetaWeight_def, smul_eq_mul]
  constructor <;> rintro ⟨hb, hm⟩ <;>
    exact ⟨fun x hx ↦ by linarith [hb x hx], fun x hx ↦ by linarith [hm x hx]⟩

/-- Pointwise $\theta$-semi-discrete balance truncation residual over `[t₀, t₀ + dt]` at `x`. -/
noncomputable def thetaLOSMBalanceResidual (P : TransportProblem) (φ J_x : ℝ → ℝ → ℝ)
    (θ t₀ dt x : ℝ) : ℝ :=
  (1 / (P.v * dt)) * (φ x (t₀ + dt) - φ x t₀) + paperThetaWeight θ
      (J_x x t₀ + (P.sigmaT x t₀ - P.sigmaS x t₀ - P.nuF x t₀ * P.sigmaF x t₀) * φ x t₀)
      (J_x x (t₀ + dt) + (P.sigmaT x (t₀ + dt) - P.sigmaS x (t₀ + dt) -
        P.nuF x (t₀ + dt) * P.sigmaF x (t₀ + dt)) * φ x (t₀ + dt)) -
    paperThetaWeight θ (P.q x t₀) (P.q x (t₀ + dt))

theorem thetaLOSMBalanceResidual_def (P : TransportProblem) (φ J_x : ℝ → ℝ → ℝ)
    (θ t₀ dt x : ℝ) :
    thetaLOSMBalanceResidual P φ J_x θ t₀ dt x =
      (1 / (P.v * dt)) * (φ x (t₀ + dt) - φ x t₀) + paperThetaWeight θ
          (J_x x t₀ + (P.sigmaT x t₀ - P.sigmaS x t₀ - P.nuF x t₀ * P.sigmaF x t₀) * φ x t₀)
          (J_x x (t₀ + dt) + (P.sigmaT x (t₀ + dt) - P.sigmaS x (t₀ + dt) -
            P.nuF x (t₀ + dt) * P.sigmaF x (t₀ + dt)) * φ x (t₀ + dt)) -
        paperThetaWeight θ (P.q x t₀) (P.q x (t₀ + dt)) := by rfl

/-- Pointwise $\theta$-semi-discrete first-moment truncation residual over `[t₀, t₀ + dt]` at `x`.
-/
noncomputable def thetaLOSMMomentResidual (P : TransportProblem) (F φ_x J : ℝ → ℝ → ℝ)
    (θ t₀ dt x : ℝ) : ℝ :=
  (1 / (P.v * dt)) * (J x (t₀ + dt) - J x t₀) + paperThetaWeight θ
      ((1 / 3) * φ_x x t₀ + P.sigmaT x t₀ * J x t₀)
      ((1 / 3) * φ_x x (t₀ + dt) + P.sigmaT x (t₀ + dt) * J x (t₀ + dt)) -
    paperThetaWeight θ (deriv (fun y ↦ F y t₀) x) (deriv (fun y ↦ F y (t₀ + dt)) x)

theorem thetaLOSMMomentResidual_def (P : TransportProblem) (F φ_x J : ℝ → ℝ → ℝ)
    (θ t₀ dt x : ℝ) :
    thetaLOSMMomentResidual P F φ_x J θ t₀ dt x =
      (1 / (P.v * dt)) * (J x (t₀ + dt) - J x t₀) + paperThetaWeight θ
          ((1 / 3) * φ_x x t₀ + P.sigmaT x t₀ * J x t₀)
          ((1 / 3) * φ_x x (t₀ + dt) + P.sigmaT x (t₀ + dt) * J x (t₀ + dt)) -
        paperThetaWeight θ (deriv (fun y ↦ F y t₀) x) (deriv (fun y ↦ F y (t₀ + dt)) x) := by rfl

theorem isThetaSemiDiscreteLOSM_iff_residuals_zero (P : TransportProblem)
    (F φ φ_x J J_x : ℝ → ℝ → ℝ) (S : Set ℝ) (dt θ t₀ : ℝ) :
    IsThetaSemiDiscreteLOSM S P.v dt θ
        (fun x ↦ P.sigmaT x t₀) (fun x ↦ P.sigmaT x (t₀ + dt))
        (fun x ↦ P.sigmaS x t₀) (fun x ↦ P.sigmaS x (t₀ + dt))
        (fun x ↦ P.sigmaF x t₀) (fun x ↦ P.sigmaF x (t₀ + dt))
        (fun x ↦ P.nuF x t₀) (fun x ↦ P.nuF x (t₀ + dt))
        (fun x ↦ P.q x t₀) (fun x ↦ P.q x (t₀ + dt))
        (fun x ↦ φ x t₀) (fun x ↦ φ x (t₀ + dt)) (fun x ↦ J x t₀) (fun x ↦ J x (t₀ + dt))
        (fun x ↦ J_x x t₀) (fun x ↦ J_x x (t₀ + dt)) (fun x ↦ φ_x x t₀) (fun x ↦ φ_x x (t₀ + dt))
        (fun x ↦ deriv (fun y ↦ F y t₀) x) (fun x ↦ deriv (fun y ↦ F y (t₀ + dt)) x) ↔
      (∀ x ∈ S, thetaLOSMBalanceResidual P φ J_x θ t₀ dt x = 0 ∧
        thetaLOSMMomentResidual P F φ_x J θ t₀ dt x = 0) := by
  rw [isThetaSemiDiscreteLOSM_eq_paperThetaWeight_iff]
  simp only [thetaLOSMBalanceResidual_def, thetaLOSMMomentResidual_def, sub_eq_zero, forall_and]

private lemma be_res_abs_le {g : ℝ → ℝ} {v t₀ dt M₂ : ℝ} (hv : 0 < v) (hdt : 0 < dt)
    (hg : ContDiffOn ℝ 2 g (Set.Icc t₀ (t₀ + dt))) (hdiff : DifferentiableAt ℝ g (t₀ + dt))
    (hM₂ : ∀ s ∈ Set.Icc t₀ (t₀ + dt), |iteratedDeriv 2 g s| ≤ M₂) :
    |(1 / v) * ((g (t₀ + dt) - g t₀) / dt - deriv g (t₀ + dt))| ≤ (1 / (2 * v)) * M₂ * dt := by
  rw [abs_mul, abs_of_pos (div_pos one_pos hv)]
  have hbe := NumericalAnalysis.abs_diffQuot_sub_deriv_backwardEuler_le hdt hg hdiff hM₂
  calc (1 / v) * |(g (t₀ + dt) - g t₀) / dt - deriv g (t₀ + dt)|
      ≤ (1 / v) * ((1 / 2) * M₂ * dt) := mul_le_mul_of_nonneg_left hbe (div_pos one_pos hv).le
    _ = (1 / (2 * v)) * M₂ * dt := by ring

private lemma cn_res_abs_le {g : ℝ → ℝ} {v t₀ dt M₃ : ℝ} (hv : 0 < v) (hdt : 0 < dt)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ (t₀ + dt) ⊆ U) (hg : ContDiffOn ℝ 3 g U)
    (hM₃ : ∀ s ∈ Set.Icc t₀ (t₀ + dt), |iteratedDeriv 3 g s| ≤ M₃) :
    |(1 / v) * (((g (t₀ + dt) - g t₀) / dt - deriv g (t₀ + dt / 2)) -
      (NumericalAnalysis.thetaWeight 0 (deriv g t₀) (deriv g (t₀ + dt)) -
        deriv g (t₀ + dt / 2)))| ≤ (1 / (6 * v)) * M₃ * dt ^ 2 := by
  have hcn := NumericalAnalysis.abs_diffQuot_sub_deriv_crankNicolson_le hdt (hg.mono hsub) hM₃
  have hderiv : ContDiffOn ℝ 2 (deriv g) (Set.Icc t₀ (t₀ + dt)) :=
    (hg.deriv_of_isOpen hU (by norm_num)).mono hsub
  have hM₂ : ∀ s ∈ Set.Icc (t₀ + (0 : ℕ) * dt) (t₀ + ((0 + 1 : ℕ) : ℝ) * dt),
      |iteratedDeriv 2 (deriv g) s| ≤ M₃ := fun s hs ↦ by
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul] at hs
    rw [← iteratedDeriv_succ']; exact hM₃ s hs
  have htw := NumericalAnalysis.abs_thetaWeight_sub_eval_le
    (θ := 0) (n := 0) ⟨by norm_num, by norm_num⟩ hdt.le (by simpa using hderiv) hM₂
  have htime : NumericalAnalysis.thetaTime t₀ dt 0 0 = t₀ + dt / 2 := by
    rw [NumericalAnalysis.thetaTime_zero]; ring
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul, htime] at htw
  rw [abs_mul, abs_of_pos (div_pos one_pos hv)]
  calc (1 / v) * |((g (t₀ + dt) - g t₀) / dt - deriv g (t₀ + dt / 2)) -
          (NumericalAnalysis.thetaWeight 0 (deriv g t₀) (deriv g (t₀ + dt)) -
            deriv g (t₀ + dt / 2))|
      ≤ (1 / v) * ((1 / 24) * M₃ * dt ^ 2 + ((1 - 0 ^ 2) / 8) * M₃ * dt ^ 2) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hcn htw))
          (div_pos one_pos hv).le
    _ = (1 / (6 * v)) * M₃ * dt ^ 2 := by ring

/-- First-order `O(Δt)` Backward Euler (`θ = 1`) temporal truncation error bound for the
semi-discrete LOSM balance equation. -/
theorem thetaLOSMBalanceResidual_be_le {P : TransportProblem} {F : ℝ → ℝ → ℝ}
    {PL PR : ℝ → ℝ} {φ φ_t φ_x J J_t J_x : ℝ → ℝ → ℝ}
    (hlosm : IsClassicalLOSMSol P F PL PR φ φ_t φ_x J J_t J_x) (hv : 0 < P.v)
    {x t₀ dt Mφ₂ : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht₀ : 0 ≤ t₀) (hdt : 0 < dt)
    (hφ : ContDiffOn ℝ 2 (fun s ↦ φ x s) (Set.Icc t₀ (t₀ + dt)))
    (hMφ₂ : ∀ s ∈ Set.Icc t₀ (t₀ + dt), |iteratedDeriv 2 (fun r ↦ φ x r) s| ≤ Mφ₂) :
    |thetaLOSMBalanceResidual P φ J_x 1 t₀ dt x| ≤ (1 / (2 * P.v)) * Mφ₂ * dt := by
  have ht1 : 0 ≤ t₀ + dt := add_nonneg ht₀ hdt.le
  have hd := (hlosm.phi_hasDerivAt_t x hx (t₀ + dt) ht1).deriv
  have hbal := hlosm.balance x hx (t₀ + dt) ht1
  have hres : thetaLOSMBalanceResidual P φ J_x 1 t₀ dt x =
      (1 / P.v) * ((φ x (t₀ + dt) - φ x t₀) / dt - deriv (fun s ↦ φ x s) (t₀ + dt)) := by
    rw [thetaLOSMBalanceResidual_def, paperThetaWeight_one, paperThetaWeight_one, hd]
    have hA : (1 / (P.v * dt)) * (φ x (t₀ + dt) - φ x t₀) +
        (J_x x (t₀ + dt) + (P.sigmaT x (t₀ + dt) - P.sigmaS x (t₀ + dt) -
          P.nuF x (t₀ + dt) * P.sigmaF x (t₀ + dt)) * φ x (t₀ + dt)) - P.q x (t₀ + dt) =
        (1 / (P.v * dt)) * (φ x (t₀ + dt) - φ x t₀) - (1 / P.v) * φ_t x (t₀ + dt) := by linarith
    rw [hA]; field_simp [hv.ne', hdt.ne']
  rw [hres]
  exact be_res_abs_le hv hdt hφ (hlosm.phi_hasDerivAt_t x hx (t₀ + dt) ht1).differentiableAt hMφ₂

/-- First-order `O(Δt)` Backward Euler (`θ = 1`) temporal truncation error bound for the
semi-discrete LOSM first-moment equation. -/
theorem thetaLOSMMomentResidual_be_le {P : TransportProblem} {F : ℝ → ℝ → ℝ}
    {PL PR : ℝ → ℝ} {φ φ_t φ_x J J_t J_x : ℝ → ℝ → ℝ}
    (hlosm : IsClassicalLOSMSol P F PL PR φ φ_t φ_x J J_t J_x) (hv : 0 < P.v)
    {x t₀ dt MJ₂ : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht₀ : 0 ≤ t₀) (hdt : 0 < dt)
    (hJ : ContDiffOn ℝ 2 (fun s ↦ J x s) (Set.Icc t₀ (t₀ + dt)))
    (hMJ₂ : ∀ s ∈ Set.Icc t₀ (t₀ + dt), |iteratedDeriv 2 (fun r ↦ J x r) s| ≤ MJ₂) :
    |thetaLOSMMomentResidual P F φ_x J 1 t₀ dt x| ≤ (1 / (2 * P.v)) * MJ₂ * dt := by
  have ht1 : 0 ≤ t₀ + dt := add_nonneg ht₀ hdt.le
  have hd := (hlosm.j_hasDerivAt_t x hx (t₀ + dt) ht1).deriv
  have hmom := hlosm.moment x hx (t₀ + dt) ht1
  have hres : thetaLOSMMomentResidual P F φ_x J 1 t₀ dt x =
      (1 / P.v) * ((J x (t₀ + dt) - J x t₀) / dt - deriv (fun s ↦ J x s) (t₀ + dt)) := by
    rw [thetaLOSMMomentResidual_def, paperThetaWeight_one, paperThetaWeight_one, hd]
    have hA : (1 / (P.v * dt)) * (J x (t₀ + dt) - J x t₀) +
        ((1 / 3) * φ_x x (t₀ + dt) + P.sigmaT x (t₀ + dt) * J x (t₀ + dt)) -
          deriv (fun y ↦ F y (t₀ + dt)) x =
        (1 / (P.v * dt)) * (J x (t₀ + dt) - J x t₀) - (1 / P.v) * J_t x (t₀ + dt) := by linarith
    rw [hA]; field_simp [hv.ne', hdt.ne']
  rw [hres]
  exact be_res_abs_le hv hdt hJ (hlosm.j_hasDerivAt_t x hx (t₀ + dt) ht1).differentiableAt hMJ₂

/-- Second-order `O(Δt^2)` Crank–Nicolson (`θ = 1/2`) temporal truncation error bound for the
semi-discrete LOSM balance equation. -/
theorem thetaLOSMBalanceResidual_cn_le {P : TransportProblem} {F : ℝ → ℝ → ℝ}
    {PL PR : ℝ → ℝ} {φ φ_t φ_x J J_t J_x : ℝ → ℝ → ℝ}
    (hlosm : IsClassicalLOSMSol P F PL PR φ φ_t φ_x J J_t J_x) (hv : 0 < P.v)
    {x t₀ dt Mφ₃ : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht₀ : 0 ≤ t₀) (hdt : 0 < dt)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ (t₀ + dt) ⊆ U)
    (hφ : ContDiffOn ℝ 3 (fun s ↦ φ x s) U)
    (hMφ₃ : ∀ s ∈ Set.Icc t₀ (t₀ + dt), |iteratedDeriv 3 (fun r ↦ φ x r) s| ≤ Mφ₃) :
    |thetaLOSMBalanceResidual P φ J_x (1 / 2) t₀ dt x| ≤ (1 / (6 * P.v)) * Mφ₃ * dt ^ 2 := by
  have ht1 : 0 ≤ t₀ + dt := by linarith
  have hd0 := (hlosm.phi_hasDerivAt_t x hx t₀ ht₀).deriv
  have hd1 := (hlosm.phi_hasDerivAt_t x hx (t₀ + dt) ht1).deriv
  have hbal0 := hlosm.balance x hx t₀ ht₀
  have hbal1 := hlosm.balance x hx (t₀ + dt) ht1
  have hrewrite : thetaLOSMBalanceResidual P φ J_x (1 / 2) t₀ dt x =
      (1 / P.v) * (((φ x (t₀ + dt) - φ x t₀) / dt - deriv (fun s ↦ φ x s) (t₀ + dt / 2)) -
        (NumericalAnalysis.thetaWeight 0 (deriv (fun s ↦ φ x s) t₀)
          (deriv (fun s ↦ φ x s) (t₀ + dt)) - deriv (fun s ↦ φ x s) (t₀ + dt / 2))) := by
    rw [thetaLOSMBalanceResidual_def]
    simp only [paperThetaWeight_half, NumericalAnalysis.thetaWeight_zero, smul_eq_mul, hd0, hd1]
    have hA : (1 / (P.v * dt)) * (φ x (t₀ + dt) - φ x t₀) + (1 / 2) *
          ((J_x x t₀ + (P.sigmaT x t₀ - P.sigmaS x t₀ - P.nuF x t₀ * P.sigmaF x t₀) * φ x t₀) +
            (J_x x (t₀ + dt) + (P.sigmaT x (t₀ + dt) - P.sigmaS x (t₀ + dt) -
              P.nuF x (t₀ + dt) * P.sigmaF x (t₀ + dt)) * φ x (t₀ + dt))) -
          (1 / 2) * (P.q x t₀ + P.q x (t₀ + dt)) =
        (1 / (P.v * dt)) * (φ x (t₀ + dt) - φ x t₀) -
          (1 / 2) * ((1 / P.v) * φ_t x t₀ + (1 / P.v) * φ_t x (t₀ + dt)) := by linarith
    rw [hA]; field_simp [hv.ne', hdt.ne']; ring
  rw [hrewrite]; exact cn_res_abs_le hv hdt hU hsub hφ hMφ₃

/-- Second-order `O(Δt^2)` Crank–Nicolson (`θ = 1/2`) temporal truncation error bound for the
semi-discrete LOSM first-moment equation. -/
theorem thetaLOSMMomentResidual_cn_le {P : TransportProblem} {F : ℝ → ℝ → ℝ}
    {PL PR : ℝ → ℝ} {φ φ_t φ_x J J_t J_x : ℝ → ℝ → ℝ}
    (hlosm : IsClassicalLOSMSol P F PL PR φ φ_t φ_x J J_t J_x) (hv : 0 < P.v)
    {x t₀ dt MJ₃ : ℝ} (hx : x ∈ Set.Icc 0 P.X) (ht₀ : 0 ≤ t₀) (hdt : 0 < dt)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc t₀ (t₀ + dt) ⊆ U)
    (hJ : ContDiffOn ℝ 3 (fun s ↦ J x s) U)
    (hMJ₃ : ∀ s ∈ Set.Icc t₀ (t₀ + dt), |iteratedDeriv 3 (fun r ↦ J x r) s| ≤ MJ₃) :
    |thetaLOSMMomentResidual P F φ_x J (1 / 2) t₀ dt x| ≤ (1 / (6 * P.v)) * MJ₃ * dt ^ 2 := by
  have ht1 : 0 ≤ t₀ + dt := by linarith
  have hd0 := (hlosm.j_hasDerivAt_t x hx t₀ ht₀).deriv
  have hd1 := (hlosm.j_hasDerivAt_t x hx (t₀ + dt) ht1).deriv
  have hmom0 := hlosm.moment x hx t₀ ht₀
  have hmom1 := hlosm.moment x hx (t₀ + dt) ht1
  have hrewrite : thetaLOSMMomentResidual P F φ_x J (1 / 2) t₀ dt x =
      (1 / P.v) * (((J x (t₀ + dt) - J x t₀) / dt - deriv (fun s ↦ J x s) (t₀ + dt / 2)) -
        (NumericalAnalysis.thetaWeight 0 (deriv (fun s ↦ J x s) t₀)
          (deriv (fun s ↦ J x s) (t₀ + dt)) - deriv (fun s ↦ J x s) (t₀ + dt / 2))) := by
    rw [thetaLOSMMomentResidual_def]
    simp only [paperThetaWeight_half, NumericalAnalysis.thetaWeight_zero, smul_eq_mul, hd0, hd1]
    have hA : (1 / (P.v * dt)) * (J x (t₀ + dt) - J x t₀) + (1 / 2) *
          (((1 / 3) * φ_x x t₀ + P.sigmaT x t₀ * J x t₀) +
            ((1 / 3) * φ_x x (t₀ + dt) + P.sigmaT x (t₀ + dt) * J x (t₀ + dt))) -
          (1 / 2) * (deriv (fun y ↦ F y t₀) x + deriv (fun y ↦ F y (t₀ + dt)) x) =
        (1 / (P.v * dt)) * (J x (t₀ + dt) - J x t₀) -
          (1 / 2) * ((1 / P.v) * J_t x t₀ + (1 / P.v) * J_t x (t₀ + dt)) := by linarith
    rw [hA]; field_simp [hv.ne', hdt.ne']; ring
  rw [hrewrite]; exact cn_res_abs_le hv hdt hU hsub hJ hMJ₃

/-- Second-order Crank–Nicolson (`θ = 1/2`) midpoint approximation bound for any $C^2$-in-time
scalar closure function `F`. -/
theorem closure_paperThetaWeight_cn_le {F : ℝ → ℝ} {t₀ dt MF₂ : ℝ} (hdt : 0 ≤ dt)
    (hF : ContDiffOn ℝ 2 F (Set.Icc t₀ (t₀ + dt)))
    (hMF₂ : ∀ s ∈ Set.Icc t₀ (t₀ + dt), |iteratedDeriv 2 F s| ≤ MF₂) :
    |paperThetaWeight (1 / 2) (F t₀) (F (t₀ + dt)) - F (t₀ + dt / 2)| ≤
      (1 / 8) * MF₂ * dt ^ 2 := by
  rw [paperThetaWeight_eq_thetaWeight]
  have h1 : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  rw [h1]
  simpa [NumericalAnalysis.thetaTime_zero] using NumericalAnalysis.abs_thetaWeight_sub_eval_le
    (θ := 0) (n := 0) ⟨by norm_num, by norm_num⟩ hdt (by simpa using hF) (by simpa using hMF₂)

end ThetaSemiDiscrete

/-! ### 2. Spatial Finite-Volume Mesh Recalls, Cell Averages, and Half-Cell Integration -/

section SpatialMeshAndFV

noncomputable section

/-- Paper-scoped alias for `NumericalAnalysis.FiniteVolume.cellExtIdx`. -/
abbrev cellExtIdx {I : ℕ} (k : Fin I) : Fin (I + 2) :=
  NumericalAnalysis.FiniteVolume.cellExtIdx k

/-- Paper-scoped alias for `NumericalAnalysis.FiniteVolume.intervalCellAvg`. -/
abbrev cellAvg (x₀ x₁ : ℝ) (f : ℝ → ℝ) : ℝ :=
  NumericalAnalysis.FiniteVolume.intervalCellAvg x₀ x₁ f

/-- Paper-scoped alias for `NumericalAnalysis.FiniteVolume.fvNodeAndAvgGrid`. -/
abbrev fvNodeAndAvgGrid {I : ℕ} [NeZero I] (m : SpatialMesh I) (f : ℝ → ℝ) : Fin (I + 2) → ℝ :=
  NumericalAnalysis.FiniteVolume.fvNodeAndAvgGrid m f

/-- Paper-scoped recall of `NumericalAnalysis.FiniteVolume.intervalCellAvg_def`. -/
theorem cellAvg_def (x₀ x₁ : ℝ) (f : ℝ → ℝ) :
    cellAvg x₀ x₁ f = (1 / (x₁ - x₀)) * ∫ x in x₀..x₁, f x :=
  intervalCellAvg_def x₀ x₁ f

/-- Paper-scoped recall of `NumericalAnalysis.FiniteVolume.intervalCellAvg_affine`. -/
theorem cellAvg_affine {x₀ x₁ : ℝ} (h : x₀ ≠ x₁) (a b : ℝ) :
    cellAvg x₀ x₁ (fun x ↦ a * x + b) = a * ((x₀ + x₁) / 2) + b :=
  intervalCellAvg_affine h a b

private lemma halfCellSigmaT_eq_halfCellAvg {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (σt : Fin I → ℝ) (i : Fin (I + 1)) :
    halfCellSigmaT m σt i = halfCellAvg m σt i := by
  rw [halfCellSigmaT_def, halfCellAvg_def]

/-- Paper-scoped recall of `NumericalAnalysis.FiniteVolume.halfCellAvg_interior`. -/
theorem halfCellSigmaT_interior {I : ℕ} [NeZero I] (m : SpatialMesh I) (σt : Fin I → ℝ)
    {i : Fin (I + 1)} (h0 : 0 < i.1) (hI : i.1 < I) :
    halfCellSigmaT m σt i =
      (σt ⟨i.1, hI⟩ * m.cellWidth ⟨i.1, hI⟩ +
        σt ⟨i.1 - 1, by omega⟩ * m.cellWidth ⟨i.1 - 1, by omega⟩) /
        (m.cellWidth ⟨i.1, hI⟩ + m.cellWidth ⟨i.1 - 1, by omega⟩) := by
  rw [halfCellSigmaT_eq_halfCellAvg]
  exact halfCellAvg_interior m σt h0 hI

/-- Paper-scoped recall of `NumericalAnalysis.FiniteVolume.halfCellAvg_nonneg`. -/
theorem halfCellSigmaT_nonneg {I : ℕ} [NeZero I] (m : SpatialMesh I) {σt : Fin I → ℝ}
    (hσ : ∀ k, 0 ≤ σt k) (i : Fin (I + 1)) : 0 ≤ halfCellSigmaT m σt i := by
  rw [halfCellSigmaT_eq_halfCellAvg]
  exact halfCellAvg_nonneg m hσ i

/-- Paper-scoped recall of `NumericalAnalysis.FiniteVolume.halfCellAvg_mul_halfCellWidth`. -/
theorem halfCellSigmaT_mul_halfCellWidth {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (σt : Fin I → ℝ) (i : Fin (I + 1)) :
    halfCellSigmaT m σt i * m.halfCellWidth i =
      (rightCellCoeff σt i * m.rightCellWidth i + leftCellCoeff σt i * m.leftCellWidth i) / 2 := by
  rw [halfCellSigmaT_eq_halfCellAvg]
  exact halfCellAvg_mul_halfCellWidth m σt i

/-- Exact integral identity for the repaired half-cell cross section over
`[halfCellLeft i, halfCellRight i]`, recalling `integral_piecewiseConst_halfCell`. -/
theorem integral_piecewiseSigmaT_halfCell {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (σt : Fin I → ℝ) (sigT : ℝ → ℝ)
    (hsigT : ∀ k : Fin I, ∀ x ∈ Set.Ioo (m.x k.castSucc) (m.x k.succ), sigT x = σt k)
    (i : Fin (I + 1)) :
    ∫ x in m.halfCellLeft i..m.halfCellRight i, sigT x =
      halfCellSigmaT m σt i * m.halfCellWidth i := by
  rw [halfCellSigmaT_eq_halfCellAvg]
  exact integral_piecewiseConst_halfCell m σt sigT hsigT i

/-- Printed half-cell total cross section formula using `(i, i - 1)` indices. -/
def halfCellSigmaTPrinted {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (σt : Fin I → ℝ) (i : Fin (I + 1)) : ℝ :=
  (leftCellCoeff σt i * m.leftCellWidth i +
    (if h : 1 < i.1 then σt ⟨i.1 - 2, by omega⟩ else 0) *
      (if h : 1 < i.1 then m.cellWidth ⟨i.1 - 2, by omega⟩ else 0)) /
    (m.leftCellWidth i + if h : 1 < i.1 then m.cellWidth ⟨i.1 - 2, by omega⟩ else 0)

theorem halfCellSigmaTPrinted_def {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (σt : Fin I → ℝ) (i : Fin (I + 1)) :
    halfCellSigmaTPrinted m σt i = (leftCellCoeff σt i * m.leftCellWidth i +
        (if h : 1 < i.1 then σt ⟨i.1 - 2, by omega⟩ else 0) *
          (if h : 1 < i.1 then m.cellWidth ⟨i.1 - 2, by omega⟩ else 0)) /
        (m.leftCellWidth i + if h : 1 < i.1 then m.cellWidth ⟨i.1 - 2, by omega⟩ else 0) := by
  rfl

/-- Explicit counterexample to the printed half-cell cross section formula at interior edge `i = 1`
separating cells with `\Sigma_t = 1` and `\Sigma_t = 2`. -/
theorem halfCellSigmaT_printed_counterexample :
    let m : SpatialMesh 2 := IntervalMesh1D.uniform 0 2 (by norm_num) 2
    let σt : Fin 2 → ℝ := ![1, 2]; let sigT : ℝ → ℝ := fun x ↦ if x < 1 then 1 else 2
    halfCellSigmaTPrinted m σt 1 = 1 ∧ halfCellSigmaT m σt 1 = 3 / 2 ∧
      halfCellSigmaTPrinted m σt 1 ≠ halfCellSigmaT m σt 1 ∧
      (∫ x in m.halfCellLeft 1..m.halfCellRight 1, sigT x) =
        halfCellSigmaT m σt 1 * m.halfCellWidth 1 ∧
      (∫ x in m.halfCellLeft 1..m.halfCellRight 1, sigT x) ≠
        halfCellSigmaTPrinted m σt 1 * m.halfCellWidth 1 := by
  intro m σt sigT
  have hw0 : m.cellWidth 0 = 1 := by rw [IntervalMesh1D.uniform_cellWidth]; norm_num
  have hw1 : m.cellWidth 1 = 1 := by rw [IntervalMesh1D.uniform_cellWidth]; norm_num
  have hpr : halfCellSigmaTPrinted m σt 1 = 1 := by
    have hl : leftCellCoeff σt 1 = 1 := by simp [leftCellCoeff_def, σt]
    have hlw : m.leftCellWidth 1 = 1 := by simpa using (m.leftCellWidth_succ 0).trans hw0
    simp [halfCellSigmaTPrinted_def, hl, hlw]
  have hrep : halfCellSigmaT m σt 1 = 3 / 2 := by
    rw [halfCellSigmaT_interior m σt (by norm_num) (by norm_num)]; norm_num [σt, hw0, hw1]
  have hint : (∫ x in m.halfCellLeft 1..m.halfCellRight 1, sigT x) =
      halfCellSigmaT m σt 1 * m.halfCellWidth 1 := by
    refine integral_piecewiseSigmaT_halfCell m σt sigT (fun k x hx ↦ ?_) 1
    fin_cases k
    · have : x < 1 := by
        simpa [m, IntervalMesh1D.uniform_x] using hx.2
      simp [sigT, σt, this]
    · have hgt : (1 : ℝ) < x := by
        simpa [m, IntervalMesh1D.uniform_x] using hx.1
      have : ¬ x < 1 := by linarith
      simp [sigT, σt, this]
  have hhw : m.halfCellWidth 1 = 1 := by
    rw [IntervalMesh1D.halfCellWidth_interior m (by norm_num) (by norm_num)]
    have ha : m.cellWidth ⟨(1 : Fin 3).1, by norm_num⟩ = 1 := hw1
    have hb : m.cellWidth ⟨(1 : Fin 3).1 - 1, by omega⟩ = 1 := hw0
    rw [ha, hb]; norm_num
  refine ⟨hpr, hrep, by linarith, hint, ?_⟩
  rw [hint, hrep, hpr, hhw]; norm_num

/-- Integrating the $\theta$-weighted semi-discrete LOSM balance equation over spatial cell
`[x_{k-1}, x_k]` yields the discrete HLOSM balance equation identically. -/
theorem fv_balance_of_thetaSemiDiscrete {I : ℕ} [NeZero I] (m : SpatialMesh I) (v dt θ : ℝ)
    (σtPrev σtCurr σsPrev σsCurr σfPrev σfCurr νfPrev νfCurr qPrev qCurr : Fin I → ℝ)
    (sigTPrev sigTCurr sigSPrev sigSCurr sigFPrev sigFCurr nuFPrev nuFCurr QPrev QCurr : ℝ → ℝ)
    (φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr : ℝ → ℝ) (k : Fin I)
    (hsd : IsThetaSemiDiscreteLOSM (Set.Ioo (m.x k.castSucc) (m.x k.succ)) v dt θ
      sigTPrev sigTCurr sigSPrev sigSCurr sigFPrev sigFCurr nuFPrev nuFCurr QPrev QCurr
      φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr)
    (hmat : ∀ x ∈ Set.Ioo (m.x k.castSucc) (m.x k.succ),
      sigTPrev x = σtPrev k ∧ sigTCurr x = σtCurr k ∧ sigSPrev x = σsPrev k ∧
      sigSCurr x = σsCurr k ∧ sigFPrev x = σfPrev k ∧ sigFCurr x = σfCurr k ∧
      nuFPrev x = νfPrev k ∧ nuFCurr x = νfCurr k)
    (hq : qPrev k = ∫ x in m.x k.castSucc..m.x k.succ, QPrev x ∧
      qCurr k = ∫ x in m.x k.castSucc..m.x k.succ, QCurr x)
    (hJPrev_cont : ContinuousOn JPrev (Set.Icc (m.x k.castSucc) (m.x k.succ)))
    (hJCurr_cont : ContinuousOn JCurr (Set.Icc (m.x k.castSucc) (m.x k.succ)))
    (hJPrev_deriv : ∀ x ∈ Set.Ioo (m.x k.castSucc) (m.x k.succ), HasDerivAt JPrev (JxPrev x) x)
    (hJCurr_deriv : ∀ x ∈ Set.Ioo (m.x k.castSucc) (m.x k.succ), HasDerivAt JCurr (JxCurr x) x)
    (hφPrev_int : IntervalIntegrable φPrev volume (m.x k.castSucc) (m.x k.succ))
    (hφCurr_int : IntervalIntegrable φCurr volume (m.x k.castSucc) (m.x k.succ))
    (hJxPrev_int : IntervalIntegrable JxPrev volume (m.x k.castSucc) (m.x k.succ))
    (hJxCurr_int : IntervalIntegrable JxCurr volume (m.x k.castSucc) (m.x k.succ))
    (hQPrev_int : IntervalIntegrable QPrev volume (m.x k.castSucc) (m.x k.succ))
    (hQCurr_int : IntervalIntegrable QCurr volume (m.x k.castSucc) (m.x k.succ)) :
    (1 / (v * dt)) * (cellAvg (m.x k.castSucc) (m.x k.succ) φCurr -
        cellAvg (m.x k.castSucc) (m.x k.succ) φPrev) * m.cellWidth k +
      θ * ((JCurr (m.x k.succ) - JCurr (m.x k.castSucc)) +
        (σtCurr k - σsCurr k - νfCurr k * σfCurr k) * m.cellWidth k *
          cellAvg (m.x k.castSucc) (m.x k.succ) φCurr) =
    θ * qCurr k + (θ - 1) * ((JPrev (m.x k.succ) - JPrev (m.x k.castSucc)) +
        (σtPrev k - σsPrev k - νfPrev k * σfPrev k) * m.cellWidth k *
          cellAvg (m.x k.castSucc) (m.x k.succ) φPrev - qPrev k) := by
  let a := m.x k.castSucc; let b := m.x k.succ
  have hab : a ≤ b := (m.strictMono_x (Fin.castSucc_lt_succ (i := k))).le
  have hne : m.x k.succ - m.x k.castSucc ≠ 0 := (m.cellWidth_pos k).ne'
  have hAvgCurr : cellAvg a b φCurr * m.cellWidth k = ∫ x in a..b, φCurr x := by
    rw [cellAvg_def, IntervalMesh1D.cellWidth_def]; dsimp only [a, b]; field_simp [hne]
  have hAvgPrev : cellAvg a b φPrev * m.cellWidth k = ∫ x in a..b, φPrev x := by
    rw [cellAvg_def, IntervalMesh1D.cellWidth_def]; dsimp only [a, b]; field_simp [hne]
  let cC := σtCurr k - σsCurr k - νfCurr k * σfCurr k
  let cP := σtPrev k - σsPrev k - νfPrev k * σfPrev k
  have hEqC : Set.EqOn (fun x ↦ (sigTCurr x - sigSCurr x - nuFCurr x * sigFCurr x) * φCurr x)
      (fun x ↦ cC * φCurr x) (Set.Ioo a b) := fun x hx ↦ by
    obtain ⟨_, h2, _, h4, _, h6, _, h8⟩ := hmat x hx; simp only [cC, h2, h4, h6, h8]
  have hEqP : Set.EqOn (fun x ↦ (sigTPrev x - sigSPrev x - nuFPrev x * sigFPrev x) * φPrev x)
      (fun x ↦ cP * φPrev x) (Set.Ioo a b) := fun x hx ↦ by
    obtain ⟨h1, _, h3, _, h5, _, h7, _⟩ := hmat x hx; simp only [cP, h1, h3, h5, h7]
  have hSC := (hφCurr_int.const_mul cC).congr_uIoo (by rw [Set.uIoo_of_le hab]; exact hEqC.symm)
  have hSP := (hφPrev_int.const_mul cP).congr_uIoo (by rw [Set.uIoo_of_le hab]; exact hEqP.symm)
  have h_eq := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) hab
    fun x hx ↦ hsd.balance x hx
  rw [intervalIntegral.integral_add ((hφCurr_int.sub hφPrev_int).const_mul _)
      ((hJxCurr_int.add hSC).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hφCurr_int hφPrev_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hJxCurr_int hSC,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hJCurr_cont hJCurr_deriv hJxCurr_int,
    intervalIntegral.integral_congr_Ioo_of_le hab hEqC, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hQCurr_int.const_mul _)
      (((hJxPrev_int.add hSP).sub hQPrev_int).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hJxPrev_int.add hSP) hQPrev_int,
    intervalIntegral.integral_add hJxPrev_int hSP,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hJPrev_cont hJPrev_deriv hJxPrev_int,
    intervalIntegral.integral_congr_Ioo_of_le hab hEqP,
    intervalIntegral.integral_const_mul] at h_eq
  rw [← hAvgCurr, ← hAvgPrev, ← hq.1, ← hq.2] at h_eq; linarith

/-- Specialization of `fv_balance_of_thetaSemiDiscrete` to piecewise-constant external sources
`QPrev` and `QCurr` taking cell values `QCellPrev k` and `QCellCurr k` on `(x_k, x_{k+1})`,
yielding cell-integrated sources `QCellPrev k * m.cellWidth k` and `QCellCurr k * m.cellWidth k`.
-/
theorem fv_balance_of_thetaSemiDiscrete_piecewiseQ {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (v dt θ : ℝ)
    (σtPrev σtCurr σsPrev σsCurr σfPrev σfCurr νfPrev νfCurr QCellPrev QCellCurr : Fin I → ℝ)
    (sigTPrev sigTCurr sigSPrev sigSCurr sigFPrev sigFCurr nuFPrev nuFCurr QPrev QCurr : ℝ → ℝ)
    (φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr : ℝ → ℝ) (k : Fin I)
    (hsd : IsThetaSemiDiscreteLOSM (Set.Ioo (m.x k.castSucc) (m.x k.succ)) v dt θ
      sigTPrev sigTCurr sigSPrev sigSCurr sigFPrev sigFCurr nuFPrev nuFCurr QPrev QCurr
      φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr)
    (hmat : ∀ x ∈ Set.Ioo (m.x k.castSucc) (m.x k.succ),
      sigTPrev x = σtPrev k ∧ sigTCurr x = σtCurr k ∧ sigSPrev x = σsPrev k ∧
      sigSCurr x = σsCurr k ∧ sigFPrev x = σfPrev k ∧ sigFCurr x = σfCurr k ∧
      nuFPrev x = νfPrev k ∧ nuFCurr x = νfCurr k)
    (hQ_const : ∀ x ∈ Set.Ioo (m.x k.castSucc) (m.x k.succ),
      QPrev x = QCellPrev k ∧ QCurr x = QCellCurr k)
    (hJPrev_cont : ContinuousOn JPrev (Set.Icc (m.x k.castSucc) (m.x k.succ)))
    (hJCurr_cont : ContinuousOn JCurr (Set.Icc (m.x k.castSucc) (m.x k.succ)))
    (hJPrev_deriv : ∀ x ∈ Set.Ioo (m.x k.castSucc) (m.x k.succ), HasDerivAt JPrev (JxPrev x) x)
    (hJCurr_deriv : ∀ x ∈ Set.Ioo (m.x k.castSucc) (m.x k.succ), HasDerivAt JCurr (JxCurr x) x)
    (hφPrev_int : IntervalIntegrable φPrev volume (m.x k.castSucc) (m.x k.succ))
    (hφCurr_int : IntervalIntegrable φCurr volume (m.x k.castSucc) (m.x k.succ))
    (hJxPrev_int : IntervalIntegrable JxPrev volume (m.x k.castSucc) (m.x k.succ))
    (hJxCurr_int : IntervalIntegrable JxCurr volume (m.x k.castSucc) (m.x k.succ)) :
    (1 / (v * dt)) * (cellAvg (m.x k.castSucc) (m.x k.succ) φCurr -
        cellAvg (m.x k.castSucc) (m.x k.succ) φPrev) * m.cellWidth k +
      θ * ((JCurr (m.x k.succ) - JCurr (m.x k.castSucc)) +
        (σtCurr k - σsCurr k - νfCurr k * σfCurr k) * m.cellWidth k *
          cellAvg (m.x k.castSucc) (m.x k.succ) φCurr) =
    θ * (QCellCurr k * m.cellWidth k) + (θ - 1) * ((JPrev (m.x k.succ) - JPrev (m.x k.castSucc)) +
        (σtPrev k - σsPrev k - νfPrev k * σfPrev k) * m.cellWidth k *
          cellAvg (m.x k.castSucc) (m.x k.succ) φPrev - QCellPrev k * m.cellWidth k) := by
  have hab : m.x k.castSucc ≤ m.x k.succ := (m.strictMono_x (Fin.castSucc_lt_succ (i := k))).le
  have hQPrev_int : IntervalIntegrable QPrev volume (m.x k.castSucc) (m.x k.succ) :=
    (intervalIntegrable_const (c := QCellPrev k)).congr_uIoo
      (by rw [Set.uIoo_of_le hab]; exact fun x hx ↦ (hQ_const x hx).1.symm)
  have hQCurr_int : IntervalIntegrable QCurr volume (m.x k.castSucc) (m.x k.succ) :=
    (intervalIntegrable_const (c := QCellCurr k)).congr_uIoo
      (by rw [Set.uIoo_of_le hab]; exact fun x hx ↦ (hQ_const x hx).2.symm)
  have hqPrev : QCellPrev k * m.cellWidth k = ∫ x in m.x k.castSucc..m.x k.succ, QPrev x := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hab (fun x hx ↦ (hQ_const x hx).1),
      intervalIntegral.integral_const, smul_eq_mul, IntervalMesh1D.cellWidth_def, mul_comm]
  have hqCurr : QCellCurr k * m.cellWidth k = ∫ x in m.x k.castSucc..m.x k.succ, QCurr x := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hab (fun x hx ↦ (hQ_const x hx).2),
      intervalIntegral.integral_const, smul_eq_mul, IntervalMesh1D.cellWidth_def, mul_comm]
  exact fv_balance_of_thetaSemiDiscrete m v dt θ σtPrev σtCurr σsPrev σsCurr σfPrev σfCurr
    νfPrev νfCurr (fun j ↦ QCellPrev j * m.cellWidth j) (fun j ↦ QCellCurr j * m.cellWidth j)
    sigTPrev sigTCurr sigSPrev sigSCurr sigFPrev sigFCurr nuFPrev nuFCurr QPrev QCurr
    φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr k hsd hmat
    ⟨hqPrev, hqCurr⟩ hJPrev_cont hJCurr_cont hJPrev_deriv hJCurr_deriv
    hφPrev_int hφCurr_int hJxPrev_int hJxCurr_int hQPrev_int hQCurr_int

/-- Exact half-cell integral identity obtained by integrating the $\theta$-weighted semi-discrete
LOSM first-moment equation over `[halfCellLeft i, halfCellRight i]`. -/
theorem fv_moment_integral_of_thetaSemiDiscrete {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (v dt θ : ℝ) (sigTPrev sigTCurr : ℝ → ℝ)
    (φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr : ℝ → ℝ)
    (FPrev FCurr sigSPrev sigSCurr sigFPrev sigFCurr nuFPrev nuFCurr QPrev QCurr : ℝ → ℝ)
    (i : Fin (I + 1))
    (hsd : IsThetaSemiDiscreteLOSM (Set.Ioo (m.halfCellLeft i) (m.halfCellRight i)) v dt θ
      sigTPrev sigTCurr sigSPrev sigSCurr sigFPrev sigFCurr nuFPrev nuFCurr QPrev QCurr
      φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr)
    (hφPC : ContinuousOn φPrev (Set.Icc (m.halfCellLeft i) (m.halfCellRight i)))
    (hφCC : ContinuousOn φCurr (Set.Icc (m.halfCellLeft i) (m.halfCellRight i)))
    (hFPC : ContinuousOn FPrev (Set.Icc (m.halfCellLeft i) (m.halfCellRight i)))
    (hFCC : ContinuousOn FCurr (Set.Icc (m.halfCellLeft i) (m.halfCellRight i)))
    (hφPD : ∀ x ∈ Set.Ioo (m.halfCellLeft i) (m.halfCellRight i), HasDerivAt φPrev (φxPrev x) x)
    (hφCD : ∀ x ∈ Set.Ioo (m.halfCellLeft i) (m.halfCellRight i), HasDerivAt φCurr (φxCurr x) x)
    (hFPD : ∀ x ∈ Set.Ioo (m.halfCellLeft i) (m.halfCellRight i), HasDerivAt FPrev (FxPrev x) x)
    (hFCD : ∀ x ∈ Set.Ioo (m.halfCellLeft i) (m.halfCellRight i), HasDerivAt FCurr (FxCurr x) x)
    (hJPi : IntervalIntegrable JPrev volume (m.halfCellLeft i) (m.halfCellRight i))
    (hJCi : IntervalIntegrable JCurr volume (m.halfCellLeft i) (m.halfCellRight i))
    (hSigJPi : IntervalIntegrable (fun x ↦ sigTPrev x * JPrev x) volume
      (m.halfCellLeft i) (m.halfCellRight i))
    (hSigJCi : IntervalIntegrable (fun x ↦ sigTCurr x * JCurr x) volume
      (m.halfCellLeft i) (m.halfCellRight i))
    (hφxPi : IntervalIntegrable φxPrev volume (m.halfCellLeft i) (m.halfCellRight i))
    (hφxCi : IntervalIntegrable φxCurr volume (m.halfCellLeft i) (m.halfCellRight i))
    (hFxPi : IntervalIntegrable FxPrev volume (m.halfCellLeft i) (m.halfCellRight i))
    (hFxCi : IntervalIntegrable FxCurr volume (m.halfCellLeft i) (m.halfCellRight i)) :
    (1 / (v * dt)) * ((∫ x in m.halfCellLeft i..m.halfCellRight i, JCurr x) -
        (∫ x in m.halfCellLeft i..m.halfCellRight i, JPrev x)) +
      θ * ((1 / 3) * (φCurr (m.halfCellRight i) - φCurr (m.halfCellLeft i)) +
        ∫ x in m.halfCellLeft i..m.halfCellRight i, sigTCurr x * JCurr x) =
    θ * (FCurr (m.halfCellRight i) - FCurr (m.halfCellLeft i)) + (θ - 1) *
      ((1 / 3) * (φPrev (m.halfCellRight i) - φPrev (m.halfCellLeft i)) +
        (∫ x in m.halfCellLeft i..m.halfCellRight i, sigTPrev x * JPrev x) -
        FPrev (m.halfCellRight i) + FPrev (m.halfCellLeft i)) := by
  have hab : m.halfCellLeft i ≤ m.halfCellRight i :=
    (m.halfCellLeft_le_node i).trans (m.node_le_halfCellRight i)
  have h_eq := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) hab
    fun x hx ↦ hsd.moment x hx
  rw [intervalIntegral.integral_add ((hJCi.sub hJPi).const_mul _)
      (((hφxCi.const_mul _).add hSigJCi).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hJCi hJPi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hφxCi.const_mul _) hSigJCi,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hφCC hφCD hφxCi,
    intervalIntegral.integral_add (hFxCi.const_mul _)
      ((((hφxPi.const_mul _).add hSigJPi).sub hFxPi).const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFCC hFCD hFxCi,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hφxPi.const_mul _).add hSigJPi) hFxPi,
    intervalIntegral.integral_add (hφxPi.const_mul _) hSigJPi,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hφPC hφPD hφxPi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFPC hFPD hFxPi] at h_eq
  linarith

/-- Finite-volume derivation of the repaired discrete HLOSM first-moment equation on half cells
for piecewise-constant `\Sigma_t`, half-cell lumped currents, and midpoint-exact `\phi, F`. -/
theorem fv_moment_of_thetaSemiDiscrete {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (v dt θ : ℝ) (σtPrev σtCurr : Fin I → ℝ) (sigTPrev sigTCurr : ℝ → ℝ)
    (φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr : ℝ → ℝ)
    (FPrev FCurr sigSPrev sigSCurr sigFPrev sigFCurr nuFPrev nuFCurr QPrev QCurr : ℝ → ℝ)
    (i : Fin (I + 1))
    (hsd : IsThetaSemiDiscreteLOSM (Set.Ioo (m.halfCellLeft i) (m.halfCellRight i)) v dt θ
      sigTPrev sigTCurr sigSPrev sigSCurr sigFPrev sigFCurr nuFPrev nuFCurr QPrev QCurr
      φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr)
    (hsigT : ∀ k : Fin I, ∀ x ∈ Set.Ioo (m.x k.castSucc) (m.x k.succ),
      sigTPrev x = σtPrev k ∧ sigTCurr x = σtCurr k)
    (hJ_const : ∀ x ∈ Set.Ioo (m.halfCellLeft i) (m.halfCellRight i),
      JPrev x = JPrev (m.x i) ∧ JCurr x = JCurr (m.x i))
    (hφPm : ∀ k : Fin I, φPrev (m.cellMid k) = cellAvg (m.x k.castSucc) (m.x k.succ) φPrev)
    (hφCm : ∀ k : Fin I, φCurr (m.cellMid k) = cellAvg (m.x k.castSucc) (m.x k.succ) φCurr)
    (hFPm : ∀ k : Fin I, FPrev (m.cellMid k) = cellAvg (m.x k.castSucc) (m.x k.succ) FPrev)
    (hFCm : ∀ k : Fin I, FCurr (m.cellMid k) = cellAvg (m.x k.castSucc) (m.x k.succ) FCurr)
    (hφPC : ContinuousOn φPrev (Set.Icc (m.halfCellLeft i) (m.halfCellRight i)))
    (hφCC : ContinuousOn φCurr (Set.Icc (m.halfCellLeft i) (m.halfCellRight i)))
    (hFPC : ContinuousOn FPrev (Set.Icc (m.halfCellLeft i) (m.halfCellRight i)))
    (hFCC : ContinuousOn FCurr (Set.Icc (m.halfCellLeft i) (m.halfCellRight i)))
    (hφPD : ∀ x ∈ Set.Ioo (m.halfCellLeft i) (m.halfCellRight i), HasDerivAt φPrev (φxPrev x) x)
    (hφCD : ∀ x ∈ Set.Ioo (m.halfCellLeft i) (m.halfCellRight i), HasDerivAt φCurr (φxCurr x) x)
    (hFPD : ∀ x ∈ Set.Ioo (m.halfCellLeft i) (m.halfCellRight i), HasDerivAt FPrev (FxPrev x) x)
    (hFCD : ∀ x ∈ Set.Ioo (m.halfCellLeft i) (m.halfCellRight i), HasDerivAt FCurr (FxCurr x) x)
    (hSigJPi : IntervalIntegrable (fun x ↦ sigTPrev x * JPrev x) volume
      (m.halfCellLeft i) (m.halfCellRight i))
    (hSigJCi : IntervalIntegrable (fun x ↦ sigTCurr x * JCurr x) volume
      (m.halfCellLeft i) (m.halfCellRight i))
    (hφxPi : IntervalIntegrable φxPrev volume (m.halfCellLeft i) (m.halfCellRight i))
    (hφxCi : IntervalIntegrable φxCurr volume (m.halfCellLeft i) (m.halfCellRight i))
    (hFxPi : IntervalIntegrable FxPrev volume (m.halfCellLeft i) (m.halfCellRight i))
    (hFxCi : IntervalIntegrable FxCurr volume (m.halfCellLeft i) (m.halfCellRight i)) :
    (1 / (v * dt)) * (JCurr (m.x i) - JPrev (m.x i)) * m.halfCellWidth i +
      θ * ((1 / 3) * (fvNodeAndAvgGrid m φCurr i.succ - fvNodeAndAvgGrid m φCurr i.castSucc) +
        halfCellSigmaT m σtCurr i * m.halfCellWidth i * JCurr (m.x i)) =
    θ * (fvNodeAndAvgGrid m FCurr i.succ - fvNodeAndAvgGrid m FCurr i.castSucc) + (θ - 1) *
      ((1 / 3) * (fvNodeAndAvgGrid m φPrev i.succ - fvNodeAndAvgGrid m φPrev i.castSucc) +
        halfCellSigmaT m σtPrev i * m.halfCellWidth i * JPrev (m.x i) -
        fvNodeAndAvgGrid m FPrev i.succ + fvNodeAndAvgGrid m FPrev i.castSucc) := by
  let a := m.halfCellLeft i; let b := m.halfCellRight i
  have hab : a ≤ b := (m.halfCellLeft_le_node i).trans (m.node_le_halfCellRight i)
  have hJPi : IntervalIntegrable JPrev volume a b :=
    (intervalIntegrable_const (c := JPrev (m.x i))).congr_uIoo
      (by rw [Set.uIoo_of_le hab]; exact fun x hx ↦ (hJ_const x hx).1.symm)
  have hJCi : IntervalIntegrable JCurr volume a b :=
    (intervalIntegrable_const (c := JCurr (m.x i))).congr_uIoo
      (by rw [Set.uIoo_of_le hab]; exact fun x hx ↦ (hJ_const x hx).2.symm)
  have hint := fv_moment_integral_of_thetaSemiDiscrete m v dt θ sigTPrev sigTCurr φPrev φCurr
    JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr FPrev FCurr sigSPrev sigSCurr
    sigFPrev sigFCurr nuFPrev nuFCurr QPrev QCurr i hsd hφPC hφCC hFPC hFCC hφPD hφCD hFPD hFCD
    hJPi hJCi hSigJPi hSigJCi hφxPi hφxCi hFxPi hFxCi
  have hJC : ∫ x in a..b, JCurr x = JCurr (m.x i) * m.halfCellWidth i := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hab (fun x hx ↦ (hJ_const x hx).2),
      intervalIntegral.integral_const, smul_eq_mul, m.halfCellRight_sub_halfCellLeft i, mul_comm]
  have hJP : ∫ x in a..b, JPrev x = JPrev (m.x i) * m.halfCellWidth i := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hab (fun x hx ↦ (hJ_const x hx).1),
      intervalIntegral.integral_const, smul_eq_mul, m.halfCellRight_sub_halfCellLeft i, mul_comm]
  have hSigJC : ∫ x in a..b, sigTCurr x * JCurr x =
      halfCellSigmaT m σtCurr i * m.halfCellWidth i * JCurr (m.x i) := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hab
        (fun x hx ↦ congrArg (sigTCurr x * ·) (hJ_const x hx).2),
      intervalIntegral.integral_mul_const,
      integral_piecewiseSigmaT_halfCell m σtCurr sigTCurr (fun k x hx ↦ (hsigT k x hx).2) i]
  have hSigJP : ∫ x in a..b, sigTPrev x * JPrev x =
      halfCellSigmaT m σtPrev i * m.halfCellWidth i * JPrev (m.x i) := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hab
        (fun x hx ↦ congrArg (sigTPrev x * ·) (hJ_const x hx).1),
      intervalIntegral.integral_mul_const,
      integral_piecewiseSigmaT_halfCell m σtPrev sigTPrev (fun k x hx ↦ (hsigT k x hx).1) i]
  rw [hJC, hJP, hSigJC, hSigJP, fvNodeAndAvgGrid_halfCellLeft m φCurr hφCm,
    fvNodeAndAvgGrid_halfCellRight m φCurr hφCm, fvNodeAndAvgGrid_halfCellLeft m φPrev hφPm,
    fvNodeAndAvgGrid_halfCellRight m φPrev hφPm, fvNodeAndAvgGrid_halfCellLeft m FCurr hFCm,
    fvNodeAndAvgGrid_halfCellRight m FCurr hFCm, fvNodeAndAvgGrid_halfCellLeft m FPrev hFPm,
    fvNodeAndAvgGrid_halfCellRight m FPrev hFPm] at hint
  linarith

/-- Second-order `O(Δx^2)` spatial midpoint-average accuracy on a primal mesh cell
`[x_k, x_{k+1}]`: for `f` `ContDiffOn ℝ 2` on `[m.x k.castSucc, m.x k.succ]` with
`|iteratedDeriv 2 f x| ≤ M₂` on the interior,
`|cellAvg (m.x k.castSucc) (m.x k.succ) f - f (m.cellMid k)| ≤ M₂ * (m.cellWidth k) ^ 2 / 24`.
-/
theorem fv_cellAvg_midpoint_error_le {I : ℕ} [NeZero I] (m : SpatialMesh I) (k : Fin I)
    {f : ℝ → ℝ} {M₂ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (m.x k.castSucc) (m.x k.succ)))
    (hbound : ∀ x ∈ Set.Ioo (m.x k.castSucc) (m.x k.succ), |iteratedDeriv 2 f x| ≤ M₂) :
    |cellAvg (m.x k.castSucc) (m.x k.succ) f - f (m.cellMid k)| ≤
      M₂ * (m.cellWidth k) ^ 2 / 24 := by
  have hw : 0 < m.cellWidth k := m.cellWidth_pos k
  have hle : m.x k.castSucc ≤ m.x k.succ := (m.strictMono_x Fin.castSucc_lt_succ).le
  have hquad :=
    PaperLib.Quadrature.abs_integral_sub_midpoint_le_of_contDiffOn_two hle hf hbound
  have hsub : m.x k.succ - m.x k.castSucc = m.cellWidth k := (m.cellWidth_def k).symm
  have hmid : (m.x k.castSucc + m.x k.succ) / 2 = m.cellMid k := (m.cellMid_def k).symm
  rw [hsub, hmid] at hquad
  have hEq : cellAvg (m.x k.castSucc) (m.x k.succ) f - f (m.cellMid k) =
      ((∫ x in m.x k.castSucc..m.x k.succ, f x) -
        m.cellWidth k * f (m.cellMid k)) / m.cellWidth k := by
    rw [cellAvg_def, hsub]
    field_simp [hw.ne']
  rw [hEq, abs_div, abs_of_pos hw]
  calc
    |((∫ x in m.x k.castSucc..m.x k.succ, f x) - m.cellWidth k * f (m.cellMid k))| /
        m.cellWidth k
        ≤ (M₂ * (m.cellWidth k) ^ 3 / 24) / m.cellWidth k :=
          div_le_div_of_nonneg_right hquad hw.le
    _ = M₂ * (m.cellWidth k) ^ 2 / 24 := by field_simp [hw.ne']

/-- Second-order `O(Δx^2)` centered cell-midpoint finite-difference accuracy on a uniform
mesh `m = IntervalMesh1D.uniform a b hab I` at any interior node `i : Fin (I + 1)` (`0 < i.1`,
`i.1 < I`): the dual half-cell difference quotient of cell-midpoint values approximates
`deriv f (m.x i)` within `(1 / 24) * M₃ * ((b - a) / I) ^ 2`. -/
theorem fv_uniform_halfCell_centeredDiff_error_le {a b : ℝ} (hab : a < b) (I : ℕ) [NeZero I]
    {i : Fin (I + 1)} (h0 : 0 < i.1) (hI : i.1 < I) {f : ℝ → ℝ} {M₃ : ℝ} :
    let m := IntervalMesh1D.uniform a b hab I
    ContDiffOn ℝ 3 f (Set.Icc (m.halfCellLeft i) (m.halfCellRight i)) →
    (∀ x ∈ Set.Icc (m.halfCellLeft i) (m.halfCellRight i), |iteratedDeriv 3 f x| ≤ M₃) →
    |(f (m.cellMid ⟨i.1, hI⟩) - f (m.cellMid ⟨i.1 - 1, by omega⟩)) / m.halfCellWidth i -
        deriv f (m.x i)| ≤
      (1 / 24) * M₃ * ((b - a) / (I : ℝ)) ^ 2 := by
  intro m hf hbound
  have hdt : 0 < (b - a) / (I : ℝ) :=
    div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (NeZero.pos I))
  have hleft : m.halfCellLeft i = m.cellMid ⟨i.1 - 1, by omega⟩ := by
    rw [IntervalMesh1D.halfCellLeft_def]
    split_ifs
    rfl
  have hright : m.halfCellRight i = m.cellMid ⟨i.1, hI⟩ := by
    rw [IntervalMesh1D.halfCellRight_def]
    split_ifs
    rfl
  have hhw : m.halfCellWidth i = (b - a) / (I : ℝ) := by
    rw [IntervalMesh1D.halfCellWidth_interior m h0 hI, IntervalMesh1D.uniform_cellWidth,
      IntervalMesh1D.uniform_cellWidth]
    ring
  have hright_eq : m.halfCellRight i = m.halfCellLeft i + (b - a) / (I : ℝ) := by
    linarith [m.halfCellRight_sub_halfCellLeft i, hhw]
  have hmid_eq : m.halfCellLeft i + ((b - a) / (I : ℝ)) / 2 = m.x i := by
    have hlw : m.leftCellWidth i = (b - a) / (I : ℝ) := by
      rw [IntervalMesh1D.leftCellWidth_def]
      split_ifs
      exact IntervalMesh1D.uniform_cellWidth a b hab I ⟨i.1 - 1, by omega⟩
    linarith [m.node_sub_halfCellLeft i, hlw]
  rw [hright_eq] at hf hbound
  have hlhs :
      (f (m.cellMid ⟨i.1, hI⟩) - f (m.cellMid ⟨i.1 - 1, by omega⟩)) / m.halfCellWidth i -
          deriv f (m.x i) =
        (f (m.halfCellLeft i + (b - a) / (I : ℝ)) - f (m.halfCellLeft i)) /
            ((b - a) / (I : ℝ)) -
          deriv f (m.halfCellLeft i + ((b - a) / (I : ℝ)) / 2) := by
    rw [← hright_eq, hmid_eq, hleft, hright, hhw]
  rw [hlhs]
  exact NumericalAnalysis.abs_diffQuot_sub_deriv_crankNicolson_le hdt hf hbound

end

end SpatialMeshAndFV

/-! ### 3. Discrete HLOSM Equations, Semi-Implicit Variant, and Printed Discrepancies -/

section DiscreteHLOSM

noncomputable section

namespace DiscreteHLOSMParams

variable {I : ℕ} [NeZero I]

theorem isAdmissible_of_nonneg_removal (P : DiscreteHLOSMParams I) (hv : 0 < P.v)
    (hdt : 0 < P.dt) (hθ : 0 < P.θ) (hσt : ∀ k, 0 ≤ P.sigmaTCurr k)
    (hrem : ∀ k, 0 ≤ P.sigmaTCurr k - P.sigmaSCurr k - P.nuFCurr k * P.sigmaFCurr k) :
    P.IsAdmissible := by
  rw [isAdmissible_def]
  refine ⟨hv, hdt, hθ, hσt, fun k ↦ ?_⟩
  have h1 : 0 < 1 / (P.v * P.dt) := div_pos one_pos (mul_pos hv hdt)
  linarith [mul_nonneg hθ.le (hrem k)]

/-- Replace step-`n` closures `(F^n, P_L^n, P_R^n)` by previous-step closures `(F^{n-1}, P_L^{n-1},
P_R^{n-1})` to obtain the semi-implicit HLOSM parameter bundle (`\eqref{losm-disc-semi}`). -/
@[expose] def toSemiImplicit (P : DiscreteHLOSMParams I) (pLPrev pRPrev : ℝ) :
    DiscreteHLOSMParams I where
  mesh := P.mesh
  v := P.v
  dt := P.dt
  θ := P.θ
  sigmaTPrev := P.sigmaTPrev
  sigmaTCurr := P.sigmaTCurr
  sigmaSPrev := P.sigmaSPrev
  sigmaSCurr := P.sigmaSCurr
  sigmaFPrev := P.sigmaFPrev
  sigmaFCurr := P.sigmaFCurr
  nuFPrev := P.nuFPrev
  nuFCurr := P.nuFCurr
  qPrev := P.qPrev
  qCurr := P.qCurr
  phiPrev := P.phiPrev
  jPrev := P.jPrev
  fPrev := P.fPrev
  fCurr := P.fPrev
  jLPrev := P.jLPrev
  jLCurr := P.jLCurr
  jRPrev := P.jRPrev
  jRCurr := P.jRCurr
  pLCurr := pLPrev
  pRCurr := pRPrev

theorem toSemiImplicit_isAdmissible {P : DiscreteHLOSMParams I} {pLPrev pRPrev : ℝ}
    (hP : P.IsAdmissible) : (P.toSemiImplicit pLPrev pRPrev).IsAdmissible := by
  simpa only [isAdmissible_def, toSemiImplicit] using hP

end DiscreteHLOSMParams

theorem isDiscreteHLOSMSol_iff {I : ℕ} [NeZero I] (P : DiscreteHLOSMParams I)
    (φ : Fin (I + 2) → ℝ) (J : Fin (I + 1) → ℝ) :
    IsDiscreteHLOSMSol P φ J ↔
      (∀ k : Fin I,
        (1 / (P.v * P.dt)) * (φ (cellExtIdx k) - P.phiPrev (cellExtIdx k)) * P.mesh.cellWidth k +
          P.θ * ((J k.succ - J k.castSucc) +
            (P.sigmaTCurr k - P.sigmaSCurr k - P.nuFCurr k * P.sigmaFCurr k) *
              P.mesh.cellWidth k * φ (cellExtIdx k)) =
        P.θ * P.qCurr k + (P.θ - 1) *
          ((P.jPrev k.succ - P.jPrev k.castSucc) +
            (P.sigmaTPrev k - P.sigmaSPrev k - P.nuFPrev k * P.sigmaFPrev k) *
              P.mesh.cellWidth k * P.phiPrev (cellExtIdx k) - P.qPrev k)) ∧
      (∀ i : Fin (I + 1),
        (1 / (P.v * P.dt)) * (J i - P.jPrev i) * P.mesh.halfCellWidth i +
          P.θ * ((1 / 3) * (φ i.succ - φ i.castSucc) +
            halfCellSigmaT P.mesh P.sigmaTCurr i * P.mesh.halfCellWidth i * J i) =
        P.θ * (P.fCurr i.succ - P.fCurr i.castSucc) + (P.θ - 1) *
          ((1 / 3) * (P.phiPrev i.succ - P.phiPrev i.castSucc) +
            halfCellSigmaT P.mesh P.sigmaTPrev i * P.mesh.halfCellWidth i * P.jPrev i -
            P.fPrev i.succ + P.fPrev i.castSucc)) ∧
      J 0 = -(1 / 2) * φ 0 + 2 * P.jLCurr + P.pLCurr ∧
      J (Fin.last I) = (1 / 2) * φ (Fin.last (I + 1)) + 2 * P.jRCurr - P.pRCurr :=
  ⟨fun h ↦ ⟨h.balance, h.moment, h.bc_left, h.bc_right⟩,
   fun ⟨hb, hm, hl, hr⟩ ↦ ⟨hb, hm, hl, hr⟩⟩

/-- Equivalence between `IsSemiImplicitHLOSMSol` and `IsDiscreteHLOSMSol` on
`P.toSemiImplicit pLPrev pRPrev`. -/
theorem isSemiImplicitHLOSMSol_iff_toSemiImplicit {I : ℕ} [NeZero I] (P : DiscreteHLOSMParams I)
    (pLPrev pRPrev : ℝ) (φ : Fin (I + 2) → ℝ) (J : Fin (I + 1) → ℝ) :
    IsSemiImplicitHLOSMSol P pLPrev pRPrev φ J ↔
      IsDiscreteHLOSMSol (P.toSemiImplicit pLPrev pRPrev) φ J :=
  ⟨fun ⟨hb, hm, hl, hr⟩ ↦ ⟨hb, hm, hl, hr⟩, fun ⟨hb, hm, hl, hr⟩ ↦ ⟨hb, hm, hl, hr⟩⟩

/-- Printed right-hand side of `\eqref{losm-1}`, containing the sign error
`(\phi_i^{n-1} - \phi_{i+1}^{n-1})` in the `(\theta - 1)` term. -/
def printedLosm1RHS {I : ℕ} [NeZero I] (P : DiscreteHLOSMParams I) (i : Fin (I + 1)) : ℝ :=
  P.θ * (P.fCurr i.succ - P.fCurr i.castSucc) + (P.θ - 1) *
    ((1 / 3) * (P.phiPrev i.castSucc - P.phiPrev i.succ) +
      halfCellSigmaT P.mesh P.sigmaTPrev i * P.mesh.halfCellWidth i * P.jPrev i -
      P.fPrev i.succ + P.fPrev i.castSucc)

theorem printedLosm1RHS_def {I : ℕ} [NeZero I] (P : DiscreteHLOSMParams I) (i : Fin (I + 1)) :
    printedLosm1RHS P i = P.θ * (P.fCurr i.succ - P.fCurr i.castSucc) + (P.θ - 1) *
      ((1 / 3) * (P.phiPrev i.castSucc - P.phiPrev i.succ) +
        halfCellSigmaT P.mesh P.sigmaTPrev i * P.mesh.halfCellWidth i * P.jPrev i -
        P.fPrev i.succ + P.fPrev i.castSucc) := by rfl

/-- Counterexample on the stationary linear transport profile (`\phi(x) = 2x + 4`, `J = -2/3`,
`F = 0`) showing that a genuine stationary admissible solution satisfies both the repaired fully
implicit (`IsDiscreteHLOSMSol`) and semi-implicit (`IsSemiImplicitHLOSMSol`) discrete HLOSM
systems while violating the printed `\eqref{losm-1}` and `\eqref{losm-1-semi}` equations at
interior edge `i = 1` whenever `\theta = 1/2`. -/
theorem losm1_printed_sign_counterexample :
    let m : SpatialMesh 2 := IntervalMesh1D.uniform 0 2 (by norm_num) 2
    let φ : Fin 4 → ℝ := ![4, 5, 7, 8]
    let J : Fin 3 → ℝ := ![-2 / 3, -2 / 3, -2 / 3]
    let P : DiscreteHLOSMParams 2 :=
      { mesh := m, v := 1, dt := 1, θ := 1 / 2,
        sigmaTPrev := fun _ ↦ 1, sigmaTCurr := fun _ ↦ 1,
        sigmaSPrev := fun _ ↦ 1 / 3, sigmaSCurr := fun _ ↦ 1 / 3,
        sigmaFPrev := fun _ ↦ 1 / 3, sigmaFCurr := fun _ ↦ 1 / 3,
        nuFPrev := fun _ ↦ 2, nuFCurr := fun _ ↦ 2,
        qPrev := fun _ ↦ 0, qCurr := fun _ ↦ 0,
        phiPrev := φ, jPrev := J, fPrev := fun _ ↦ 0, fCurr := fun _ ↦ 0,
        jLPrev := 2 / 3, jLCurr := 2 / 3, jRPrev := -7 / 3, jRCurr := -7 / 3,
        pLCurr := 0, pRCurr := 0 }
    P.IsAdmissible ∧ IsDiscreteHLOSMSol P φ J ∧ IsSemiImplicitHLOSMSol P 0 0 φ J ∧
      (1 / (P.v * P.dt)) * (J 1 - P.jPrev 1) * P.mesh.halfCellWidth 1 +
        P.θ * ((1 / 3) * (φ (1 : Fin 3).succ - φ (1 : Fin 3).castSucc) +
          halfCellSigmaT P.mesh P.sigmaTCurr 1 * P.mesh.halfCellWidth 1 * J 1) ≠
        printedLosm1RHS P 1 := by
  intro m φ J P
  have hw : ∀ k : Fin 2, m.cellWidth k = 1 := fun k ↦ by
    rw [IntervalMesh1D.uniform_cellWidth]; norm_num
  have hsig : ∀ i : Fin 3, halfCellSigmaT m (fun _ ↦ (1 : ℝ)) i = 1 := fun i ↦ by
    rw [halfCellSigmaT_eq_halfCellAvg]
    fin_cases i
    · exact halfCellAvg_zero m _
    · rw [halfCellAvg_interior m _ (by norm_num) (by norm_num), hw, hw]; norm_num
    · exact halfCellAvg_last m _
  have hadm : P.IsAdmissible := P.isAdmissible_of_nonneg_removal (by norm_num) (by norm_num)
    (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hhw0 : m.halfCellWidth 0 = 1 / 2 := by rw [IntervalMesh1D.halfCellWidth_zero, hw 0]
  have hhw1 : m.halfCellWidth 1 = 1 := by
    rw [IntervalMesh1D.halfCellWidth_interior m (by norm_num) (by norm_num), hw, hw]; norm_num
  have hhw2 : m.halfCellWidth 2 = 1 / 2 := by
    change m.halfCellWidth (Fin.last 2) = 1 / 2
    rw [IntervalMesh1D.halfCellWidth_last, hw]
  have hdisc : IsDiscreteHLOSMSol P φ J := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> simp only [P, hw] <;> norm_num [φ, J]
    · intro i; fin_cases i
      · simp only [P, hsig]; rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, hhw0]; norm_num [φ, J]
      · simp only [P, hsig]; rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, hhw1]; norm_num [φ, J]
      · simp only [P, hsig]; rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, hhw2]; norm_num [φ, J]
    · norm_num [P, φ, J]
    · change J (Fin.last 2) = (1 / 2) * φ (Fin.last 3) + 2 * (-7 / 3) - 0; norm_num [φ, J]
  have hsemi : IsSemiImplicitHLOSMSol P 0 0 φ J :=
    (isSemiImplicitHLOSMSol_iff_toSemiImplicit P 0 0 φ J).mpr hdisc
  refine ⟨hadm, hdisc, hsemi, ?_⟩
  simp only [printedLosm1RHS_def, P, hsig, hhw1]; norm_num [φ, J]

end

end DiscreteHLOSM

end Papers.arxiv_2512_19925
