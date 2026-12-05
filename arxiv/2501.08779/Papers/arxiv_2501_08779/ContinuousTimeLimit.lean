

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from Sydney Vernon, Eviatar Bach, Oliver R. A. Dunbar
   (https://arxiv.org/abs/2501.08779v2); copyright (c) 2025 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2501_08779.DiscreteEKIAndSubspace
public import Papers.arxiv_2501_08779.MomentumSchedules
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
/-!
# Continuous-Time Limit of Nesterov-Accelerated Ensemble Kalman Inversion
This module formalizes the small-timestep continuous-time limit analysis of Nesterov-accelerated
Ensemble Kalman Inversion (EKI) from Appendix A (`\label{sec:cts-limit}`) of Sydney Vernon,
Eviatar Bach, and Oliver R. A. Dunbar, *Nesterov Acceleration for Ensemble Kalman Inversion and
Variants* (`arXiv:2501.08779v2`, `Revised_Manuscript.tex`), under
standard Lean axioms.

Starting from the discrete Nesterov-accelerated EKI recursion of `\label{alg:nest-eki}`, we derive
the exact $\sqrt{\Delta t}$ divided-difference formulation, prove second-order Peano little-$o$
Taylor expansions for forward and backward divided differences on arbitrary real normed spaces,
establish the first-order expansion and $\Delta t \to 0^+$ limit of the nudged particle ansatz,
prove the matrix Neumann series expansion and $O(\Delta t)$ resolvent perturbation bounds under
the Euclidean $L^2$ operator norm, establish the empirical operator consistency relations as
$\Delta t \to 0^+$ under continuity of the forward model $\mathcal{G}$, and prove an exact
if-and-only-if asymptotic-matching characterization linking the $\sqrt{\Delta t}$-order discrete
residual to the second-order ensemble Nesterov ODE $\ddot U^{(n)}(t) + \frac{3}{t} \dot U^{(n)}(t)
= \overline{\mathcal{F}}_n(\{U^{(\cdot)}(t)\})$. We also construct an explicit global smooth
four-particle solution on $(0, \infty)$ in $\mathbb{R}^2$ with positive-definite empirical
covariance at all positive times.

## Main declarations

* **Algorithm 1 rational-schedule specialization and divided-difference identities**:
  `Papers.arxiv_2501_08779.nesterovEkiAlgorithm`,
  `Papers.arxiv_2501_08779.nesterovEkiAlgorithm_mem_affineSpan`,
  `Papers.arxiv_2501_08779.nesterovEkiAlgorithm_mem_span`,
  `Papers.arxiv_2501_08779.ekiPlusStep_iff_dividedDiff`,
  `Papers.arxiv_2501_08779.ekiMinusStep_iff_dividedDiff`,
  `Papers.arxiv_2501_08779.ekiMinusStep_originalMomentum_iff_dividedDiff`,
  `Papers.arxiv_2501_08779.nesterovEki_dividedDiff_eq`,
  `Papers.arxiv_2501_08779.nesterovEki_dividedDiff_succ_eq`,
  `Papers.arxiv_2501_08779.nesterovEki_dividedDiff_originalMomentum_eq`.
* **Second-order little-$o$ Taylor expansions and nudged trajectory ansatz**:
  `Papers.arxiv_2501_08779.taylor_second_order_isLittleO`,
  `Papers.arxiv_2501_08779.forward_dividedDiff_isLittleO_step`,
  `Papers.arxiv_2501_08779.backward_dividedDiff_isLittleO_step`,
  `Papers.arxiv_2501_08779.forward_dividedDiff_isLittleO_sqrt`,
  `Papers.arxiv_2501_08779.backward_dividedDiff_isLittleO_sqrt`,
  `Papers.arxiv_2501_08779.ansatzNudged`, `Papers.arxiv_2501_08779.ansatzMomentumPlus`,
  `Papers.arxiv_2501_08779.ansatzMomentumMinus`,
  `Papers.arxiv_2501_08779.ansatzMomentumMinus_eq`,
  `Papers.arxiv_2501_08779.ansatzMomentumPlus_sub_eq`,
  `Papers.arxiv_2501_08779.ansatzMomentumPlus_ne_ansatzMomentumMinus`,
  `Papers.arxiv_2501_08779.isBigO_ansatzMomentumPlus_sub_step`,
  `Papers.arxiv_2501_08779.isLittleO_ansatzMomentumPlus_sub_sqrt`,
  `Papers.arxiv_2501_08779.isLittleO_ansatzMomentumMinus_sub_sqrt`,
  `Papers.arxiv_2501_08779.isBigO_one_of_sub_three_sqrt_div_isLittleO`,
  `Papers.arxiv_2501_08779.isBigO_ansatzMomentumPlus_one`,
  `Papers.arxiv_2501_08779.isBigO_ansatzMomentumMinus_one`,
  `Papers.arxiv_2501_08779.ansatzNudged_sub_isLittleO_sqrt`,
  `Papers.arxiv_2501_08779.ansatzNudged_ansatzMomentumPlus_sub_isLittleO_sqrt`,
  `Papers.arxiv_2501_08779.ansatzNudged_ansatzMomentumMinus_sub_isLittleO_sqrt`,
  `Papers.arxiv_2501_08779.tendsto_ansatzNudged_of_continuousAt`,
  `Papers.arxiv_2501_08779.tendsto_ansatzNudged`.
* **Matrix Neumann series and empirical operator limits**:
  `Papers.arxiv_2501_08779.summable_matrix_neumann`,
  `Papers.arxiv_2501_08779.isUnit_matrix_sub_smul_of_norm_lt_one`,
  `Papers.arxiv_2501_08779.matrix_inv_sub_smul_eq_tsum`,
  `Papers.arxiv_2501_08779.matrix_inv_sub_smul_eq_add_tsum_succ`,
  `Papers.arxiv_2501_08779.isBigO_matrix_inv_sub_smul_one`,
  `Papers.arxiv_2501_08779.isBigO_matrix_inv_sub_smul_sub_inv`,
  `Papers.arxiv_2501_08779.isBigO_inv_add_smul_empObsCov_one`,
  `Papers.arxiv_2501_08779.isBigO_inv_add_smul_empObsCov_sub_inv`,
  `Papers.arxiv_2501_08779.not_isLittleO_inv_add_smul_empObsCov`,
  `Papers.arxiv_2501_08779.not_isBigO_inv_add_smul_empObsCov_step`,
  `Papers.arxiv_2501_08779.neumann_zero_index_double_counts`,
  `Papers.arxiv_2501_08779.ekiStepField_ansatzNudged_sub_isLittleO_one`,
  `Papers.arxiv_2501_08779.ekiStepField_sub_ekiDriftField_isBigO_step`,
  `Papers.arxiv_2501_08779.sqrt_smul_ekiStepField_sub_ekiDriftField_isLittleO`.
* **Ensemble Nesterov ODE, asymptotic-matching characterization, and witnesses**:
  `Papers.arxiv_2501_08779.IsEnsembleNesterovFlow`,
  `Papers.arxiv_2501_08779.nesterovEki_dividedDiff_residual_isLittleO`,
  `Papers.arxiv_2501_08779.nesterovEki_dividedDiff_residual_ansatzMomentumPlus_isLittleO`,
  `Papers.arxiv_2501_08779.nesterovEki_dividedDiff_residual_ansatzMomentumMinus_isLittleO`,
  `Papers.arxiv_2501_08779.dividedDiff_residual_isLittleO_iff_ode`,
  `Papers.arxiv_2501_08779.isEnsembleNesterovFlow_iff_dividedDiff_isLittleO`,
  `Papers.arxiv_2501_08779.minus_dividedDiff_residual_isLittleO_iff_minus_ode`,
  `Papers.arxiv_2501_08779.appendixA_sign_discrepancy_witness`,
  `Papers.arxiv_2501_08779.powerLawEnsemble`,
  `Papers.arxiv_2501_08779.posDef_empCrossCov_powerLawEnsemble`,
  `Papers.arxiv_2501_08779.isEnsembleNesterovFlow_powerLawEnsemble`,
  `Papers.arxiv_2501_08779.tendsto_powerLawEnsemble_atTop`.

## Source correspondence

Read against `Revised_Manuscript.tex` (`arXiv:2501.08779v2`):

* Section 2, line 259 (`\label{eq:nesterov_eki}`) and lines 285–291 (`\label{alg:nest-eki}`),
  and Appendix A, lines 435–449 (`\label{sec:cts-limit}`, `\label{eq:disc_nest}`,
  `\label{eq:dt_disc_nest}`):
  `Papers.arxiv_2501_08779.nesterovEkiAlgorithm`,
  `Papers.arxiv_2501_08779.nesterovEkiAlgorithm_mem_affineSpan`,
  `Papers.arxiv_2501_08779.ekiPlusStep_iff_dividedDiff`,
  `Papers.arxiv_2501_08779.ekiMinusStep_iff_dividedDiff`,
  `Papers.arxiv_2501_08779.ekiMinusStep_originalMomentum_iff_dividedDiff`,
  `Papers.arxiv_2501_08779.nesterovEki_dividedDiff_eq`,
  `Papers.arxiv_2501_08779.nesterovEki_dividedDiff_originalMomentum_eq`.
* Appendix A, lines 451–460 (`\label{eq:v_about_t}`):
  `Papers.arxiv_2501_08779.forward_dividedDiff_isLittleO_sqrt`,
  `Papers.arxiv_2501_08779.backward_dividedDiff_isLittleO_sqrt`,
  `Papers.arxiv_2501_08779.ansatzNudged`, `Papers.arxiv_2501_08779.ansatzMomentumPlus`,
  `Papers.arxiv_2501_08779.ansatzMomentumMinus`,
  `Papers.arxiv_2501_08779.ansatzMomentumPlus_ne_ansatzMomentumMinus`,
  `Papers.arxiv_2501_08779.isLittleO_ansatzMomentumPlus_sub_sqrt`,
  `Papers.arxiv_2501_08779.isLittleO_ansatzMomentumMinus_sub_sqrt`,
  `Papers.arxiv_2501_08779.ansatzNudged_sub_isLittleO_sqrt`,
  `Papers.arxiv_2501_08779.tendsto_ansatzNudged`.
* Appendix A, lines 462–501 (`\label{eq:Fv_FU}`, `\label{eq:f_v}`):
  `Papers.arxiv_2501_08779.matrix_inv_sub_smul_eq_tsum`,
  `Papers.arxiv_2501_08779.matrix_inv_sub_smul_eq_add_tsum_succ`,
  `Papers.arxiv_2501_08779.isBigO_matrix_inv_sub_smul_sub_inv`,
  `Papers.arxiv_2501_08779.isBigO_inv_add_smul_empObsCov_sub_inv`,
  `Papers.arxiv_2501_08779.not_isLittleO_inv_add_smul_empObsCov`,
  `Papers.arxiv_2501_08779.neumann_zero_index_double_counts`,
  `Papers.arxiv_2501_08779.ekiStepField_ansatzNudged_sub_isLittleO_one`,
  `Papers.arxiv_2501_08779.sqrt_smul_ekiStepField_sub_ekiDriftField_isLittleO`.
* Appendix A, lines 502–516 (`\label{eq:ens-flow}`):
  `Papers.arxiv_2501_08779.IsEnsembleNesterovFlow`,
  `Papers.arxiv_2501_08779.nesterovEki_dividedDiff_residual_isLittleO`,
  `Papers.arxiv_2501_08779.dividedDiff_residual_isLittleO_iff_ode`,
  `Papers.arxiv_2501_08779.isEnsembleNesterovFlow_iff_dividedDiff_isLittleO`,
  `Papers.arxiv_2501_08779.minus_dividedDiff_residual_isLittleO_iff_minus_ode`,
  `Papers.arxiv_2501_08779.appendixA_sign_discrepancy_witness`,
  `Papers.arxiv_2501_08779.isEnsembleNesterovFlow_powerLawEnsemble`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Matrix Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2501_08779

/-! ### 1. Divided-difference formulation of discrete Nesterov-accelerated EKI -/

section DividedDifference

/-- Algebraic equivalence for the `+` step sign of Algorithm 1: for `0 < Δt`, the single-step
update `uNext n = ekiStep G Γ y Δt (particleNudge lam uCurr uPrev) n` holds if and only if
`(√Δt)⁻¹ • (uNext n - uCurr n) = lam • ((√Δt)⁻¹ • (uCurr n - uPrev n)) +
√Δt • ekiStepField G Γ y Δt (particleNudge lam uCurr uPrev) n`. -/
theorem ekiPlusStep_iff_dividedDiff {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) {Δt : ℝ} (hΔt : 0 < Δt) (lam : ℝ)
    (uNext uCurr uPrev : ι → EuclideanSpace ℝ d) (n : ι) :
    uNext n = ekiStep G Γ y Δt (particleNudge lam uCurr uPrev) n ↔
      (Real.sqrt Δt)⁻¹ • (uNext n - uCurr n) =
        lam • ((Real.sqrt Δt)⁻¹ • (uCurr n - uPrev n)) +
          Real.sqrt Δt • ekiStepField G Γ y Δt (particleNudge lam uCurr uPrev) n := by
  have hs_ne : Real.sqrt Δt ≠ 0 := (Real.sqrt_pos.2 hΔt).ne'
  have hmul : (Real.sqrt Δt)⁻¹ * Δt = Real.sqrt Δt :=
    calc (Real.sqrt Δt)⁻¹ * Δt
        = (Real.sqrt Δt)⁻¹ * (Real.sqrt Δt * Real.sqrt Δt) := by rw [Real.mul_self_sqrt hΔt.le]
      _ = Real.sqrt Δt := inv_mul_cancel_left₀ hs_ne (Real.sqrt Δt)
  constructor
  · intro h
    rw [h, ekiStep_apply, particleNudge_apply]
    have hsub : uCurr n + lam • (uCurr n - uPrev n) +
        Δt • ekiStepField G Γ y Δt (particleNudge lam uCurr uPrev) n - uCurr n =
          lam • (uCurr n - uPrev n) +
            Δt • ekiStepField G Γ y Δt (particleNudge lam uCurr uPrev) n := by abel
    rw [hsub, smul_add, smul_comm (Real.sqrt Δt)⁻¹ lam, smul_smul (Real.sqrt Δt)⁻¹ Δt, hmul]
  · intro h
    have hcancel : Real.sqrt Δt * lam * (Real.sqrt Δt)⁻¹ = lam := by field_simp
    have hsmul := congr_arg (fun v : EuclideanSpace ℝ d ↦ Real.sqrt Δt • v) h
    rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul, smul_add, smul_smul, smul_smul, hcancel,
      smul_smul, Real.mul_self_sqrt hΔt.le] at hsmul
    rw [ekiStep_apply, particleNudge_apply, sub_eq_iff_eq_add.mp hsmul]
    abel

/-- Algebraic equivalence for the `-` step sign written in Appendix A: for `0 < Δt`, the update
`uNext n = particleNudge lam uCurr uPrev n -
Δt • ekiStepField G Γ y Δt (particleNudge lam uCurr uPrev) n` holds if and only if
`(√Δt)⁻¹ • (uNext n - uCurr n) = lam • ((√Δt)⁻¹ • (uCurr n - uPrev n)) -
√Δt • ekiStepField G Γ y Δt (particleNudge lam uCurr uPrev) n`. -/
theorem ekiMinusStep_iff_dividedDiff {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) {Δt : ℝ} (hΔt : 0 < Δt) (lam : ℝ)
    (uNext uCurr uPrev : ι → EuclideanSpace ℝ d) (n : ι) :
    uNext n = particleNudge lam uCurr uPrev n -
        Δt • ekiStepField G Γ y Δt (particleNudge lam uCurr uPrev) n ↔
      (Real.sqrt Δt)⁻¹ • (uNext n - uCurr n) =
        lam • ((Real.sqrt Δt)⁻¹ • (uCurr n - uPrev n)) -
          Real.sqrt Δt • ekiStepField G Γ y Δt (particleNudge lam uCurr uPrev) n := by
  have hs_ne : Real.sqrt Δt ≠ 0 := (Real.sqrt_pos.2 hΔt).ne'
  have hmul : (Real.sqrt Δt)⁻¹ * Δt = Real.sqrt Δt :=
    calc (Real.sqrt Δt)⁻¹ * Δt
        = (Real.sqrt Δt)⁻¹ * (Real.sqrt Δt * Real.sqrt Δt) := by rw [Real.mul_self_sqrt hΔt.le]
      _ = Real.sqrt Δt := inv_mul_cancel_left₀ hs_ne (Real.sqrt Δt)
  constructor
  · intro h
    rw [h, particleNudge_apply]
    have hsub : uCurr n + lam • (uCurr n - uPrev n) -
        Δt • ekiStepField G Γ y Δt (particleNudge lam uCurr uPrev) n - uCurr n =
          lam • (uCurr n - uPrev n) -
            Δt • ekiStepField G Γ y Δt (particleNudge lam uCurr uPrev) n := by abel
    rw [hsub, smul_sub, smul_comm (Real.sqrt Δt)⁻¹ lam, smul_smul (Real.sqrt Δt)⁻¹ Δt, hmul]
  · intro h
    have hcancel : Real.sqrt Δt * lam * (Real.sqrt Δt)⁻¹ = lam := by field_simp
    have hsmul := congr_arg (fun v : EuclideanSpace ℝ d ↦ Real.sqrt Δt • v) h
    rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul, smul_sub, smul_smul, smul_smul, hcancel,
      smul_smul, Real.mul_self_sqrt hΔt.le] at hsmul
    rw [particleNudge_apply, sub_eq_iff_eq_add.mp hsmul]
    abel

/-- Specialization of `Optimization.ekiMinusStep_iff_dividedDiff` to `originalMomentum j =
(j - 1) / (j + 2)`. -/
theorem ekiMinusStep_originalMomentum_iff_dividedDiff {ι d k : Type*} [Fintype ι] [Fintype k]
    [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) {Δt : ℝ} (hΔt : 0 < Δt) (j : ℕ)
    (uNext uCurr uPrev : ι → EuclideanSpace ℝ d) (n : ι) :
    uNext n = particleNudge (originalMomentum j) uCurr uPrev n -
        Δt • ekiStepField G Γ y Δt (particleNudge (originalMomentum j) uCurr uPrev) n ↔
      (Real.sqrt Δt)⁻¹ • (uNext n - uCurr n) =
        (((j : ℝ) - 1) / ((j : ℝ) + 2)) • ((Real.sqrt Δt)⁻¹ • (uCurr n - uPrev n)) -
          Real.sqrt Δt •
            ekiStepField G Γ y Δt (particleNudge (originalMomentum j) uCurr uPrev) n := by
  rw [← originalMomentum_apply j]
  exact ekiMinusStep_iff_dividedDiff G Γ y hΔt (originalMomentum j) uNext uCurr uPrev n

/-- Exact `√Δt`-divided-difference identity for `Optimization.nesterovEkiSeq` (`+` sign of
Algorithm 1) at any positive step size `0 < Δt`. -/
theorem nesterovEki_dividedDiff_eq {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) {Δt : ℝ} (hΔt : 0 < Δt) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    (Real.sqrt Δt)⁻¹ •
        (nesterovEkiSeq G Γ y Δt lam u₀ (j + 1) n - nesterovEkiSeq G Γ y Δt lam u₀ j n) =
      lam j • ((Real.sqrt Δt)⁻¹ •
        (nesterovEkiSeq G Γ y Δt lam u₀ j n - nesterovEkiSeq G Γ y Δt lam u₀ (j - 1) n)) +
          Real.sqrt Δt • ekiStepField G Γ y Δt (nesterovEkiNudged G Γ y Δt lam u₀ j) n := by
  rw [nesterovEkiNudged_def]
  exact (ekiPlusStep_iff_dividedDiff G Γ y hΔt (lam j)
    (nesterovEkiSeq G Γ y Δt lam u₀ (j + 1)) (nesterovEkiSeq G Γ y Δt lam u₀ j)
    (nesterovEkiSeq G Γ y Δt lam u₀ (j - 1)) n).mp
    (congr_fun (nesterovEkiSeq_succ G Γ y Δt lam u₀ j) n)

/-- Subtraction-free `√Δt`-divided-difference identity for `Optimization.nesterovEkiSeq` at
iteration `j + 1` (`0 < Δt`). -/
theorem nesterovEki_dividedDiff_succ_eq {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) {Δt : ℝ} (hΔt : 0 < Δt) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    (Real.sqrt Δt)⁻¹ •
        (nesterovEkiSeq G Γ y Δt lam u₀ (j + 2) n - nesterovEkiSeq G Γ y Δt lam u₀ (j + 1) n) =
      lam (j + 1) • ((Real.sqrt Δt)⁻¹ •
        (nesterovEkiSeq G Γ y Δt lam u₀ (j + 1) n - nesterovEkiSeq G Γ y Δt lam u₀ j n)) +
          Real.sqrt Δt • ekiStepField G Γ y Δt (nesterovEkiNudged G Γ y Δt lam u₀ (j + 1)) n :=
  nesterovEki_dividedDiff_eq G Γ y hΔt lam u₀ (j + 1) n

/-- Specialization of `Optimization.nesterovEki_dividedDiff_eq` to Nesterov's rational schedule
`Optimization.originalMomentum` (`λ_j = (j - 1) / (j + 2)`). -/
theorem nesterovEki_dividedDiff_originalMomentum_eq {ι d k : Type*} [Fintype ι] [Fintype k]
    [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    (Real.sqrt Δt)⁻¹ •
        (nesterovEkiSeq G Γ y Δt originalMomentum u₀ (j + 1) n -
          nesterovEkiSeq G Γ y Δt originalMomentum u₀ j n) =
      (((j : ℝ) - 1) / ((j : ℝ) + 2)) • ((Real.sqrt Δt)⁻¹ •
        (nesterovEkiSeq G Γ y Δt originalMomentum u₀ j n -
          nesterovEkiSeq G Γ y Δt originalMomentum u₀ (j - 1) n)) +
          Real.sqrt Δt •
            ekiStepField G Γ y Δt (nesterovEkiNudged G Γ y Δt originalMomentum u₀ j) n := by
  rw [← originalMomentum_apply j]
  exact nesterovEki_dividedDiff_eq G Γ y hΔt originalMomentum u₀ j n

/-- Output ensemble `u_{J + 1}` of Nesterov-accelerated EKI using
`Optimization.originalMomentum` (`λ_j = (j - 1) / (j + 2)`). -/
def nesterovEkiAlgorithm {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) (J : ℕ) :
    ι → EuclideanSpace ℝ d :=
  nesterovEkiSeq G Γ y Δt originalMomentum u₀ (J + 1)

/-- Defining formula for `Optimization.nesterovEkiAlgorithm`. -/
theorem nesterovEkiAlgorithm_def {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) (J : ℕ) :
    nesterovEkiAlgorithm G Γ y Δt u₀ J =
      nesterovEkiSeq G Γ y Δt originalMomentum u₀ (J + 1) := rfl

@[simp, grind =]
theorem nesterovEkiAlgorithm_apply {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) (J : ℕ) (n : ι) :
    nesterovEkiAlgorithm G Γ y Δt u₀ J n =
      nesterovEkiSeq G Γ y Δt originalMomentum u₀ (J + 1) n := rfl

@[simp]
theorem nesterovEkiAlgorithm_zero {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) :
    nesterovEkiAlgorithm G Γ y Δt u₀ 0 = ekiStep G Γ y Δt u₀ :=
  nesterovEkiSeq_one G Γ y Δt originalMomentum u₀

/-- One-step recursion for `Optimization.nesterovEkiAlgorithm`. -/
theorem nesterovEkiAlgorithm_succ {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) (J : ℕ) :
    nesterovEkiAlgorithm G Γ y Δt u₀ (J + 1) = ekiStep G Γ y Δt
      (particleNudge (originalMomentum (J + 1)) (nesterovEkiAlgorithm G Γ y Δt u₀ J)
        (nesterovEkiSeq G Γ y Δt originalMomentum u₀ J)) :=
  nesterovEkiSeq_add_two G Γ y Δt originalMomentum u₀ J

/-- Every output particle of `Optimization.nesterovEkiAlgorithm` on a nonempty ensemble lies in
`affineSpan ℝ (Set.range u₀)`. -/
theorem nesterovEkiAlgorithm_mem_affineSpan {ι d k : Type*} [Fintype ι] [Nonempty ι]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) (J : ℕ) (n : ι) :
    nesterovEkiAlgorithm G Γ y Δt u₀ J n ∈ affineSpan ℝ (Set.range u₀) :=
  nesterovEkiSeq_mem_affineSpan G Γ y Δt originalMomentum u₀ (J + 1) n

/-- Every output particle of `Optimization.nesterovEkiAlgorithm` lies in
`Submodule.span ℝ (Set.range u₀)`. -/
theorem nesterovEkiAlgorithm_mem_span {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (Δt : ℝ) (u₀ : ι → EuclideanSpace ℝ d) (J : ℕ) (n : ι) :
    nesterovEkiAlgorithm G Γ y Δt u₀ J n ∈ Submodule.span ℝ (Set.range u₀) :=
  nesterovEkiSeq_mem_span G Γ y Δt originalMomentum u₀ (J + 1) n

end DividedDifference

/-! ### 2. Second-order little-$o$ Taylor expansions and nudged trajectory ansatz -/

section TaylorAndAnsatz

private lemma tendsto_sqrt_nhdsWithin_Ioi_zero :
    Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds

private lemma tendsto_sqrt_nhdsWithin_zero :
    Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_sqrt_nhdsWithin_Ioi_zero,
    eventually_mem_nhdsWithin.mono fun _ hΔt ↦ (Real.sqrt_pos.2 hΔt).ne'⟩

private lemma isLittleO_id_sqrt_nhdsWithin :
    (fun Δt : ℝ ↦ Δt) =o[𝓝[>] (0 : ℝ)] (fun Δt : ℝ ↦ Real.sqrt Δt) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (sq_pos_of_pos hc))] with Δt hpos hlt
  have hs_pos : 0 < Real.sqrt Δt := Real.sqrt_pos.2 hpos
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg hs_pos.le]
  calc Δt = Real.sqrt Δt * Real.sqrt Δt := (Real.mul_self_sqrt hpos.le).symm
    _ ≤ c * Real.sqrt Δt :=
      mul_le_mul_of_nonneg_right ((Real.sqrt_lt' hc).2 hlt).le hs_pos.le

section NormedSpaceTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order Peano Taylor expansion on any real normed space: if `U : ℝ → E` is `C²` at `t`,
then `U(t + h) - (U(t) + h • U'(t) + (h^2 / 2) • U''(t)) = o(h^2)` as `h → 0`. -/
theorem taylor_second_order_isLittleO {U : ℝ → E} {t : ℝ} (hU : ContDiffAt ℝ 2 U t) :
    (fun h : ℝ ↦ U (t + h) - (U t + h • deriv U t + (h ^ 2 / 2) • deriv (deriv U) t)) =o[𝓝 0]
      (fun h : ℝ ↦ h ^ 2) := by
  have hev : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ U x := by
    filter_upwards [hU.eventually (by simp)] with x hx
    exact (ContDiffAt.of_le hx (by norm_num)).differentiableAt_one
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set s := Metric.ball t δ
  have hs_nhds : 𝓝[s] t = 𝓝 t := nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds t hδ)
  have hd2 : HasDerivAt (deriv U) (deriv (deriv U) t) t :=
    (hU.derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt_one.hasDerivAt
  let f : ℝ → E := fun x ↦
    U x - (U t + (x - t) • deriv U t + ((x - t) ^ 2 / 2) • deriv (deriv U) t)
  let f' : ℝ → E := fun x ↦ deriv U x - deriv U t - (x - t) • deriv (deriv U) t
  have hff' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x := by
    intro x hx
    have hUx : HasDerivAt U (deriv U x) x := (hball x hx).hasDerivAt
    have hsub_id : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := (hasDerivAt_id x).sub_const t
    have hlin : HasDerivAt (fun y : ℝ ↦ (y - t) • deriv U t) (deriv U t) x := by
      simpa using hsub_id.smul_const (deriv U t)
    have hquad : HasDerivAt (fun y : ℝ ↦ ((y - t) ^ 2 / 2) • deriv (deriv U) t)
        ((x - t) • deriv (deriv U) t) x := by
      have hsc : HasDerivAt (fun y : ℝ ↦ (y - t) ^ 2 / 2) (x - t) x :=
        ((hsub_id.pow 2).div_const 2).congr_deriv (by ring)
      exact hsc.smul_const (deriv (deriv U) t)
    have hsum : HasDerivAt (fun y ↦ U t + (y - t) • deriv U t +
        ((y - t) ^ 2 / 2) • deriv (deriv U) t)
        (deriv U t + (x - t) • deriv (deriv U) t) x :=
      (hlin.const_add (U t)).add hquad
    exact ((hUx.sub hsum).congr_deriv (by dsimp [f']; abel)).hasDerivWithinAt
  have hf'_o : f' =o[𝓝[s] t] (fun x : ℝ ↦ (x - t) ^ 1) := by
    rw [hs_nhds]
    simpa only [f', pow_one] using hasDerivAt_iff_isLittleO.mp hd2
  have hf_o := Convex.isLittleO_pow_succ_real (convex_ball t δ) (Metric.mem_ball_self hδ)
    hff' hf'_o
  rw [hs_nhds] at hf_o
  have hft : f t = 0 := by simp [f]
  simp only [hft, sub_zero] at hf_o
  have hcomp : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  simpa [f, Function.comp_def] using hf_o.comp_tendsto hcomp

/-- Forward divided-difference expansion for nonzero step `h → 0`: if `ContDiffAt ℝ 2 U t`, then
`h⁻¹ • (U(t + h) - U(t)) - (U'(t) + (h / 2) • U''(t)) = o(h)` along `𝓝[≠] 0`. -/
theorem forward_dividedDiff_isLittleO_step {U : ℝ → E} {t : ℝ} (hU : ContDiffAt ℝ 2 U t) :
    (fun h : ℝ ↦ h⁻¹ • (U (t + h) - U t) - (deriv U t + (h / 2) • deriv (deriv U) t)) =o[𝓝[≠] 0]
      (fun h : ℝ ↦ h) := by
  have htay := (taylor_second_order_isLittleO hU).mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  rw [isLittleO_iff] at htay ⊢
  intro c hc
  filter_upwards [htay hc, self_mem_nhdsWithin] with h hh hne
  have hne' : h ≠ 0 := mem_compl_singleton_iff.mp hne
  have halg : h⁻¹ • (U (t + h) - U t) - (deriv U t + (h / 2) • deriv (deriv U) t) =
      h⁻¹ • (U (t + h) - (U t + h • deriv U t + (h ^ 2 / 2) • deriv (deriv U) t)) := by
    have h1 : h⁻¹ * h = 1 := inv_mul_cancel₀ hne'
    have h2 : h⁻¹ * (h ^ 2 / 2) = h / 2 := by field_simp
    conv_rhs => rw [smul_sub, smul_add, smul_add, smul_smul, h1, one_smul, smul_smul, h2]
    module
  rw [halg, norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne')]
  calc ‖U (t + h) - (U t + h • deriv U t + (h ^ 2 / 2) • deriv (deriv U) t)‖
      ≤ c * ‖h ^ 2‖ := hh
    _ = |h| * (c * ‖h‖) := by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]; ring

/-- Backward divided-difference expansion for nonzero step `h → 0`: if `ContDiffAt ℝ 2 U t`, then
`h⁻¹ • (U(t) - U(t - h)) - (U'(t) - (h / 2) • U''(t)) = o(h)` along `𝓝[≠] 0`. -/
theorem backward_dividedDiff_isLittleO_step {U : ℝ → E} {t : ℝ} (hU : ContDiffAt ℝ 2 U t) :
    (fun h : ℝ ↦ h⁻¹ • (U t - U (t - h)) - (deriv U t - (h / 2) • deriv (deriv U) t)) =o[𝓝[≠] 0]
      (fun h : ℝ ↦ h) := by
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ hh ↦ neg_ne_zero.mpr (mem_compl_singleton_iff.mp hh)⟩
  have hf := ((forward_dividedDiff_isLittleO_step hU).comp_tendsto hneg).neg_right
  refine (hf.congr_left fun h ↦ ?_).congr_right fun h ↦ neg_neg h
  dsimp only [Function.comp_def]
  rw [← sub_eq_add_neg t h, inv_neg, neg_smul, neg_div 2 h, neg_smul, ← smul_neg, neg_sub]
  abel

/-- Forward `√Δt` divided-difference Taylor expansion as `Δt → 0⁺`: for `ContDiffAt ℝ 2 U t`,
`(√Δt)⁻¹ • (U(t + √Δt) - U(t)) - (U'(t) + (√Δt / 2) • U''(t)) = o(√Δt)` along `𝓝[>] 0`. -/
theorem forward_dividedDiff_isLittleO_sqrt {U : ℝ → E} {t : ℝ} (hU : ContDiffAt ℝ 2 U t) :
    (fun Δt : ℝ ↦ (Real.sqrt Δt)⁻¹ • (U (t + Real.sqrt Δt) - U t) -
      (deriv U t + (Real.sqrt Δt / 2) • deriv (deriv U) t)) =o[𝓝[>] 0]
        (fun Δt : ℝ ↦ Real.sqrt Δt) :=
  (forward_dividedDiff_isLittleO_step hU).comp_tendsto tendsto_sqrt_nhdsWithin_zero

/-- Backward `√Δt` divided-difference Taylor expansion as `Δt → 0⁺`: for `ContDiffAt ℝ 2 U t`,
`(√Δt)⁻¹ • (U(t) - U(t - √Δt)) - (U'(t) - (√Δt / 2) • U''(t)) = o(√Δt)` along `𝓝[>] 0`. -/
theorem backward_dividedDiff_isLittleO_sqrt {U : ℝ → E} {t : ℝ} (hU : ContDiffAt ℝ 2 U t) :
    (fun Δt : ℝ ↦ (Real.sqrt Δt)⁻¹ • (U t - U (t - Real.sqrt Δt)) -
      (deriv U t - (Real.sqrt Δt / 2) • deriv (deriv U) t)) =o[𝓝[>] 0]
        (fun Δt : ℝ ↦ Real.sqrt Δt) :=
  (backward_dividedDiff_isLittleO_step hU).comp_tendsto tendsto_sqrt_nhdsWithin_zero

end NormedSpaceTaylor

/-- Continuous-trajectory nudged ensemble ansatz (`\label{eq:v_about_t}`):
`v_n(t, Δt) = U_n(t) + lamOfStep(Δt) • (U_n(t) - U_n(t - √Δt))`. -/
def ansatzNudged {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (lamOfStep : ℝ → ℝ) (U : ι → ℝ → E) (t Δt : ℝ) : ι → E :=
  fun n ↦ U n t + lamOfStep Δt • (U n t - U n (t - Real.sqrt Δt))

/-- Defining formula for `Optimization.ansatzNudged`. -/
theorem ansatzNudged_def {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (lamOfStep : ℝ → ℝ) (U : ι → ℝ → E) (t Δt : ℝ) :
    ansatzNudged lamOfStep U t Δt =
      fun n ↦ U n t + lamOfStep Δt • (U n t - U n (t - Real.sqrt Δt)) := rfl

@[simp, grind =]
theorem ansatzNudged_apply {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (lamOfStep : ℝ → ℝ) (U : ι → ℝ → E) (t Δt : ℝ) (n : ι) :
    ansatzNudged lamOfStep U t Δt n =
      U n t + lamOfStep Δt • (U n t - U n (t - Real.sqrt Δt)) := rfl

/-- `Optimization.ansatzNudged` coincides with `Optimization.particleNudge` applied to the time
slices `U · t` and `U · (t - √Δt)`. -/
theorem ansatzNudged_eq_particleNudge {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (lamOfStep : ℝ → ℝ) (U : ι → ℝ → E) (t Δt : ℝ) :
    ansatzNudged lamOfStep U t Δt =
      particleNudge (lamOfStep Δt) (fun n ↦ U n t) (fun n ↦ U n (t - Real.sqrt Δt)) := by
  ext n; rw [ansatzNudged_apply, particleNudge_apply]

/-- Continuous-index rational momentum coefficient `(t / √Δt + 1) / (t / √Δt + 4)` obtained by
substituting `j = t / √Δt + 2` (from `t = (j - 2) √Δt`) into `(j - 1) / (j + 2)`. -/
def ansatzMomentumPlus (t Δt : ℝ) : ℝ :=
  (t / Real.sqrt Δt + 1) / (t / Real.sqrt Δt + 4)

/-- Defining formula for `Optimization.ansatzMomentumPlus`. -/
theorem ansatzMomentumPlus_def (t Δt : ℝ) :
    ansatzMomentumPlus t Δt = (t / Real.sqrt Δt + 1) / (t / Real.sqrt Δt + 4) := rfl

@[simp, grind =]
theorem ansatzMomentumPlus_apply (t Δt : ℝ) :
    ansatzMomentumPlus t Δt = (t / Real.sqrt Δt + 1) / (t / Real.sqrt Δt + 4) := rfl

/-- Continuous-index rational momentum coefficient `(t / √Δt - 3) / (t / √Δt)` obtained by
substituting the literal relation `j = t / √Δt - 2` into `(j - 1) / (j + 2)`. -/
def ansatzMomentumMinus (t Δt : ℝ) : ℝ :=
  (t / Real.sqrt Δt - 3) / (t / Real.sqrt Δt)

/-- Defining formula for `Optimization.ansatzMomentumMinus`. -/
theorem ansatzMomentumMinus_def (t Δt : ℝ) :
    ansatzMomentumMinus t Δt = (t / Real.sqrt Δt - 3) / (t / Real.sqrt Δt) := rfl

@[simp, grind =]
theorem ansatzMomentumMinus_apply (t Δt : ℝ) :
    ansatzMomentumMinus t Δt = (t / Real.sqrt Δt - 3) / (t / Real.sqrt Δt) := rfl

/-- For `0 < t` and `0 < Δt`, `ansatzMomentumMinus t Δt` equals `1 - 3 * √Δt / t` identically. -/
theorem ansatzMomentumMinus_eq {t Δt : ℝ} (ht : 0 < t) (hΔt : 0 < Δt) :
    ansatzMomentumMinus t Δt = 1 - 3 * Real.sqrt Δt / t := by
  have hs_ne : Real.sqrt Δt ≠ 0 := (Real.sqrt_pos.2 hΔt).ne'
  have ht_ne : t ≠ 0 := ht.ne'
  rw [ansatzMomentumMinus_apply]
  field_simp

/-- Exact algebraic remainder `ansatzMomentumPlus t Δt - (1 - 3 * √Δt / t) =
12 * Δt / (t * (t + 4 * √Δt))` for `0 < t` and `0 < Δt`. -/
theorem ansatzMomentumPlus_sub_eq {t Δt : ℝ} (ht : 0 < t) (hΔt : 0 < Δt) :
    ansatzMomentumPlus t Δt - (1 - 3 * Real.sqrt Δt / t) =
      12 * Δt / (t * (t + 4 * Real.sqrt Δt)) := by
  rw [ansatzMomentumPlus_apply]
  set s := Real.sqrt Δt
  have hs_pos : 0 < s := Real.sqrt_pos.2 hΔt
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have ht_ne : t ≠ 0 := ht.ne'
  have hd1 : t / s + 4 ≠ 0 := by positivity
  have hd2 : t + 4 * s ≠ 0 := by positivity
  have hsq : Δt = s ^ 2 := (Real.sq_sqrt hΔt.le).symm
  rw [hsq]
  field_simp
  ring

/-- For `0 < t` and `0 < Δt`, the rational momentum expressions `ansatzMomentumPlus t Δt`
(from `j = t / √Δt + 2`) and `ansatzMomentumMinus t Δt` (from `j = t / √Δt - 2`) are distinct,
differing by `12 * Δt / (t * (t + 4 * √Δt)) > 0`. -/
theorem ansatzMomentumPlus_ne_ansatzMomentumMinus {t Δt : ℝ} (ht : 0 < t) (hΔt : 0 < Δt) :
    ansatzMomentumPlus t Δt ≠ ansatzMomentumMinus t Δt := by
  intro heq
  have hsub : ansatzMomentumPlus t Δt - (1 - 3 * Real.sqrt Δt / t) = 0 := by
    rw [heq, ansatzMomentumMinus_eq ht hΔt, sub_self]
  rw [ansatzMomentumPlus_sub_eq ht hΔt] at hsub
  have hs_pos : 0 < Real.sqrt Δt := Real.sqrt_pos.2 hΔt
  have hpos : 0 < 12 * Δt / (t * (t + 4 * Real.sqrt Δt)) := by positivity
  linarith

/-- For `0 < t`, `ansatzMomentumPlus t Δt - (1 - 3 * √Δt / t) = O(Δt)` as `Δt → 0⁺`. -/
theorem isBigO_ansatzMomentumPlus_sub_step {t : ℝ} (ht : 0 < t) :
    (fun Δt : ℝ ↦ ansatzMomentumPlus t Δt - (1 - 3 * Real.sqrt Δt / t)) =O[𝓝[>] 0]
      (fun Δt : ℝ ↦ Δt) := by
  refine IsBigO.of_bound (12 / t ^ 2) ?_
  filter_upwards [self_mem_nhdsWithin] with Δt hΔt
  have hΔt_pos : 0 < Δt := hΔt
  have hs_pos : 0 < Real.sqrt Δt := Real.sqrt_pos.2 hΔt_pos
  rw [ansatzMomentumPlus_sub_eq ht hΔt_pos, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg hΔt_pos.le]
  calc 12 * Δt / (t * (t + 4 * Real.sqrt Δt))
      ≤ 12 * Δt / t ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    _ = 12 / t ^ 2 * Δt := by ring

/-- For `0 < t`, `ansatzMomentumPlus t Δt = 1 - 3 * √Δt / t + o(√Δt)` as `Δt → 0⁺`. -/
theorem isLittleO_ansatzMomentumPlus_sub_sqrt {t : ℝ} (ht : 0 < t) :
    (fun Δt : ℝ ↦ ansatzMomentumPlus t Δt - (1 - 3 * Real.sqrt Δt / t)) =o[𝓝[>] 0]
      (fun Δt : ℝ ↦ Real.sqrt Δt) :=
  (isBigO_ansatzMomentumPlus_sub_step ht).trans_isLittleO isLittleO_id_sqrt_nhdsWithin

/-- For `0 < t`, `ansatzMomentumMinus t Δt = 1 - 3 * √Δt / t + o(√Δt)` as `Δt → 0⁺`. -/
theorem isLittleO_ansatzMomentumMinus_sub_sqrt {t : ℝ} (ht : 0 < t) :
    (fun Δt : ℝ ↦ ansatzMomentumMinus t Δt - (1 - 3 * Real.sqrt Δt / t)) =o[𝓝[>] 0]
      (fun Δt : ℝ ↦ Real.sqrt Δt) := by
  refine (isLittleO_zero (fun Δt : ℝ ↦ Real.sqrt Δt) (𝓝[>] 0)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with Δt hΔt
  rw [ansatzMomentumMinus_eq ht hΔt, sub_self]

/-- Any step-dependent momentum coefficient `lamOfStep` with asymptotic expansion
`1 - 3 * √Δt / t + o(√Δt)` as `Δt → 0⁺` is bounded (`=O[𝓝[>] 0] 1`). -/
theorem isBigO_one_of_sub_three_sqrt_div_isLittleO {lamOfStep : ℝ → ℝ} {t : ℝ}
    (hlam : (fun Δt : ℝ ↦ lamOfStep Δt - (1 - 3 * Real.sqrt Δt / t)) =o[𝓝[>] 0]
      (fun Δt : ℝ ↦ Real.sqrt Δt)) :
    lamOfStep =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hsqrt_o : (fun Δt : ℝ ↦ Real.sqrt Δt) =o[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr tendsto_sqrt_nhdsWithin_Ioi_zero
  have hrem0 : Tendsto (fun Δt : ℝ ↦ lamOfStep Δt - (1 - 3 * Real.sqrt Δt / t)) (𝓝[>] 0) (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (hlam.trans hsqrt_o)
  have hbase_t : Tendsto (fun Δt : ℝ ↦ 1 - 3 * Real.sqrt Δt / t) (𝓝[>] 0) (𝓝 1) := by
    have hmul : Tendsto (fun Δt : ℝ ↦ 3 * Real.sqrt Δt / t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_sqrt_nhdsWithin_Ioi_zero.const_mul 3).div_const t
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmul
  have htot : Tendsto lamOfStep (𝓝[>] 0) (𝓝 1) := by simpa using hbase_t.add hrem0
  exact htot.isBigO_one ℝ

/-- For `0 < t`, `ansatzMomentumPlus t` is `=O[𝓝[>] 0] 1`. -/
theorem isBigO_ansatzMomentumPlus_one {t : ℝ} (ht : 0 < t) :
    ansatzMomentumPlus t =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  isBigO_one_of_sub_three_sqrt_div_isLittleO (isLittleO_ansatzMomentumPlus_sub_sqrt ht)

/-- For `0 < t`, `ansatzMomentumMinus t` is `=O[𝓝[>] 0] 1`. -/
theorem isBigO_ansatzMomentumMinus_one {t : ℝ} (ht : 0 < t) :
    ansatzMomentumMinus t =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  isBigO_one_of_sub_three_sqrt_div_isLittleO (isLittleO_ansatzMomentumMinus_sub_sqrt ht)

/-- First-order Taylor expansion of the nudged particle ansatz (`\label{eq:v_about_t}`): on any
real normed space `E`, if `lamOfStep =O[𝓝[>] 0] 1` and `HasDerivAt (U n) (deriv (U n) t) t`, then
`ansatzNudged lamOfStep U t Δt n - (U n t + (√Δt * lamOfStep Δt) • deriv (U n) t) = o(√Δt)` as
`Δt → 0⁺`. -/
theorem ansatzNudged_sub_isLittleO_sqrt {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lamOfStep : ℝ → ℝ} (hlam : lamOfStep =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)))
    {U : ι → ℝ → E} {t : ℝ} {n : ι} (hU : HasDerivAt (U n) (deriv (U n) t) t) :
    (fun Δt : ℝ ↦ ansatzNudged lamOfStep U t Δt n -
      (U n t + (Real.sqrt Δt * lamOfStep Δt) • deriv (U n) t)) =o[𝓝[>] 0]
        (fun Δt : ℝ ↦ Real.sqrt Δt) := by
  have hd_o : (fun h : ℝ ↦ U n (t + h) - U n t - h • deriv (U n) t) =o[𝓝 0] (fun h : ℝ ↦ h) := by
    have hcomp : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    simpa [Function.comp_def] using (hasDerivAt_iff_isLittleO.mp hU).comp_tendsto hcomp
  have hneg_sqrt : Tendsto (fun Δt : ℝ ↦ -Real.sqrt Δt) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_sqrt_nhdsWithin_Ioi_zero.neg
  have hback_o : (fun Δt : ℝ ↦
      (U n t - U n (t - Real.sqrt Δt)) - Real.sqrt Δt • deriv (U n) t) =o[𝓝[>] 0]
        (fun Δt : ℝ ↦ Real.sqrt Δt) := by
    have hc := (hd_o.comp_tendsto hneg_sqrt).neg_left.neg_right
    refine (hc.congr_left fun Δt ↦ ?_).congr_right fun Δt ↦ neg_neg (Real.sqrt Δt)
    dsimp only [Function.comp_def]
    rw [← sub_eq_add_neg t (Real.sqrt Δt), neg_smul, sub_neg_eq_add]
    abel
  refine ((hlam.smul_isLittleO hback_o).congr_left fun Δt ↦ ?_).congr_right
    fun Δt ↦ one_smul ℝ (Real.sqrt Δt)
  rw [ansatzNudged_apply, smul_sub, smul_smul, mul_comm (lamOfStep Δt) (Real.sqrt Δt)]
  abel

/-- Specialization of `Optimization.ansatzNudged_sub_isLittleO_sqrt` to
`Optimization.ansatzMomentumPlus` (`0 < t`). -/
theorem ansatzNudged_ansatzMomentumPlus_sub_isLittleO_sqrt {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ι → ℝ → E} {t : ℝ} (ht : 0 < t) {n : ι}
    (hU : HasDerivAt (U n) (deriv (U n) t) t) :
    (fun Δt : ℝ ↦ ansatzNudged (ansatzMomentumPlus t) U t Δt n -
      (U n t + (Real.sqrt Δt * ansatzMomentumPlus t Δt) • deriv (U n) t)) =o[𝓝[>] 0]
        (fun Δt : ℝ ↦ Real.sqrt Δt) :=
  ansatzNudged_sub_isLittleO_sqrt (isBigO_ansatzMomentumPlus_one ht) hU

/-- Specialization of `Optimization.ansatzNudged_sub_isLittleO_sqrt` to
`Optimization.ansatzMomentumMinus` (`0 < t`). -/
theorem ansatzNudged_ansatzMomentumMinus_sub_isLittleO_sqrt {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ι → ℝ → E} {t : ℝ} (ht : 0 < t) {n : ι}
    (hU : HasDerivAt (U n) (deriv (U n) t) t) :
    (fun Δt : ℝ ↦ ansatzNudged (ansatzMomentumMinus t) U t Δt n -
      (U n t + (Real.sqrt Δt * ansatzMomentumMinus t Δt) • deriv (U n) t)) =o[𝓝[>] 0]
        (fun Δt : ℝ ↦ Real.sqrt Δt) :=
  ansatzNudged_sub_isLittleO_sqrt (isBigO_ansatzMomentumMinus_one ht) hU

/-- As `Δt → 0⁺`, `ansatzNudged lamOfStep U t Δt` converges in the product topology to the
unperturbed ensemble `fun n ↦ U n t` whenever `lamOfStep =O[𝓝[>] 0] 1` and each `U n` is
continuous at `t`. -/
theorem tendsto_ansatzNudged_of_continuousAt {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lamOfStep : ℝ → ℝ} (hlam : lamOfStep =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)))
    {U : ι → ℝ → E} {t : ℝ} (hU : ∀ n, ContinuousAt (U n) t) :
    Tendsto (fun Δt : ℝ ↦ ansatzNudged lamOfStep U t Δt) (𝓝[>] 0) (𝓝 (fun n ↦ U n t)) := by
  rw [tendsto_pi_nhds]
  intro n
  have hshift : Tendsto (fun Δt : ℝ ↦ t - Real.sqrt Δt) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub tendsto_sqrt_nhdsWithin_Ioi_zero
  have hdiff0 : Tendsto (fun Δt : ℝ ↦ U n t - U n (t - Real.sqrt Δt)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := U n t)).sub ((hU n).tendsto.comp hshift)
  have hsmul_o : (fun Δt : ℝ ↦ lamOfStep Δt • (U n t - U n (t - Real.sqrt Δt))) =o[𝓝[>] 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [one_smul] using hlam.smul_isLittleO ((isLittleO_one_iff ℝ).mpr hdiff0)
  have hsmul0 : Tendsto (fun Δt : ℝ ↦ lamOfStep Δt • (U n t - U n (t - Real.sqrt Δt)))
      (𝓝[>] 0) (𝓝 0) := (isLittleO_one_iff ℝ).mp hsmul_o
  have hadd := (tendsto_const_nhds (x := U n t)).add hsmul0
  rw [add_zero] at hadd
  exact hadd.congr fun _ ↦ rfl

/-- As `Δt → 0⁺`, `ansatzNudged lamOfStep U t Δt` converges to `fun n ↦ U n t` whenever
`lamOfStep =O[𝓝[>] 0] 1` and every particle trajectory has derivative `deriv (U n) t` at `t`. -/
theorem tendsto_ansatzNudged {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lamOfStep : ℝ → ℝ} (hlam : lamOfStep =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)))
    {U : ι → ℝ → E} {t : ℝ} (hU : ∀ n, HasDerivAt (U n) (deriv (U n) t) t) :
    Tendsto (fun Δt : ℝ ↦ ansatzNudged lamOfStep U t Δt) (𝓝[>] 0) (𝓝 (fun n ↦ U n t)) :=
  tendsto_ansatzNudged_of_continuousAt hlam fun n ↦ (hU n).continuousAt

end TaylorAndAnsatz

/-! ### 3. Matrix Neumann series perturbation and empirical operator limits -/

section MatrixNeumannAndEmpLimits

/-- Summability of the matrix Neumann series `∑' m, Δt ^ m • ((A⁻¹ * B) ^ m * A⁻¹)` under the
Euclidean $L^2$ operator norm when `‖Δt • (A⁻¹ * B)‖ < 1`. -/
theorem summable_matrix_neumann {k : Type*} [Fintype k] [DecidableEq k]
    (A B : Matrix k k ℝ) {Δt : ℝ} (hnorm : ‖Δt • (A⁻¹ * B)‖ < 1) :
    Summable (fun m : ℕ ↦ Δt ^ m • ((A⁻¹ * B) ^ m * A⁻¹)) := by
  have hhas := (summable_geometric_of_norm_lt_one hnorm).hasSum.mul_right A⁻¹
  refine hhas.summable.congr fun m ↦ ?_
  rw [smul_pow, smul_mul_assoc]

private lemma matrix_sub_smul_mul_neumann {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : IsUnit A) (B : Matrix k k ℝ) {Δt : ℝ}
    (hnorm : ‖Δt • (A⁻¹ * B)‖ < 1) :
    (A - Δt • B) * (∑' m : ℕ, Δt ^ m • ((A⁻¹ * B) ^ m * A⁻¹)) = 1 := by
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA)
  set T : Matrix k k ℝ := Δt • (A⁻¹ * B)
  have hhas := (summable_geometric_of_norm_lt_one hnorm).hasSum.mul_right A⁻¹
  have htsum_eq : (∑' m : ℕ, Δt ^ m • ((A⁻¹ * B) ^ m * A⁻¹)) = (∑' m : ℕ, T ^ m) * A⁻¹ := by
    rw [← hhas.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    dsimp [T]
    rw [smul_pow, smul_mul_assoc]
  have hfac : A - Δt • B = A * (1 - T) := by
    dsimp [T]
    rw [mul_sub, mul_one, mul_smul_comm, ← Matrix.mul_assoc, hAAinv, one_mul]
  rw [htsum_eq, hfac]
  calc (A * (1 - T)) * ((∑' m : ℕ, T ^ m) * A⁻¹)
      = A * ((1 - T) * ∑' m : ℕ, T ^ m) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * 1 * A⁻¹ := by rw [mul_neg_geom_series T hnorm]
    _ = 1 := by rw [mul_one, hAAinv]

/-- If `A` is invertible and `‖Δt • (A⁻¹ * B)‖ < 1` in the Euclidean $L^2$ operator norm, then
`A - Δt • B` is invertible. -/
theorem isUnit_matrix_sub_smul_of_norm_lt_one {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : IsUnit A) (B : Matrix k k ℝ) {Δt : ℝ}
    (hnorm : ‖Δt • (A⁻¹ * B)‖ < 1) :
    IsUnit (A - Δt • B) := by
  have hdet : ((A - Δt • B) * ∑' m : ℕ, Δt ^ m • ((A⁻¹ * B) ^ m * A⁻¹)).det = 1 := by
    rw [matrix_sub_smul_mul_neumann hA B hnorm, det_one]
  rw [det_mul] at hdet
  exact (isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hdet)

/-- **Matrix Neumann series expansion**: for invertible `A` and `‖Δt • (A⁻¹ * B)‖ < 1` under the
Euclidean $L^2$ operator norm, `(A - Δt • B)⁻¹ = ∑' m : ℕ, Δt ^ m • ((A⁻¹ * B) ^ m * A⁻¹)`. -/
theorem matrix_inv_sub_smul_eq_tsum {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : IsUnit A) (B : Matrix k k ℝ) {Δt : ℝ}
    (hnorm : ‖Δt • (A⁻¹ * B)‖ < 1) :
    (A - Δt • B)⁻¹ = ∑' m : ℕ, Δt ^ m • ((A⁻¹ * B) ^ m * A⁻¹) :=
  Matrix.inv_eq_right_inv (matrix_sub_smul_mul_neumann hA B hnorm)

/-- **Neumann series with `m = 0` separated**: for invertible `A` and `‖Δt • (A⁻¹ * B)‖ < 1`,
`(A - Δt • B)⁻¹ = A⁻¹ + ∑' m : ℕ, Δt ^ (m + 1) • ((A⁻¹ * B) ^ (m + 1) * A⁻¹)`, where the
remaining series begins at index `1` (`m + 1`). -/
theorem matrix_inv_sub_smul_eq_add_tsum_succ {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : IsUnit A) (B : Matrix k k ℝ) {Δt : ℝ}
    (hnorm : ‖Δt • (A⁻¹ * B)‖ < 1) :
    (A - Δt • B)⁻¹ =
      A⁻¹ + ∑' m : ℕ, Δt ^ (m + 1) • ((A⁻¹ * B) ^ (m + 1) * A⁻¹) := by
  rw [matrix_inv_sub_smul_eq_tsum hA B hnorm,
    (summable_matrix_neumann A B hnorm).tsum_eq_zero_add]
  simp

private lemma continuousAt_matrix_inv_sub_smul_zero {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : IsUnit A) (B : Matrix k k ℝ) :
    ContinuousAt (fun Δt : ℝ ↦ (A - Δt • B)⁻¹) 0 := by
  have hdet : A.det ≠ 0 := ((isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hsub : ContinuousAt (fun Δt : ℝ ↦ A - Δt • B) 0 :=
    continuousAt_const.sub (continuousAt_id.smul continuousAt_const)
  refine ContinuousAt.comp ?_ hsub
  simpa using continuousAt_matrix_inv A (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)

/-- For invertible `A`, `(A - Δt • B)⁻¹` is `=O[𝓝 0] 1`. -/
theorem isBigO_matrix_inv_sub_smul_one {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : IsUnit A) (B : Matrix k k ℝ) :
    (fun Δt : ℝ ↦ (A - Δt • B)⁻¹) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (continuousAt_matrix_inv_sub_smul_zero hA B).tendsto.isBigO_one ℝ

/-- **First-order resolvent perturbation bound**: for invertible `A`,
`(A - Δt • B)⁻¹ - A⁻¹ = O(Δt)` as `Δt → 0`. -/
theorem isBigO_matrix_inv_sub_smul_sub_inv {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : IsUnit A) (B : Matrix k k ℝ) :
    (fun Δt : ℝ ↦ (A - Δt • B)⁻¹ - A⁻¹) =O[𝓝 0] (fun Δt : ℝ ↦ Δt) := by
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA)
  have hnorm_cont : Continuous (fun Δt : ℝ ↦ ‖Δt • (A⁻¹ * B)‖) :=
    ((continuous_id : Continuous (id : ℝ → ℝ)).smul continuous_const).norm
  have hev : ∀ᶠ Δt : ℝ in 𝓝 0, ‖Δt • (A⁻¹ * B)‖ < 1 :=
    (hnorm_cont.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds zero_lt_one)
  have hbound : (fun Δt : ℝ ↦ A⁻¹ * B * (A - Δt • B)⁻¹) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (continuousAt_const.mul (continuousAt_matrix_inv_sub_smul_zero hA B)).tendsto.isBigO_one ℝ
  have hsmul : (fun Δt : ℝ ↦ Δt • (A⁻¹ * B * (A - Δt • B)⁻¹)) =O[𝓝 0] (fun Δt : ℝ ↦ Δt) := by
    simpa only [smul_eq_mul, mul_one] using (isBigO_refl (fun Δt : ℝ ↦ Δt) (𝓝 0)).smul hbound
  refine hsmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [hev] with Δt hlt
  have hu : IsUnit (A - Δt • B) := isUnit_matrix_sub_smul_of_norm_lt_one hA B hlt
  have hMM : (A - Δt • B) * (A - Δt • B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)
  calc Δt • (A⁻¹ * B * (A - Δt • B)⁻¹)
      = A⁻¹ * (A - (A - Δt • B)) * (A - Δt • B)⁻¹ := by
        rw [sub_sub_cancel, Matrix.mul_smul, smul_mul_assoc]
    _ = (A - Δt • B)⁻¹ - A⁻¹ := by
        rw [mul_sub, sub_mul, hAinvA, one_mul, Matrix.mul_assoc, hMM, mul_one]

/-- For positive-definite `Γ`, `(Γ + Δt • empObsCov G u)⁻¹` is `O(1)` as `Δt → 0`. -/
theorem isBigO_inv_add_smul_empObsCov_one {ι d k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) :
    (fun Δt : ℝ ↦ (Γ + Δt • empObsCov G u)⁻¹) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa only [smul_neg, sub_neg_eq_add] using
    isBigO_matrix_inv_sub_smul_one hΓ.isUnit (-empObsCov G u)

/-- For positive-definite `Γ`, `(Γ + Δt • empObsCov G u)⁻¹ - Γ⁻¹ = O(Δt)` as `Δt → 0`. -/
theorem isBigO_inv_add_smul_empObsCov_sub_inv {ι d k : Type*} [Fintype ι] [Fintype k]
    [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) :
    (fun Δt : ℝ ↦ (Γ + Δt • empObsCov G u)⁻¹ - Γ⁻¹) =O[𝓝 0] (fun Δt : ℝ ↦ Δt) := by
  simpa only [smul_neg, sub_neg_eq_add] using
    isBigO_matrix_inv_sub_smul_sub_inv hΓ.isUnit (-empObsCov G u)

private lemma matrix_inv_ne_zero_of_posDef {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) :
    Γ⁻¹ ≠ 0 := by
  intro h0
  obtain ⟨i₀⟩ := ‹Nonempty k›
  have hmul : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv Γ ((isUnit_iff_isUnit_det Γ).mp hΓ.isUnit)
  rw [h0, mul_zero] at hmul
  have h10 : (0 : Matrix k k ℝ) i₀ i₀ = (1 : Matrix k k ℝ) i₀ i₀ :=
    congr_fun (congr_fun hmul i₀) i₀
  simp at h10

/-- **Refutation of literal `O(Δt)` for `(Γ + Δt • empObsCov G u)⁻¹` (line 482 note)**: on any
nonempty observation space `[Nonempty k]` with `Γ.PosDef`, `(Γ + Δt • empObsCov G u)⁻¹` converges
to `Γ⁻¹ ≠ 0` and therefore is not `=O[𝓝[>] 0] (fun Δt ↦ Δt)`. -/
theorem not_isBigO_inv_add_smul_empObsCov_step {ι d k : Type*} [Fintype ι] [Fintype k]
    [DecidableEq k] [Nonempty k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) :
    ¬ ((fun Δt : ℝ ↦ (Γ + Δt • empObsCov G u)⁻¹) =O[𝓝[>] 0] (fun Δt : ℝ ↦ Δt)) := by
  intro hbig
  have hid_o : (fun Δt : ℝ ↦ Δt) =o[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
  have hzero : Tendsto (fun Δt : ℝ ↦ (Γ + Δt • empObsCov G u)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (hbig.trans_isLittleO hid_o)
  have hcont := continuousAt_matrix_inv_sub_smul_zero hΓ.isUnit (-empObsCov G u)
  have hlim : Tendsto (fun Δt : ℝ ↦ (Γ + Δt • empObsCov G u)⁻¹) (𝓝[>] 0) (𝓝 Γ⁻¹) := by
    simpa only [smul_neg, sub_neg_eq_add, zero_smul, add_zero] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact matrix_inv_ne_zero_of_posDef hΓ (tendsto_nhds_unique hlim hzero)

/-- **Refutation of literal `o(Δt)` for `(Γ + Δt • empObsCov G u)⁻¹` (lines 468 and 498 note)**:
on any nonempty observation space `[Nonempty k]` with `Γ.PosDef`,
`(Γ + Δt • empObsCov G u)⁻¹` is not `=o[𝓝[>] 0] (fun Δt ↦ Δt)`. -/
theorem not_isLittleO_inv_add_smul_empObsCov {ι d k : Type*} [Fintype ι] [Fintype k]
    [DecidableEq k] [Nonempty k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) :
    ¬ ((fun Δt : ℝ ↦ (Γ + Δt • empObsCov G u)⁻¹) =o[𝓝[>] 0] (fun Δt : ℝ ↦ Δt)) :=
  fun ho ↦ not_isBigO_inv_add_smul_empObsCov_step G u hΓ ho.isBigO

/-- **Starting-index double-counting witness (line 468 note)**: on any nonempty observation space
`[Nonempty k]` with `Γ.PosDef`, adding `Γ⁻¹` to the Neumann series indexed from `m = 0` at
`Δt = 0` yields `(2 : ℝ) • Γ⁻¹ ≠ Γ⁻¹`. -/
theorem neumann_zero_index_double_counts {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (B : Matrix k k ℝ) :
    Γ⁻¹ + (∑' m : ℕ, (0 : ℝ) ^ m • ((Γ⁻¹ * B) ^ m * Γ⁻¹)) = (2 : ℝ) • Γ⁻¹ ∧
      (2 : ℝ) • Γ⁻¹ ≠ Γ⁻¹ := by
  have htsum : (∑' m : ℕ, (0 : ℝ) ^ m • ((Γ⁻¹ * B) ^ m * Γ⁻¹)) = Γ⁻¹ := by
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; rw [zero_pow hm, zero_smul]
  refine ⟨by rw [htsum, two_smul], fun heq ↦ ?_⟩
  have hsub : (2 : ℝ) • Γ⁻¹ - Γ⁻¹ = 0 := sub_eq_zero.mpr heq
  rw [two_smul, add_sub_cancel_right] at hsub
  exact matrix_inv_ne_zero_of_posDef hΓ hsub

/-- **Nudged step-field consistency (`\label{eq:Fv_FU}`)**: for `Γ.PosDef`, bounded
`lamOfStep =O[𝓝[>] 0] 1`, trajectories `U` continuous at `t`, and forward map `G` continuous at
every particle `U m t`,
`ekiStepField G Γ y Δt (ansatzNudged lamOfStep U t Δt) n -
ekiStepField G Γ y Δt (fun m ↦ U m t) n = o(1)` as `Δt → 0⁺`. -/
theorem ekiStepField_ansatzNudged_sub_isLittleO_one {ι d k : Type*} [Fintype ι] [Fintype d]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) {lamOfStep : ℝ → ℝ}
    (hlam : lamOfStep =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)))
    {U : ι → ℝ → EuclideanSpace ℝ d} {t : ℝ}
    (hU : ∀ m, ContinuousAt (U m) t) (hG : ∀ m, ContinuousAt G (U m t)) (n : ι) :
    (fun Δt : ℝ ↦ ekiStepField G Γ y Δt (ansatzNudged lamOfStep U t Δt) n -
      ekiStepField G Γ y Δt (fun m ↦ U m t) n) =o[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [isLittleO_one_iff]
  have hpair : Tendsto (fun Δt : ℝ ↦ (Δt, ansatzNudged lamOfStep U t Δt)) (𝓝[>] 0)
      (𝓝 (0, fun m ↦ U m t)) :=
    ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).prodMk_nhds
      (tendsto_ansatzNudged_of_continuousAt hlam hU)
  have hjoint := (continuousAt_ekiStepField_zero hΓ y hG n).tendsto.comp hpair
  rw [Function.comp_def] at hjoint
  simp only [ekiStepField_zero] at hjoint
  have hbase := (tendsto_ekiStepField_zero G hΓ y (fun m ↦ U m t) n).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa only [sub_self] using hjoint.sub hbase

/-- Quantitative first-order perturbation bound between `Optimization.ekiStepField` and
`Optimization.ekiDriftField`: for `IsUnit Γ`,
`ekiStepField G Γ y Δt u n - ekiDriftField G Γ y u n = O(Δt)` as `Δt → 0`. -/
theorem ekiStepField_sub_ekiDriftField_isBigO_step {ι d k : Type*} [Fintype ι] [Fintype d]
    [Fintype k] [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ}
    (hΓ : IsUnit Γ) (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    (fun Δt : ℝ ↦ ekiStepField G Γ y Δt u n - ekiDriftField G Γ y u n) =O[𝓝 0]
      (fun Δt : ℝ ↦ Δt) := by
  set Csum : ℝ := (Fintype.card ι : ℝ)⁻¹ *
    ∑ m : ι, ‖G (u m) - ensembleObsMean G u‖ * ‖u m - ensembleMean u‖
  have hcross_bound : ∀ w : EuclideanSpace ℝ k,
      ‖(empCrossCov G u).toEuclideanLin w‖ ≤ Csum * ‖w‖ := by
    intro w
    rw [toEuclideanLin_empCrossCov, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (Fintype.card ι : ℝ)⁻¹ *
          ‖∑ m : ι, ⟪G (u m) - ensembleObsMean G u, w⟫_ℝ • (u m - ensembleMean u)‖
        ≤ (Fintype.card ι : ℝ)⁻¹ *
            ∑ m : ι, ‖⟪G (u m) - ensembleObsMean G u, w⟫_ℝ • (u m - ensembleMean u)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (Fintype.card ι : ℝ)⁻¹ *
            ∑ m : ι, (‖G (u m) - ensembleObsMean G u‖ * ‖w‖) * ‖u m - ensembleMean u‖ := by
          gcongr with m; rw [norm_smul]; gcongr; exact norm_inner_le_norm _ _
      _ = Csum * ‖w‖ := by
          dsimp [Csum]; rw [mul_assoc, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmat : (fun Δt : ℝ ↦ (Γ + Δt • empObsCov G u)⁻¹ - Γ⁻¹) =O[𝓝 0] (fun Δt : ℝ ↦ Δt) := by
    simpa only [smul_neg, sub_neg_eq_add] using
      isBigO_matrix_inv_sub_smul_sub_inv hΓ (-empObsCov G u)
  rw [isBigO_iff] at hmat ⊢
  obtain ⟨K, hK⟩ := hmat
  refine ⟨Csum * (K * ‖y - G (u n)‖), ?_⟩
  filter_upwards [hK] with Δt hΔt
  have hdiff : ekiStepField G Γ y Δt u n - ekiDriftField G Γ y u n =
      (empCrossCov G u).toEuclideanLin
        (((Γ + Δt • empObsCov G u)⁻¹ - Γ⁻¹).toEuclideanLin (y - G (u n))) := by
    rw [ekiStepField_def, ekiDriftField_def, ← map_sub]
    congr 1; ext i; simp
  rw [hdiff]
  set M := (Γ + Δt • empObsCov G u)⁻¹ - Γ⁻¹
  have hw : ‖M.toEuclideanLin (y - G (u n))‖ ≤ ‖M‖ * ‖y - G (u n)‖ :=
    (Matrix.toEuclideanCLM (n := k) (𝕜 := ℝ) M).le_opNorm (y - G (u n))
  have hCsum_nonneg : 0 ≤ Csum :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hK_nonneg : 0 ≤ K * ‖Δt‖ := le_trans (norm_nonneg M) hΔt
  calc ‖(empCrossCov G u).toEuclideanLin (M.toEuclideanLin (y - G (u n)))‖
      ≤ Csum * ‖M.toEuclideanLin (y - G (u n))‖ := hcross_bound _
    _ ≤ Csum * (‖M‖ * ‖y - G (u n)‖) := mul_le_mul_of_nonneg_left hw hCsum_nonneg
    _ ≤ Csum * ((K * ‖Δt‖) * ‖y - G (u n)‖) := by gcongr
    _ = Csum * (K * ‖y - G (u n)‖) * ‖Δt‖ := by ring

/-- **`√Δt`-scaled step-to-drift consistency (`line 500`)**: for `Γ.PosDef`,
`√Δt • ekiStepField G Γ y Δt (fun m ↦ U m t) n -
√Δt • ekiDriftField G Γ y (fun m ↦ U m t) n = o(√Δt)` as `Δt → 0⁺`. -/
theorem sqrt_smul_ekiStepField_sub_ekiDriftField_isLittleO {ι d k : Type*}
    [Fintype ι] [Fintype d] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) (U : ι → ℝ → EuclideanSpace ℝ d) (t : ℝ) (n : ι) :
    (fun Δt : ℝ ↦ Real.sqrt Δt • ekiStepField G Γ y Δt (fun m ↦ U m t) n -
      Real.sqrt Δt • ekiDriftField G Γ y (fun m ↦ U m t) n) =o[𝓝[>] 0]
        (fun Δt : ℝ ↦ Real.sqrt Δt) := by
  have hdiff_o : (fun Δt : ℝ ↦
      ekiStepField G Γ y Δt (fun m ↦ U m t) n -
        ekiDriftField G Γ y (fun m ↦ U m t) n) =o[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hO := (ekiStepField_sub_ekiDriftField_isBigO_step G hΓ.isUnit y (fun m ↦ U m t) n).mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact hO.trans_isLittleO
      ((isLittleO_one_iff ℝ).mpr ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds))
  have hprod := (isBigO_refl (fun Δt : ℝ ↦ Real.sqrt Δt) (𝓝[>] 0)).smul_isLittleO hdiff_o
  refine (hprod.congr_left fun Δt ↦ ?_).congr_right fun Δt ↦
    (smul_eq_mul (Real.sqrt Δt) 1).trans (mul_one _)
  exact smul_sub (Real.sqrt Δt) _ _

end MatrixNeumannAndEmpLimits

/-! ### 4. Ensemble Nesterov ODE, asymptotic matching, and sign-comparison witnesses -/

section AsymptoticMatchingAndFlow

/-- Second-order ensemble Nesterov-accelerated EKI flow predicate on `s : Set ℝ`
(`\label{eq:ens-flow}` with the `+` drift sign of `\label{alg:nest-eki}` and
`\label{eq:nesterov_eki}`): for every `t ∈ s` and particle `n : ι`, `U n` is `C²` at `t` and
`deriv (deriv (U n)) t + (3 / t) • deriv (U n) t = ekiDriftField G Γ y (fun m ↦ U m t) n`. -/
def IsEnsembleNesterovFlow {ι d k : Type*} [Fintype ι] [Fintype d] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (U : ι → ℝ → EuclideanSpace ℝ d) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ n, ContDiffAt ℝ 2 (U n) t ∧
    deriv (deriv (U n)) t + (3 / t) • deriv (U n) t = ekiDriftField G Γ y (fun m ↦ U m t) n

/-- Defining formula for `Optimization.IsEnsembleNesterovFlow`. -/
theorem isEnsembleNesterovFlow_def {ι d k : Type*} [Fintype ι] [Fintype d] [Fintype k]
    [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (U : ι → ℝ → EuclideanSpace ℝ d) (s : Set ℝ) :
    IsEnsembleNesterovFlow G Γ y U s =
      (∀ t ∈ s, ∀ n, ContDiffAt ℝ 2 (U n) t ∧
        deriv (deriv (U n)) t + (3 / t) • deriv (U n) t =
          ekiDriftField G Γ y (fun m ↦ U m t) n) := rfl

@[simp, grind =]
theorem isEnsembleNesterovFlow_iff {ι d k : Type*} [Fintype ι] [Fintype d] [Fintype k]
    [DecidableEq k] {G : EuclideanSpace ℝ d → EuclideanSpace ℝ k} {Γ : Matrix k k ℝ}
    {y : EuclideanSpace ℝ k} {U : ι → ℝ → EuclideanSpace ℝ d} {s : Set ℝ} :
    IsEnsembleNesterovFlow G Γ y U s ↔
      ∀ t ∈ s, ∀ n, ContDiffAt ℝ 2 (U n) t ∧
        deriv (deriv (U n)) t + (3 / t) • deriv (U n) t =
          ekiDriftField G Γ y (fun m ↦ U m t) n := Iff.rfl

/-- Equivalence rewriting `(3 / t)` in `Optimization.IsEnsembleNesterovFlow` via
`Optimization.continuousNesterovCoeff`. -/
theorem isEnsembleNesterovFlow_congr_continuousNesterovCoeff {ι d k : Type*} [Fintype ι]
    [Fintype d] [Fintype k] [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) (U : ι → ℝ → EuclideanSpace ℝ d) (s : Set ℝ) :
    IsEnsembleNesterovFlow G Γ y U s ↔
      ∀ t ∈ s, ∀ n, ContDiffAt ℝ 2 (U n) t ∧
        deriv (deriv (U n)) t + continuousNesterovCoeff t • deriv (U n) t =
          ekiDriftField G Γ y (fun m ↦ U m t) n := by
  simp only [isEnsembleNesterovFlow_iff, continuousNesterovCoeff_apply]

private lemma momentum_backward_dividedDiff_expansion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : ℝ → E} {t : ℝ} (ht : 0 < t) (hU : ContDiffAt ℝ 2 U t)
    {lamOfStep : ℝ → ℝ}
    (hlam : (fun Δt : ℝ ↦ lamOfStep Δt - (1 - 3 * Real.sqrt Δt / t)) =o[𝓝[>] 0]
      (fun Δt : ℝ ↦ Real.sqrt Δt)) :
    (fun Δt : ℝ ↦ lamOfStep Δt • ((Real.sqrt Δt)⁻¹ • (U t - U (t - Real.sqrt Δt))) -
      (deriv U t - (Real.sqrt Δt / 2) • deriv (deriv U) t -
        Real.sqrt Δt • ((3 / t) • deriv U t))) =o[𝓝[>] 0] (fun Δt : ℝ ↦ Real.sqrt Δt) := by
  set B : ℝ → E := fun Δt ↦ (Real.sqrt Δt)⁻¹ • (U t - U (t - Real.sqrt Δt))
  set T₀ : ℝ → E := fun Δt ↦ deriv U t - (Real.sqrt Δt / 2) • deriv (deriv U) t
  have hB_o : (fun Δt ↦ B Δt - T₀ Δt) =o[𝓝[>] 0] (fun Δt ↦ Real.sqrt Δt) :=
    backward_dividedDiff_isLittleO_sqrt hU
  have hlam_bdd := isBigO_one_of_sub_three_sqrt_div_isLittleO hlam
  have hT₀_bdd : T₀ =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hsub : Tendsto (fun Δt : ℝ ↦ (Real.sqrt Δt / 2) • deriv (deriv U) t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_sqrt_nhdsWithin_Ioi_zero.div_const 2).smul_const (deriv (deriv U) t)
    have hT₀_lim : Tendsto T₀ (𝓝[>] 0) (𝓝 (deriv U t)) := by
      simpa [T₀] using (tendsto_const_nhds (x := deriv U t)).sub hsub
    exact hT₀_lim.isBigO_one ℝ
  have hterm1 : (fun Δt : ℝ ↦ lamOfStep Δt • (B Δt - T₀ Δt)) =o[𝓝[>] 0]
      (fun Δt : ℝ ↦ Real.sqrt Δt) := by
    simpa only [one_smul] using hlam_bdd.smul_isLittleO hB_o
  have hterm2 : (fun Δt : ℝ ↦ (lamOfStep Δt - (1 - 3 * Real.sqrt Δt / t)) • T₀ Δt) =o[𝓝[>] 0]
      (fun Δt : ℝ ↦ Real.sqrt Δt) := by
    simpa only [smul_eq_mul, mul_one] using hlam.smul_isBigO hT₀_bdd
  have hterm3 : (fun Δt : ℝ ↦ ((3 * Real.sqrt Δt / t) * (Real.sqrt Δt / 2)) •
      deriv (deriv U) t) =o[𝓝[>] 0] (fun Δt : ℝ ↦ Real.sqrt Δt) := by
    have hO : (fun Δt : ℝ ↦ ((3 * Real.sqrt Δt / t) * (Real.sqrt Δt / 2)) •
        deriv (deriv U) t) =O[𝓝[>] 0] (fun Δt : ℝ ↦ Δt) := by
      refine IsBigO.of_bound ((3 / (2 * t)) * ‖deriv (deriv U) t‖) ?_
      filter_upwards [self_mem_nhdsWithin] with Δt hΔt
      have hΔt_pos : 0 < Δt := hΔt
      have hcoef : (3 * Real.sqrt Δt / t) * (Real.sqrt Δt / 2) = (3 / (2 * t)) * Δt := by
        calc (3 * Real.sqrt Δt / t) * (Real.sqrt Δt / 2)
            = (3 / (2 * t)) * (Real.sqrt Δt * Real.sqrt Δt) := by ring
          _ = (3 / (2 * t)) * Δt := by rw [Real.mul_self_sqrt hΔt_pos.le]
      rw [hcoef, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hΔt_pos.le]
      exact le_of_eq (by ring)
    exact hO.trans_isLittleO isLittleO_id_sqrt_nhdsWithin
  refine ((hterm1.add hterm2).add hterm3).congr_left fun Δt ↦ ?_
  dsimp only [B, T₀]
  have hdiv : 3 * Real.sqrt Δt / t = Real.sqrt Δt * (3 / t) := by ring
  rw [hdiv]
  module

/-- **Full asymptotic residual expansion (`\label{eq:ens-flow}`)**: for `0 < t`, `C²` trajectories
`U`, forward map `G` continuous at `U · t`, `Γ.PosDef`, and any momentum schedule `lamOfStep`
satisfying `lamOfStep Δt = 1 - 3 * √Δt / t + o(√Δt)`, the discrete divided-difference defect of
Algorithm 1 equals
`√Δt • (deriv (deriv (U n)) t + (3 / t) • deriv (U n) t - ekiDriftField G Γ y (fun m ↦ U m t) n)
+ o(√Δt)` as `Δt → 0⁺`. -/
theorem nesterovEki_dividedDiff_residual_isLittleO {ι d k : Type*} [Fintype ι] [Fintype d]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) {U : ι → ℝ → EuclideanSpace ℝ d} {t : ℝ} (ht : 0 < t)
    (hU : ∀ m, ContDiffAt ℝ 2 (U m) t) (hG : ∀ m, ContinuousAt G (U m t))
    {lamOfStep : ℝ → ℝ}
    (hlam : (fun Δt : ℝ ↦ lamOfStep Δt - (1 - 3 * Real.sqrt Δt / t)) =o[𝓝[>] 0]
      (fun Δt : ℝ ↦ Real.sqrt Δt)) (n : ι) :
    (fun Δt : ℝ ↦
      ((Real.sqrt Δt)⁻¹ • (U n (t + Real.sqrt Δt) - U n t) -
        lamOfStep Δt • ((Real.sqrt Δt)⁻¹ • (U n t - U n (t - Real.sqrt Δt))) -
          Real.sqrt Δt • ekiStepField G Γ y Δt (ansatzNudged lamOfStep U t Δt) n) -
      Real.sqrt Δt • (deriv (deriv (U n)) t + (3 / t) • deriv (U n) t -
        ekiDriftField G Γ y (fun m ↦ U m t) n)) =o[𝓝[>] 0] (fun Δt : ℝ ↦ Real.sqrt Δt) := by
  have hfwd := forward_dividedDiff_isLittleO_sqrt (hU n)
  have hbwd := momentum_backward_dividedDiff_expansion ht (hU n) hlam
  have hFv_one := ekiStepField_ansatzNudged_sub_isLittleO_one G hΓ y
    (isBigO_one_of_sub_three_sqrt_div_isLittleO hlam) (fun m ↦ (hU m).continuousAt) hG n
  have hFv_sqrt : (fun Δt : ℝ ↦
      Real.sqrt Δt • ekiStepField G Γ y Δt (ansatzNudged lamOfStep U t Δt) n -
        Real.sqrt Δt • ekiStepField G Γ y Δt (fun m ↦ U m t) n) =o[𝓝[>] 0]
          (fun Δt : ℝ ↦ Real.sqrt Δt) := by
    have hp := (isBigO_refl (fun Δt : ℝ ↦ Real.sqrt Δt) (𝓝[>] 0)).smul_isLittleO hFv_one
    refine (hp.congr_left fun Δt ↦ smul_sub (Real.sqrt Δt) _ _).congr_right fun Δt ↦
      (smul_eq_mul (Real.sqrt Δt) 1).trans (mul_one _)
  have hFU_sqrt := sqrt_smul_ekiStepField_sub_ekiDriftField_isLittleO G hΓ y U t n
  refine ((hfwd.sub hbwd).sub (hFv_sqrt.add hFU_sqrt)).congr_left fun Δt ↦ ?_
  module

/-- Specialization of `Optimization.nesterovEki_dividedDiff_residual_isLittleO` to
`Optimization.ansatzMomentumPlus`. -/
theorem nesterovEki_dividedDiff_residual_ansatzMomentumPlus_isLittleO {ι d k : Type*} [Fintype ι]
    [Fintype d] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) {U : ι → ℝ → EuclideanSpace ℝ d} {t : ℝ} (ht : 0 < t)
    (hU : ∀ m, ContDiffAt ℝ 2 (U m) t) (hG : ∀ m, ContinuousAt G (U m t)) (n : ι) :
    (fun Δt : ℝ ↦
      ((Real.sqrt Δt)⁻¹ • (U n (t + Real.sqrt Δt) - U n t) -
        ansatzMomentumPlus t Δt • ((Real.sqrt Δt)⁻¹ • (U n t - U n (t - Real.sqrt Δt))) -
          Real.sqrt Δt • ekiStepField G Γ y Δt (ansatzNudged (ansatzMomentumPlus t) U t Δt) n) -
      Real.sqrt Δt • (deriv (deriv (U n)) t + (3 / t) • deriv (U n) t -
        ekiDriftField G Γ y (fun m ↦ U m t) n)) =o[𝓝[>] 0] (fun Δt : ℝ ↦ Real.sqrt Δt) :=
  nesterovEki_dividedDiff_residual_isLittleO G hΓ y ht hU hG
    (isLittleO_ansatzMomentumPlus_sub_sqrt ht) n

/-- Specialization of `Optimization.nesterovEki_dividedDiff_residual_isLittleO` to
`Optimization.ansatzMomentumMinus`. -/
theorem nesterovEki_dividedDiff_residual_ansatzMomentumMinus_isLittleO {ι d k : Type*} [Fintype ι]
    [Fintype d] [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) {U : ι → ℝ → EuclideanSpace ℝ d} {t : ℝ} (ht : 0 < t)
    (hU : ∀ m, ContDiffAt ℝ 2 (U m) t) (hG : ∀ m, ContinuousAt G (U m t)) (n : ι) :
    (fun Δt : ℝ ↦
      ((Real.sqrt Δt)⁻¹ • (U n (t + Real.sqrt Δt) - U n t) -
        ansatzMomentumMinus t Δt • ((Real.sqrt Δt)⁻¹ • (U n t - U n (t - Real.sqrt Δt))) -
          Real.sqrt Δt • ekiStepField G Γ y Δt (ansatzNudged (ansatzMomentumMinus t) U t Δt) n) -
      Real.sqrt Δt • (deriv (deriv (U n)) t + (3 / t) • deriv (U n) t -
        ekiDriftField G Γ y (fun m ↦ U m t) n)) =o[𝓝[>] 0] (fun Δt : ℝ ↦ Real.sqrt Δt) :=
  nesterovEki_dividedDiff_residual_isLittleO G hΓ y ht hU hG
    (isLittleO_ansatzMomentumMinus_sub_sqrt ht) n

private lemma sqrt_smul_const_isLittleO_sqrt_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : E) :
    ((fun Δt : ℝ ↦ Real.sqrt Δt • V) =o[𝓝[>] 0] (fun Δt : ℝ ↦ Real.sqrt Δt)) ↔ V = 0 := by
  constructor
  · intro ho
    by_contra hV
    have hhalf : 0 < ‖V‖ / 2 := half_pos (norm_pos_iff.mpr hV)
    have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨Δt, hbound, hΔt_pos⟩ := ((isLittleO_iff.mp ho hhalf).and self_mem_nhdsWithin).exists
    have hs_pos : 0 < Real.sqrt Δt := Real.sqrt_pos.2 hΔt_pos
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le] at hbound
    have hle : ‖V‖ ≤ ‖V‖ / 2 := le_of_mul_le_mul_left (by linarith) hs_pos
    linarith
  · rintro rfl
    simp

/-- **Exact asymptotic-matching characterization (`\label{eq:ens-flow}`)**: under the smoothness
and continuity hypotheses at `t > 0`, the discrete divided-difference consistency defect of
Algorithm 1 is `o(√Δt)` as `Δt → 0⁺` if and only if particle `n` satisfies the second-order
ensemble Nesterov ODE
`deriv (deriv (U n)) t + (3 / t) • deriv (U n) t = ekiDriftField G Γ y (fun m ↦ U m t) n`. -/
theorem dividedDiff_residual_isLittleO_iff_ode {ι d k : Type*} [Fintype ι] [Fintype d]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) {U : ι → ℝ → EuclideanSpace ℝ d} {t : ℝ} (ht : 0 < t)
    (hU : ∀ m, ContDiffAt ℝ 2 (U m) t) (hG : ∀ m, ContinuousAt G (U m t))
    {lamOfStep : ℝ → ℝ}
    (hlam : (fun Δt : ℝ ↦ lamOfStep Δt - (1 - 3 * Real.sqrt Δt / t)) =o[𝓝[>] 0]
      (fun Δt : ℝ ↦ Real.sqrt Δt)) (n : ι) :
    ((fun Δt : ℝ ↦
      (Real.sqrt Δt)⁻¹ • (U n (t + Real.sqrt Δt) - U n t) -
        lamOfStep Δt • ((Real.sqrt Δt)⁻¹ • (U n t - U n (t - Real.sqrt Δt))) -
          Real.sqrt Δt • ekiStepField G Γ y Δt (ansatzNudged lamOfStep U t Δt) n) =o[𝓝[>] 0]
            (fun Δt : ℝ ↦ Real.sqrt Δt)) ↔
      deriv (deriv (U n)) t + (3 / t) • deriv (U n) t =
        ekiDriftField G Γ y (fun m ↦ U m t) n := by
  have hres := nesterovEki_dividedDiff_residual_isLittleO G hΓ y ht hU hG hlam n
  set V := deriv (deriv (U n)) t + (3 / t) • deriv (U n) t -
    ekiDriftField G Γ y (fun m ↦ U m t) n
  constructor
  · intro hD
    have hV_o : (fun Δt : ℝ ↦ Real.sqrt Δt • V) =o[𝓝[>] 0] (fun Δt : ℝ ↦ Real.sqrt Δt) := by
      simpa using hD.sub hres
    exact sub_eq_zero.mp ((sqrt_smul_const_isLittleO_sqrt_iff V).mp hV_o)
  · intro heq
    have hV0 : V = 0 := sub_eq_zero.mpr heq
    simpa [hV0] using hres

/-- Trajectory-level characterization of `Optimization.IsEnsembleNesterovFlow` on any positive time
set `s ⊆ Set.Ioi 0` via `o(√Δt)` divided-difference consistency with
`Optimization.ansatzMomentumPlus`. -/
theorem isEnsembleNesterovFlow_iff_dividedDiff_isLittleO {ι d k : Type*} [Fintype ι] [Fintype d]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) {U : ι → ℝ → EuclideanSpace ℝ d} {s : Set ℝ} (hs : s ⊆ Ioi 0)
    (hU : ∀ t ∈ s, ∀ m, ContDiffAt ℝ 2 (U m) t)
    (hG : ∀ t ∈ s, ∀ m, ContinuousAt G (U m t)) :
    IsEnsembleNesterovFlow G Γ y U s ↔
      ∀ t ∈ s, ∀ n,
        (fun Δt : ℝ ↦
          (Real.sqrt Δt)⁻¹ • (U n (t + Real.sqrt Δt) - U n t) -
            ansatzMomentumPlus t Δt • ((Real.sqrt Δt)⁻¹ • (U n t - U n (t - Real.sqrt Δt))) -
              Real.sqrt Δt •
                ekiStepField G Γ y Δt (ansatzNudged (ansatzMomentumPlus t) U t Δt) n) =o[𝓝[>] 0]
          (fun Δt : ℝ ↦ Real.sqrt Δt) := by
  rw [isEnsembleNesterovFlow_iff]
  refine forall₂_congr fun t hts ↦ forall_congr' fun n ↦ ?_
  have hiff := dividedDiff_residual_isLittleO_iff_ode G hΓ y (hs hts) (hU t hts) (hG t hts)
    (isLittleO_ansatzMomentumPlus_sub_sqrt (hs hts)) n
  exact ⟨fun ⟨_, hode⟩ ↦ hiff.mpr hode, fun ho ↦ ⟨hU t hts n, hiff.mp ho⟩⟩

/-- Companion asymptotic-matching characterization for the literal `-` update of
`\label{eq:disc_nest}`–`\label{eq:dt_disc_nest}`: replacing `- √Δt • ekiStepField ...` in the
defect by `+ √Δt • ekiStepField ...` characterizes the `-` sign ODE
`deriv (deriv (U n)) t + (3 / t) • deriv (U n) t = -ekiDriftField G Γ y (fun m ↦ U m t) n`
written in `\label{eq:ens-flow}`. -/
theorem minus_dividedDiff_residual_isLittleO_iff_minus_ode {ι d k : Type*} [Fintype ι] [Fintype d]
    [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) {U : ι → ℝ → EuclideanSpace ℝ d} {t : ℝ} (ht : 0 < t)
    (hU : ∀ m, ContDiffAt ℝ 2 (U m) t) (hG : ∀ m, ContinuousAt G (U m t))
    {lamOfStep : ℝ → ℝ}
    (hlam : (fun Δt : ℝ ↦ lamOfStep Δt - (1 - 3 * Real.sqrt Δt / t)) =o[𝓝[>] 0]
      (fun Δt : ℝ ↦ Real.sqrt Δt)) (n : ι) :
    ((fun Δt : ℝ ↦
      (Real.sqrt Δt)⁻¹ • (U n (t + Real.sqrt Δt) - U n t) -
        lamOfStep Δt • ((Real.sqrt Δt)⁻¹ • (U n t - U n (t - Real.sqrt Δt))) +
          Real.sqrt Δt • ekiStepField G Γ y Δt (ansatzNudged lamOfStep U t Δt) n) =o[𝓝[>] 0]
            (fun Δt : ℝ ↦ Real.sqrt Δt)) ↔
      deriv (deriv (U n)) t + (3 / t) • deriv (U n) t =
        -ekiDriftField G Γ y (fun m ↦ U m t) n := by
  have hres_plus := nesterovEki_dividedDiff_residual_isLittleO G hΓ y ht hU hG hlam n
  have hFv_one := ekiStepField_ansatzNudged_sub_isLittleO_one G hΓ y
    (isBigO_one_of_sub_three_sqrt_div_isLittleO hlam) (fun m ↦ (hU m).continuousAt) hG n
  have hFv_sqrt : (fun Δt : ℝ ↦
      Real.sqrt Δt • ekiStepField G Γ y Δt (ansatzNudged lamOfStep U t Δt) n -
        Real.sqrt Δt • ekiStepField G Γ y Δt (fun m ↦ U m t) n) =o[𝓝[>] 0]
          (fun Δt : ℝ ↦ Real.sqrt Δt) := by
    have hp := (isBigO_refl (fun Δt : ℝ ↦ Real.sqrt Δt) (𝓝[>] 0)).smul_isLittleO hFv_one
    refine (hp.congr_left fun Δt ↦ smul_sub (Real.sqrt Δt) _ _).congr_right fun Δt ↦
      (smul_eq_mul (Real.sqrt Δt) 1).trans (mul_one _)
  have hF_tot := hFv_sqrt.add (sqrt_smul_ekiStepField_sub_ekiDriftField_isLittleO G hΓ y U t n)
  set V := deriv (deriv (U n)) t + (3 / t) • deriv (U n) t +
    ekiDriftField G Γ y (fun m ↦ U m t) n
  have hres : (fun Δt : ℝ ↦
      ((Real.sqrt Δt)⁻¹ • (U n (t + Real.sqrt Δt) - U n t) -
        lamOfStep Δt • ((Real.sqrt Δt)⁻¹ • (U n t - U n (t - Real.sqrt Δt))) +
          Real.sqrt Δt • ekiStepField G Γ y Δt (ansatzNudged lamOfStep U t Δt) n) -
      Real.sqrt Δt • V) =o[𝓝[>] 0] (fun Δt : ℝ ↦ Real.sqrt Δt) := by
    refine (hres_plus.add (hF_tot.add hF_tot)).congr_left fun Δt ↦ ?_
    dsimp only [V]
    module
  constructor
  · intro hD
    have hV_o : (fun Δt : ℝ ↦ Real.sqrt Δt • V) =o[𝓝[>] 0] (fun Δt : ℝ ↦ Real.sqrt Δt) := by
      simpa using hD.sub hres
    exact eq_neg_of_add_eq_zero_left ((sqrt_smul_const_isLittleO_sqrt_iff V).mp hV_o)
  · intro heq
    have hV0 : V = 0 := by dsimp [V]; rw [heq, neg_add_cancel]
    simpa [hV0] using hres

/-- **Sign-comparison witness (`\label{eq:disc_nest}`, `\label{eq:ens-flow}` vs.
`\label{alg:nest-eki}`, `\label{eq:nesterov_eki}`)**: on a three-particle linear Gaussian inverse
problem in `EuclideanSpace ℝ (Fin 2)` (`G = id`, `Γ = 1`, `PosDef`), there exist a smooth ensemble
trajectory `U : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)` and observation `y ≠ U 0 1` with nonzero
empirical cross-covariance `empCrossCov id (fun m ↦ U m 1) ≠ 0` such that:
1. `ekiDriftField id 1 y (fun m ↦ U m 1) 0 ≠ -ekiDriftField id 1 y (fun m ↦ U m 1) 0`;
2. Every particle `n : Fin 3` satisfies Algorithm 1's `+` ODE at `t = 1`;
3. Particle `0` refutes the `-` sign ODE printed in `\label{eq:ens-flow}` at `t = 1`. -/
theorem appendixA_sign_discrepancy_witness :
    ∃ (U : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)),
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (∀ m t, ContDiffAt ℝ 2 (U m) t) ∧
      empCrossCov id (fun m ↦ U m 1) ≠ 0 ∧
      y ≠ U 0 1 ∧
      ekiDriftField id 1 y (fun m ↦ U m 1) 0 ≠ -ekiDriftField id 1 y (fun m ↦ U m 1) 0 ∧
      (∀ n : Fin 3,
        deriv (deriv (U n)) 1 + (3 / (1 : ℝ)) • deriv (U n) 1 =
          ekiDriftField id 1 y (fun m ↦ U m 1) n) ∧
      deriv (deriv (U 0)) 1 + (3 / (1 : ℝ)) • deriv (U 0) 1 ≠
        -ekiDriftField id 1 y (fun m ↦ U m 1) 0 := by
  let u₁ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun m ↦
    WithLp.toLp 2 (match m with
      | 0 => ![(1 : ℝ), 0]
      | 1 => ![-1, 1]
      | 2 => ![0, -1])
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
  let dVec : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun n ↦ ekiDriftField id 1 y u₁ n
  let U : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := fun n t ↦
    u₁ n + ((t - 1) ^ 2 / 2) • dVec n
  have hU1 : (fun m ↦ U m 1) = u₁ := by ext m i; simp [U]
  have hmean0 : ensembleMean u₁ 0 = 0 := by
    rw [ensembleMean_apply, Fin.sum_univ_three]; norm_num [u₁]
  have hmean1 : ensembleMean u₁ 1 = 0 := by
    rw [ensembleMean_apply, Fin.sum_univ_three]; norm_num [u₁]
  have hcov00 : empCrossCov (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) u₁ 0 0 =
      2 / 3 := by
    rw [empCrossCov_apply, ensembleObsMean_id, hmean0, Fin.sum_univ_three]; norm_num [u₁]
  have hcov01 : empCrossCov (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) u₁ 0 1 =
      -(1 / 3) := by
    rw [empCrossCov_apply, ensembleObsMean_id, hmean0, hmean1, Fin.sum_univ_three]; norm_num [u₁]
  have hcov_ne : empCrossCov (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) u₁ ≠ 0 := by
    intro h0
    have h00 : empCrossCov (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) u₁ 0 0 = 0 :=
      congr_fun (congr_fun h0 0) 0
    linarith [hcov00, h00]
  have hd0_val : dVec 0 0 = 2 / 3 := by
    dsimp [dVec]
    rw [ekiDriftField_apply, inv_one, Matrix.mul_one]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcov00, hcov01, id_eq]
    norm_num [y, u₁]
  have hd0_ne_neg : dVec 0 ≠ -dVec 0 := by
    intro hneg
    have h0 : dVec 0 0 = (-dVec 0) 0 := congr_fun (congr_arg WithLp.ofLp hneg) 0
    rw [PiLp.neg_apply, hd0_val] at h0
    linarith
  have hy_ne : y ≠ u₁ 0 := by
    intro heq
    have h0 : y 0 = u₁ 0 0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    norm_num [y, u₁] at h0
  have hsmooth : ∀ m t, ContDiffAt ℝ 2 (U m) t := by
    intro m t
    have hsub : ContDiffAt ℝ 2 (fun τ : ℝ ↦ τ - 1) t := contDiffAt_id.sub contDiffAt_const
    exact (contDiffAt_const (c := u₁ m)).add
      (((hsub.pow 2).div_const 2).smul (contDiffAt_const (c := dVec m)))
  have hderiv1 : ∀ n : Fin 3, ∀ t : ℝ, deriv (U n) t = (t - 1) • dVec n := by
    intro n t
    have hsub : HasDerivAt (fun τ : ℝ ↦ τ - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have hsc : HasDerivAt (fun τ : ℝ ↦ (τ - 1) ^ 2 / 2) (t - 1) t :=
      ((hsub.pow 2).div_const 2).congr_deriv (by ring)
    exact ((hsc.smul_const (dVec n)).const_add (u₁ n)).deriv
  have hderiv2 : ∀ n : Fin 3, deriv (deriv (U n)) 1 = dVec n := by
    intro n
    rw [funext (hderiv1 n)]
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 (1 : ℝ) := (hasDerivAt_id 1).sub_const 1
    exact ((hsub.smul_const (dVec n)).congr_deriv (one_smul ℝ (dVec n))).deriv
  have hode_plus : ∀ n : Fin 3,
      deriv (deriv (U n)) 1 + (3 / (1 : ℝ)) • deriv (U n) 1 = dVec n := by
    intro n; rw [hderiv2 n, hderiv1 n 1, sub_self, zero_smul, smul_zero, add_zero]
  refine ⟨U, y, Matrix.PosDef.one, hsmooth, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hU1]
  · rw [show U 0 1 = u₁ 0 from congr_fun hU1 0]; exact hy_ne
  · rw [hU1]; exact hd0_ne_neg
  · intro n; rw [hU1]; exact hode_plus n
  · rw [hU1, hode_plus 0]; exact hd0_ne_neg

/-- Explicit four-particle trajectory `powerLawEnsemble y n t = y + t⁻¹ • v_n` in
`EuclideanSpace ℝ (Fin 2)` with `v = {(1, 1), (1, -1), (-1, 1), (-1, -1)}`, providing an exact
global closed-form solution of `Optimization.IsEnsembleNesterovFlow` on `Set.Ioi 0`. -/
def powerLawEnsemble (y : EuclideanSpace ℝ (Fin 2)) (n : Fin 4) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  y + t⁻¹ • WithLp.toLp 2 (match n with
    | 0 => ![(1 : ℝ), 1]
    | 1 => ![(1 : ℝ), -1]
    | 2 => ![(-1 : ℝ), 1]
    | 3 => ![(-1 : ℝ), -1])

/-- Defining formula for `Optimization.powerLawEnsemble`. -/
theorem powerLawEnsemble_def (y : EuclideanSpace ℝ (Fin 2)) (n : Fin 4) (t : ℝ) :
    powerLawEnsemble y n t =
      y + t⁻¹ • WithLp.toLp 2 (match n with
        | 0 => ![(1 : ℝ), 1]
        | 1 => ![(1 : ℝ), -1]
        | 2 => ![(-1 : ℝ), 1]
        | 3 => ![(-1 : ℝ), -1]) := rfl

@[simp, grind =]
theorem powerLawEnsemble_apply (y : EuclideanSpace ℝ (Fin 2)) (n : Fin 4) (t : ℝ) (i : Fin 2) :
    powerLawEnsemble y n t i =
      y i + t⁻¹ * (match n with
        | 0 => (![(1 : ℝ), 1] : Fin 2 → ℝ)
        | 1 => ![(1 : ℝ), -1]
        | 2 => ![(-1 : ℝ), 1]
        | 3 => ![(-1 : ℝ), -1]) i := by
  simp [powerLawEnsemble]

private lemma empCrossCov_powerLawEnsemble (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    empCrossCov (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun m ↦ powerLawEnsemble y m t) =
        (t ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hmean : ∀ i : Fin 2, ensembleMean (fun m ↦ powerLawEnsemble y m t) i = y i := by
    intro i; rw [ensembleMean_apply, Fin.sum_univ_four]
    fin_cases i <;> simp [powerLawEnsemble_apply] <;> ring
  ext i j
  rw [empCrossCov_apply, ensembleObsMean_id, hmean i, hmean j, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [powerLawEnsemble_apply] <;> ring

/-- At every nonzero time `t ≠ 0`, `Optimization.powerLawEnsemble` has positive-definite empirical
cross-covariance `(t ^ 2)⁻¹ • 1` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem posDef_empCrossCov_powerLawEnsemble (y : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ≠ 0) :
    (empCrossCov (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun m ↦ powerLawEnsemble y m t)).PosDef := by
  rw [empCrossCov_powerLawEnsemble]
  exact Matrix.PosDef.one.smul (inv_pos.mpr (sq_pos_of_ne_zero ht))

/-- **Global intended-domain inhabitation of `Optimization.IsEnsembleNesterovFlow`**: for every
target observation `y : EuclideanSpace ℝ (Fin 2)`, `Optimization.powerLawEnsemble y` solves the
second-order ensemble Nesterov ODE on the entire open half-line `Set.Ioi 0` with `G = id` and
`Γ = 1`. -/
theorem isEnsembleNesterovFlow_powerLawEnsemble (y : EuclideanSpace ℝ (Fin 2)) :
    IsEnsembleNesterovFlow (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      1 y (powerLawEnsemble y) (Ioi 0) := by
  rw [isEnsembleNesterovFlow_iff]
  intro t ht n
  have ht_pos : 0 < t := ht
  have ht_ne : t ≠ 0 := ht_pos.ne'
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (match n with
    | 0 => ![(1 : ℝ), 1]
    | 1 => ![(1 : ℝ), -1]
    | 2 => ![(-1 : ℝ), 1]
    | 3 => ![(-1 : ℝ), -1])
  have hUn : powerLawEnsemble y n = fun τ : ℝ ↦ y + τ⁻¹ • v := rfl
  have hsmooth : ContDiffAt ℝ 2 (powerLawEnsemble y n) t := by
    rw [hUn]
    exact (contDiffAt_const (c := y)).add
      ((contDiffAt_inv ℝ ht_ne).smul (contDiffAt_const (c := v)))
  have hd1_all : ∀ τ : ℝ, τ ≠ 0 → deriv (powerLawEnsemble y n) τ = -(τ ^ 2)⁻¹ • v := by
    intro τ hτ
    rw [hUn]
    exact (((hasDerivAt_inv hτ).smul_const v).const_add y).deriv
  have hd2_at : deriv (deriv (powerLawEnsemble y n)) t = (2 * (t ^ 3)⁻¹) • v := by
    have hev : deriv (powerLawEnsemble y n) =ᶠ[𝓝 t] fun τ : ℝ ↦ -(τ ^ 2)⁻¹ • v := by
      filter_upwards [eventually_ne_nhds ht_ne] with τ hτ
      exact hd1_all τ hτ
    rw [hev.deriv_eq]
    have hsc : HasDerivAt (fun τ : ℝ ↦ -(τ ^ 2)⁻¹) (2 * (t ^ 3)⁻¹) t :=
      (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht_ne)).neg).congr_deriv (by
        norm_num
        field_simp)
    exact (hsc.smul_const v).deriv
  refine ⟨hsmooth, ?_⟩
  have hres : y - id (powerLawEnsemble y n t) = -(t⁻¹ • v) := by
    rw [id_eq, show powerLawEnsemble y n t = y + t⁻¹ • v from rfl]
    abel
  rw [hd2_at, hd1_all t ht_ne, ekiDriftField_def, empCrossCov_powerLawEnsemble, inv_one, hres]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, PiLp.neg_apply]
  field_simp
  ring

/-- Every particle of `Optimization.powerLawEnsemble y` converges to `y` as `t → ∞`. -/
theorem tendsto_powerLawEnsemble_atTop (y : EuclideanSpace ℝ (Fin 2)) (n : Fin 4) :
    Tendsto (powerLawEnsemble y n) atTop (𝓝 y) := by
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hsmul : Tendsto (fun t : ℝ ↦ t⁻¹ • (powerLawEnsemble y n 1 - y)) atTop (𝓝 0) := by
    simpa using hinv.smul_const (powerLawEnsemble y n 1 - y)
  have hadd := (tendsto_const_nhds (x := y)).add hsmul
  rw [add_zero] at hadd
  refine hadd.congr fun t ↦ ?_
  ext i; simp [powerLawEnsemble_apply]

end AsymptoticMatchingAndFlow

end Papers.arxiv_2501_08779
