module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Harms, Michael Herty, Chiara
   Segala, Eva Zerz, "Sparse control in microscopic and mean-field leader-follower models",
   arXiv:2503.14113, https://arxiv.org/abs/2503.14113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14113.SparseLyapunov

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexamples to Unrestricted Sparse-Gain Lyapunov Decay

Explicit two-population solutions to the constant-kernel (`P(x, y) = 1`) microscopic and hybrid
mean-field/microscopic leader-follower systems with `c = 0`, `ρ^F = ρ^L = 1/2`, and `k = -100`
(`|k| = 100 > 2 = 2 pBar`), demonstrating that the total Lyapunov functional can have strictly
positive time derivative at `t = 0` when `|k|` exceeds the sharp stability threshold.

## Main declarations

- **Shared counterexample trajectories**:
  - `Papers.arxiv_2503_14113.counterexampleFollowerMean`
  - `Papers.arxiv_2503_14113.counterexampleLeaderPos`
  - `Papers.arxiv_2503_14113.hasDerivAt_counterexampleFollowerMean`
  - `Papers.arxiv_2503_14113.hasDerivAt_counterexampleLeaderPos`
- **Microscopic sparse-control counterexample**:
  - `Papers.arxiv_2503_14113.counterexampleMicroTraj`
  - `Papers.arxiv_2503_14113.isLeaderFollowerMicroSol_counterexample`
  - `Papers.arxiv_2503_14113.micro_sparse_control_counterexample`
- **Mean-field/microscopic sparse-control counterexample**:
  - `Papers.arxiv_2503_14113.counterexampleFollowerDensity`
  - `Papers.arxiv_2503_14113.counterexampleFollowerDt`
  - `Papers.arxiv_2503_14113.isLeaderFollowerMFSolAt_counterexample`
  - `Papers.arxiv_2503_14113.mf_sparse_control_counterexample`

## Source correspondence

Formalizes counterexamples to the unrestricted gain condition `|k| > 2 \bar{p}` in Section 4.2
of `main.tex` (`arXiv:2503.14113`):
- Proposition 4.4: microscopic sparse-control decay
- Proposition 4.5: mean-field/microscopic sparse-control decay

## Formalization Notes

In Proposition 4.4 and Proposition 4.5,
`d/dt (L^F + L^L) ≤ (4 \bar{p} - 2 |k|) u v` is bounded from above by substituting an upper bound
on `u v` without reversing the inequality sign when `4 \bar{p} - 2 |k| < 0`. For `P ≡ 1`,
`\rho^F = \rho^L = 1/2`, `c = 0`, and `k = -100` (`|k| = 100 > 2`), the explicit trajectories
constructed below satisfy all standing hypotheses while having total Lyapunov derivative
`91 / 2 > 0` (microscopic) and `89 / 2 > 0` (mean-field/microscopic) at `t = 0`.
-/

public section

noncomputable section

open scoped BigOperators
open Filter (Tendsto atBot atTop)
open MeasureTheory (Integrable volume)
open Metric (ball)

namespace Papers.arxiv_2503_14113

/-! ### 1. Shared counterexample trajectories -/

section SharedTrajectories

/-- Follower mean trajectory `(197 / 98) * exp (-t) - (1 / 98) * exp (-50 * t)` for the
two-population constant-kernel (`P ≡ 1`) counterexample with `ρ^F = ρ^L = 1/2` and `k = -100`. -/
@[expose] def counterexampleFollowerMean (t : ℝ) : ℝ :=
  (197 / 98) * Real.exp (-t) - (1 / 98) * Real.exp (-50 * t)

/-- Definitional equality for `counterexampleFollowerMean`. -/
theorem counterexampleFollowerMean_def (t : ℝ) :
    counterexampleFollowerMean t = (197 / 98) * Real.exp (-t) - (1 / 98) * Real.exp (-50 * t) :=
  rfl

/-- Evaluation of `counterexampleFollowerMean`. -/
@[simp]
theorem counterexampleFollowerMean_apply (t : ℝ) :
    counterexampleFollowerMean t = (197 / 98) * Real.exp (-t) - (1 / 98) * Real.exp (-50 * t) :=
  rfl

/-- Initial value `counterexampleFollowerMean 0 = 2`. -/
theorem counterexampleFollowerMean_zero : counterexampleFollowerMean 0 = 2 := by
  simp only [counterexampleFollowerMean_apply, neg_zero, mul_zero, Real.exp_zero]
  norm_num

/-- Leader position trajectory `-(197 / 98) * exp (-t) + (99 / 98) * exp (-50 * t)` for the
two-population constant-kernel (`P ≡ 1`) counterexample with `ρ^F = ρ^L = 1/2` and `k = -100`. -/
@[expose] def counterexampleLeaderPos (t : ℝ) : ℝ :=
  -(197 / 98) * Real.exp (-t) + (99 / 98) * Real.exp (-50 * t)

/-- Definitional equality for `counterexampleLeaderPos`. -/
theorem counterexampleLeaderPos_def (t : ℝ) :
    counterexampleLeaderPos t = -(197 / 98) * Real.exp (-t) + (99 / 98) * Real.exp (-50 * t) :=
  rfl

/-- Evaluation of `counterexampleLeaderPos`. -/
@[simp]
theorem counterexampleLeaderPos_apply (t : ℝ) :
    counterexampleLeaderPos t = -(197 / 98) * Real.exp (-t) + (99 / 98) * Real.exp (-50 * t) :=
  rfl

/-- Initial value `counterexampleLeaderPos 0 = -1`. -/
theorem counterexampleLeaderPos_zero : counterexampleLeaderPos 0 = -1 := by
  simp only [counterexampleLeaderPos_apply, neg_zero, mul_zero, Real.exp_zero]
  norm_num

/-- Exact time derivative of `counterexampleFollowerMean` satisfying the follower mean ODE
`m_F' = (1 / 2) * (x_L - m_F)`. -/
theorem hasDerivAt_counterexampleFollowerMean (t : ℝ) :
    HasDerivAt counterexampleFollowerMean
      ((1 / 2) * (counterexampleLeaderPos t - counterexampleFollowerMean t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    convert (hasDerivAt_id t).fun_neg.exp using 1
    · funext s; simp only [id_eq]
    · simp only [id_eq]; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-50 * s)) (-50 * Real.exp (-50 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -50 * s) (-50 * 1) t :=
      (hasDerivAt_id t).const_mul (-50)
    convert hlin.exp using 1
    ring
  convert (h1.const_mul (197 / 98)).fun_sub (h2.const_mul (1 / 98)) using 1
  · funext s; simp only [counterexampleFollowerMean_apply]
  · simp only [counterexampleLeaderPos_apply, counterexampleFollowerMean_apply]; ring

/-- Exact time derivative of `counterexampleLeaderPos` satisfying the controlled leader ODE
`x_L' = (1 / 2) * (m_F - x_L) + (-100) * ((1 / 2) * m_F + (1 / 2) * x_L)`. -/
theorem hasDerivAt_counterexampleLeaderPos (t : ℝ) :
    HasDerivAt counterexampleLeaderPos
      ((1 / 2) * (counterexampleFollowerMean t - counterexampleLeaderPos t) +
        (-100) * ((1 / 2) * counterexampleFollowerMean t +
          (1 / 2) * counterexampleLeaderPos t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    convert (hasDerivAt_id t).fun_neg.exp using 1
    · funext s; simp only [id_eq]
    · simp only [id_eq]; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-50 * s)) (-50 * Real.exp (-50 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -50 * s) (-50 * 1) t :=
      (hasDerivAt_id t).const_mul (-50)
    convert hlin.exp using 1
    ring
  convert (h1.const_mul (-(197 / 98))).fun_add (h2.const_mul (99 / 98)) using 1
  · funext s; simp only [counterexampleLeaderPos_apply]
  · simp only [counterexampleLeaderPos_apply, counterexampleFollowerMean_apply]; ring

end SharedTrajectories

/-! ### 2. Counterexample to Proposition 4.4 (microscopic sparse control) -/

section MicroCounterexample

/-- Two-agent trajectory in `Fin 2 → ℝ` with follower `0` following `counterexampleFollowerMean`
and leader `1` following `counterexampleLeaderPos`. -/
@[expose] def counterexampleMicroTraj (t : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then counterexampleFollowerMean t else counterexampleLeaderPos t

/-- Definitional equality for `counterexampleMicroTraj`. -/
theorem counterexampleMicroTraj_def (t : ℝ) (i : Fin 2) :
    counterexampleMicroTraj t i =
      if i = 0 then counterexampleFollowerMean t else counterexampleLeaderPos t :=
  rfl

/-- Evaluation of `counterexampleMicroTraj` at follower index `0`. -/
@[simp]
theorem counterexampleMicroTraj_zero (t : ℝ) :
    counterexampleMicroTraj t 0 = counterexampleFollowerMean t := rfl

/-- Evaluation of `counterexampleMicroTraj` at leader index `1`. -/
@[simp]
theorem counterexampleMicroTraj_one (t : ℝ) :
    counterexampleMicroTraj t 1 = counterexampleLeaderPos t := rfl

/-- `counterexampleMicroTraj` is a global microscopic leader-follower solution for `P ≡ 1`,
`IF = {0}`, `JL = {1}`, `ωF = ωL = 1/2`, `k = -100`, and `c = 0`. -/
theorem isLeaderFollowerMicroSol_counterexample :
    IsLeaderFollowerMicroSol (fun _ _ ↦ (1 : ℝ)) ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
      (1 / 2) (1 / 2) (-100) 0 counterexampleMicroTraj := by
  refine ⟨fun t i hi ↦ ?_, fun t i hi ↦ ?_⟩
  · rw [Finset.mem_singleton] at hi
    subst hi
    have hfun : (fun s : ℝ ↦ counterexampleMicroTraj s 0) = counterexampleFollowerMean := by
      ext s; rfl
    rw [hfun]
    convert hasDerivAt_counterexampleFollowerMean t using 1
    simp only [Finset.sum_singleton, counterexampleMicroTraj_zero, counterexampleMicroTraj_one]
    ring
  · rw [Finset.mem_singleton] at hi
    subst hi
    have hfun : (fun s : ℝ ↦ counterexampleMicroTraj s 1) = counterexampleLeaderPos := by
      ext s; rfl
    rw [hfun]
    convert hasDerivAt_counterexampleLeaderPos t using 1
    simp only [Finset.sum_singleton, counterexampleMicroTraj_zero, counterexampleMicroTraj_one]
    ring

/-- Counterexample to Proposition 4.4: for `P ≡ 1`,
`IF = {0}`, `JL = {1}`, `ωF = ωL = 1/2`, `c = 0`, and `k = -100` (`|k| = 100 > 2 = 2 pBar`),
all standing hypotheses hold, yet at `t = 0` the total microscopic Lyapunov functional equals
`5 / 2 > 0` while its time derivative equals `91 / 2 > 0`, refuting
`d/dt (L^F + L^L) ≤ β (L^F + L^L)` for any `β < 0`. -/
theorem micro_sparse_control_counterexample :
    IsSymmetricKernel (fun _ _ ↦ (1 : ℝ)) ∧
    IsPosOffDiagKernel (fun _ _ ↦ (1 : ℝ)) ∧
    (0 : ℝ) < 1 / 2 ∧
    (-100 : ℝ) < 0 ∧
    2 * (1 : ℝ) < |(-100 : ℝ)| ∧
    IsLeaderFollowerMicroSol (fun _ _ ↦ (1 : ℝ)) ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
      (1 / 2) (1 / 2) (-100) 0 counterexampleMicroTraj ∧
    followerLyapunov ({0} : Finset (Fin 2)) (1 / 2) 0 (counterexampleMicroTraj 0) +
      leaderLyapunov ({1} : Finset (Fin 2)) (1 / 2) 0 (counterexampleMicroTraj 0) = 5 / 2 ∧
    deriv (fun s ↦ followerLyapunov ({0} : Finset (Fin 2)) (1 / 2) 0 (counterexampleMicroTraj s) +
      leaderLyapunov ({1} : Finset (Fin 2)) (1 / 2) 0 (counterexampleMicroTraj s)) 0 = 91 / 2 ∧
    ¬ ∃ β < 0,
      deriv (fun s ↦ followerLyapunov ({0} : Finset (Fin 2)) (1 / 2) 0 (counterexampleMicroTraj s) +
        leaderLyapunov ({1} : Finset (Fin 2)) (1 / 2) 0 (counterexampleMicroTraj s)) 0 ≤
      β * (followerLyapunov ({0} : Finset (Fin 2)) (1 / 2) 0 (counterexampleMicroTraj 0) +
        leaderLyapunov ({1} : Finset (Fin 2)) (1 / 2) 0 (counterexampleMicroTraj 0)) := by
  have hL0 :
      followerLyapunov ({0} : Finset (Fin 2)) (1 / 2) 0 (counterexampleMicroTraj 0) +
        leaderLyapunov ({1} : Finset (Fin 2)) (1 / 2) 0 (counterexampleMicroTraj 0) = 5 / 2 := by
    simp only [followerLyapunov_def, leaderLyapunov_def, Finset.sum_singleton,
      counterexampleMicroTraj_zero, counterexampleMicroTraj_one,
      counterexampleFollowerMean_zero, counterexampleLeaderPos_zero]
    norm_num
  have hhd :=
    (hasDerivAt_followerLyapunov isLeaderFollowerMicroSol_counterexample 0).fun_add
      (hasDerivAt_leaderLyapunov isLeaderFollowerMicroSol_counterexample 0)
  have hd0 :
      deriv (fun s ↦ followerLyapunov ({0} : Finset (Fin 2)) (1 / 2) 0 (counterexampleMicroTraj s) +
        leaderLyapunov ({1} : Finset (Fin 2)) (1 / 2) 0 (counterexampleMicroTraj s)) 0 =
        91 / 2 := by
    rw [hhd.deriv]
    simp only [Finset.sum_singleton, counterexampleMicroTraj_zero, counterexampleMicroTraj_one,
      counterexampleFollowerMean_zero, counterexampleLeaderPos_zero]
    norm_num
  refine ⟨fun _ _ ↦ rfl, ⟨fun _ _ ↦ zero_le_one, fun _ _ _ ↦ zero_lt_one⟩, by norm_num,
    by norm_num, by norm_num, isLeaderFollowerMicroSol_counterexample, hL0, hd0, ?_⟩
  rintro ⟨β, hβ, hle⟩
  rw [hL0, hd0] at hle
  nlinarith

end MicroCounterexample

/-! ### 3. Counterexample to Proposition 4.5 (mean-field/microscopic sparse control) -/

section MeanFieldCounterexample

/-- Gaussian follower density of mass `1 / 2`, mean `counterexampleFollowerMean t`, and variance
`exp (-2 * t)` solving the constant-kernel (`P ≡ 1`) hybrid mean-field continuity equation coupled
to a single microscopic leader at `counterexampleLeaderPos t`. -/
@[expose] def counterexampleFollowerDensity (t x : ℝ) : ℝ :=
  (1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi)) *
    Real.exp (-(x - counterexampleFollowerMean t) ^ 2 * Real.exp (2 * t) / 2)

/-- Definitional equality for `counterexampleFollowerDensity`. -/
theorem counterexampleFollowerDensity_def (t x : ℝ) :
    counterexampleFollowerDensity t x =
      (1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(x - counterexampleFollowerMean t) ^ 2 * Real.exp (2 * t) / 2) :=
  rfl

/-- Evaluation of `counterexampleFollowerDensity`. -/
@[simp]
theorem counterexampleFollowerDensity_apply (t x : ℝ) :
    counterexampleFollowerDensity t x =
      (1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(x - counterexampleFollowerMean t) ^ 2 * Real.exp (2 * t) / 2) :=
  rfl

/-- Exact time derivative `∂_t ν(t, x)` of `counterexampleFollowerDensity`. -/
@[expose] def counterexampleFollowerDt (t x : ℝ) : ℝ :=
  (1 + (1 / 2) * (counterexampleLeaderPos t - counterexampleFollowerMean t) *
      (x - counterexampleFollowerMean t) * Real.exp (2 * t) -
    (x - counterexampleFollowerMean t) ^ 2 * Real.exp (2 * t)) *
    counterexampleFollowerDensity t x

/-- Definitional equality for `counterexampleFollowerDt`. -/
theorem counterexampleFollowerDt_def (t x : ℝ) :
    counterexampleFollowerDt t x =
      (1 + (1 / 2) * (counterexampleLeaderPos t - counterexampleFollowerMean t) *
          (x - counterexampleFollowerMean t) * Real.exp (2 * t) -
        (x - counterexampleFollowerMean t) ^ 2 * Real.exp (2 * t)) *
        counterexampleFollowerDensity t x :=
  rfl

/-- Evaluation of `counterexampleFollowerDt`. -/
@[simp]
theorem counterexampleFollowerDt_apply (t x : ℝ) :
    counterexampleFollowerDt t x =
      (1 + (1 / 2) * (counterexampleLeaderPos t - counterexampleFollowerMean t) *
          (x - counterexampleFollowerMean t) * Real.exp (2 * t) -
        (x - counterexampleFollowerMean t) ^ 2 * Real.exp (2 * t)) *
        counterexampleFollowerDensity t x :=
  rfl

private theorem counterexampleFollowerDensity_nonneg (t x : ℝ) :
    0 ≤ counterexampleFollowerDensity t x := by
  rw [counterexampleFollowerDensity_apply]
  positivity

private theorem integrable_pow_mul_exp_neg_mul_sq_ce {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-b * x ^ 2)) volume := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hs : (-1 : ℝ) < (n : ℝ) := by linarith
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb hs

private theorem integral_mul_exp_neg_mul_sq_zero_ce {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have hb0 : b ≠ 0 := hb.ne'
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ -(1 / (2 * b)) * Real.exp (-b * y ^ 2))
        (x * Real.exp (-b * x ^ 2)) x := by
    intro x
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-b * y ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
      convert (((hasDerivAt_pow 2 x).const_mul (-b)).exp) using 1
      norm_num
    convert hexp.const_mul (-(1 / (2 * b))) using 1
    field_simp [hb0]
  exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (integrable_mul_exp_neg_mul_sq hb) ((integrable_exp_neg_mul_sq hb).const_mul _)

private theorem integral_sq_mul_exp_neg_mul_sq_ce {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  let F : ℝ → ℝ := fun x ↦ x * Real.exp (-b * x ^ 2)
  let F' : ℝ → ℝ := fun x ↦ Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-b * y ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
      convert (((hasDerivAt_pow 2 x).const_mul (-b)).exp) using 1
      norm_num
    convert (hasDerivAt_id x).mul hexp using 1
    · ext y; rfl
    · dsimp only [F', id_eq]; ring
  have hzero : ∫ x : ℝ, F' x = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv
      ((integrable_exp_neg_mul_sq hb).sub
        ((integrable_pow_mul_exp_neg_mul_sq_ce hb 2).const_mul (2 * b)))
      (integrable_mul_exp_neg_mul_sq hb)
  have hsub : ∫ x : ℝ, F' x =
      (∫ x : ℝ, Real.exp (-b * x ^ 2)) - 2 * b * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) := by
    change ∫ x : ℝ, (Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) = _
    rw [MeasureTheory.integral_sub (integrable_exp_neg_mul_sq hb)
      ((integrable_pow_mul_exp_neg_mul_sq_ce hb 2).const_mul (2 * b)),
      MeasureTheory.integral_const_mul]
  rw [integral_gaussian b] at hsub
  have hb0 : b ≠ 0 := hb.ne'
  have hmul : 2 * b * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) := by
    linarith
  calc ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)
      = (1 / (2 * b)) * (2 * b * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) := by
        rw [← mul_assoc, one_div_mul_cancel (mul_ne_zero two_ne_zero hb0), one_mul]
    _ = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by rw [hmul]

private theorem counterexampleFollowerDensity_eq_centered (t x : ℝ) :
    counterexampleFollowerDensity t x =
      ((1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi))) *
        Real.exp (-(Real.exp (2 * t) / 2) * (x - counterexampleFollowerMean t) ^ 2) := by
  rw [counterexampleFollowerDensity_apply]
  ring_nf

private theorem integrable_counterexampleFollowerDensity (t : ℝ) :
    Integrable (counterexampleFollowerDensity t) volume := by
  have hb : 0 < Real.exp (2 * t) / 2 := by positivity
  have heq : counterexampleFollowerDensity t =
      fun x : ℝ ↦ ((1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi))) *
        Real.exp (-(Real.exp (2 * t) / 2) * (x - counterexampleFollowerMean t) ^ 2) := by
    ext x; exact counterexampleFollowerDensity_eq_centered t x
  rw [heq]
  exact ((integrable_exp_neg_mul_sq hb).comp_sub_right (counterexampleFollowerMean t)).const_mul _

private theorem sub_pow_mul_ceDensity_fun_eq (t : ℝ) (n : ℕ) :
    (fun x : ℝ ↦ (x - counterexampleFollowerMean t) ^ n *
      counterexampleFollowerDensity t x) =
      fun x : ℝ ↦ ((1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi))) *
        ((x - counterexampleFollowerMean t) ^ n *
          Real.exp (-(Real.exp (2 * t) / 2) * (x - counterexampleFollowerMean t) ^ 2)) := by
  ext x
  rw [counterexampleFollowerDensity_eq_centered]
  ring

private theorem integrable_sub_pow_mul_ceDensity (t : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ (x - counterexampleFollowerMean t) ^ n *
      counterexampleFollowerDensity t x) volume := by
  have hb : 0 < Real.exp (2 * t) / 2 := by positivity
  rw [sub_pow_mul_ceDensity_fun_eq]
  exact ((integrable_pow_mul_exp_neg_mul_sq_ce hb n).comp_sub_right
    (counterexampleFollowerMean t)).const_mul _

private theorem sqrt_pi_div_exp_half (t : ℝ) :
    Real.sqrt (Real.pi / (Real.exp (2 * t) / 2)) = Real.sqrt (2 * Real.pi) * Real.exp (-t) := by
  have hpi_div : Real.pi / (Real.exp (2 * t) / 2) = 2 * Real.pi * (Real.exp (-t)) ^ 2 := by
    have hexp_sq : Real.exp (-t) ^ 2 = Real.exp (-(2 * t)) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    have hexp : Real.exp (2 * t) * Real.exp (-(2 * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp_sq]
    field_simp
    exact hexp.symm
  rw [hpi_div, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]

private theorem integral_counterexampleFollowerDensity (t : ℝ) :
    ∫ x : ℝ, counterexampleFollowerDensity t x = 1 / 2 := by
  have heq : counterexampleFollowerDensity t =
      fun x : ℝ ↦ ((1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi))) *
        Real.exp (-(Real.exp (2 * t) / 2) * (x - counterexampleFollowerMean t) ^ 2) := by
    ext x; exact counterexampleFollowerDensity_eq_centered t x
  rw [heq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self
      (fun u : ℝ ↦ Real.exp (-(Real.exp (2 * t) / 2) * u ^ 2)) (counterexampleFollowerMean t),
    integral_gaussian, sqrt_pi_div_exp_half]
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hexp_prod : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hsqrt_ne]
  linarith [hexp_prod]

private theorem integrable_mul_counterexampleFollowerDensity (t : ℝ) :
    Integrable (fun x : ℝ ↦ x * counterexampleFollowerDensity t x) volume := by
  have h1 : Integrable (fun x : ℝ ↦
      (x - counterexampleFollowerMean t) * counterexampleFollowerDensity t x) volume := by
    simpa only [pow_one] using integrable_sub_pow_mul_ceDensity t 1
  have h2 := (integrable_counterexampleFollowerDensity t).const_mul (counterexampleFollowerMean t)
  convert h1.add h2 using 1
  ext x
  dsimp only [Pi.add_apply]
  ring

private theorem firstMoment_counterexampleFollowerDensity (t : ℝ) :
    firstMoment (counterexampleFollowerDensity t) = (1 / 2) * counterexampleFollowerMean t := by
  have hb : 0 < Real.exp (2 * t) / 2 := by positivity
  have h1 : Integrable (fun x : ℝ ↦
      (x - counterexampleFollowerMean t) * counterexampleFollowerDensity t x) volume := by
    simpa only [pow_one] using integrable_sub_pow_mul_ceDensity t 1
  have hsub : ∫ x : ℝ, (x - counterexampleFollowerMean t) *
      counterexampleFollowerDensity t x = 0 := by
    have heq : (fun x : ℝ ↦ (x - counterexampleFollowerMean t) *
        counterexampleFollowerDensity t x) =
        fun x : ℝ ↦ ((1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi))) *
          ((x - counterexampleFollowerMean t) *
            Real.exp (-(Real.exp (2 * t) / 2) * (x - counterexampleFollowerMean t) ^ 2)) := by
      ext x
      rw [counterexampleFollowerDensity_eq_centered]
      ring
    rw [heq, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self
        (fun u : ℝ ↦ u * Real.exp (-(Real.exp (2 * t) / 2) * u ^ 2))
        (counterexampleFollowerMean t),
      integral_mul_exp_neg_mul_sq_zero_ce hb, mul_zero]
  have heq2 : (fun x : ℝ ↦ x * counterexampleFollowerDensity t x) =
      fun x : ℝ ↦ (x - counterexampleFollowerMean t) * counterexampleFollowerDensity t x +
        counterexampleFollowerMean t * counterexampleFollowerDensity t x := by
    ext x; ring
  rw [firstMoment_def, heq2,
    MeasureTheory.integral_add h1
      ((integrable_counterexampleFollowerDensity t).const_mul (counterexampleFollowerMean t)),
    MeasureTheory.integral_const_mul, hsub, integral_counterexampleFollowerDensity]
  ring

private theorem mfLyapunov_zero_counterexampleFollowerDensity (t : ℝ) :
    mfLyapunov 0 (counterexampleFollowerDensity t) =
      (1 / 2) * (Real.exp (-2 * t) + counterexampleFollowerMean t ^ 2) := by
  have hb : 0 < Real.exp (2 * t) / 2 := by positivity
  have h0 := integrable_counterexampleFollowerDensity t
  have h1 : Integrable (fun x : ℝ ↦
      (x - counterexampleFollowerMean t) * counterexampleFollowerDensity t x) volume := by
    simpa only [pow_one] using integrable_sub_pow_mul_ceDensity t 1
  have h2 := integrable_sub_pow_mul_ceDensity t 2
  have hsub1 : ∫ x : ℝ, (x - counterexampleFollowerMean t) *
      counterexampleFollowerDensity t x = 0 := by
    have heq : (fun x : ℝ ↦ (x - counterexampleFollowerMean t) *
        counterexampleFollowerDensity t x) =
        fun x : ℝ ↦ ((1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi))) *
          ((x - counterexampleFollowerMean t) *
            Real.exp (-(Real.exp (2 * t) / 2) * (x - counterexampleFollowerMean t) ^ 2)) := by
      ext x
      rw [counterexampleFollowerDensity_eq_centered]
      ring
    rw [heq, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self
        (fun u : ℝ ↦ u * Real.exp (-(Real.exp (2 * t) / 2) * u ^ 2))
        (counterexampleFollowerMean t),
      integral_mul_exp_neg_mul_sq_zero_ce hb, mul_zero]
  have hsub2 : ∫ x : ℝ, (x - counterexampleFollowerMean t) ^ 2 *
      counterexampleFollowerDensity t x = (1 / 2) * Real.exp (-2 * t) := by
    have heq : (fun x : ℝ ↦ (x - counterexampleFollowerMean t) ^ 2 *
        counterexampleFollowerDensity t x) =
        fun x : ℝ ↦ ((1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi))) *
          ((x - counterexampleFollowerMean t) ^ 2 *
            Real.exp (-(Real.exp (2 * t) / 2) * (x - counterexampleFollowerMean t) ^ 2)) := by
      ext x
      rw [counterexampleFollowerDensity_eq_centered]
      ring
    rw [heq, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self
        (fun u : ℝ ↦ u ^ 2 * Real.exp (-(Real.exp (2 * t) / 2) * u ^ 2))
        (counterexampleFollowerMean t),
      integral_sq_mul_exp_neg_mul_sq_ce hb, sqrt_pi_div_exp_half]
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hexp_t : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_2t : Real.exp (2 * t) * Real.exp (-(2 * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi)) *
          ((1 / (2 * (Real.exp (2 * t) / 2))) * (Real.sqrt (2 * Real.pi) * Real.exp (-t)))
        = (1 / 2) * ((Real.exp t * Real.exp (-t)) *
            (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) *
            (1 / Real.exp (2 * t))) := by ring
      _ = (1 / 2) * (1 * 1 * (1 / Real.exp (2 * t))) := by
          rw [hexp_t, div_self hsqrt_ne]
      _ = (1 / 2) * Real.exp (-2 * t) := by
          have hneg : -2 * t = -(2 * t) := by ring
          rw [hneg]
          field_simp
          rw [hexp_2t]
  have heq_expand : (fun x : ℝ ↦ (x - 0) ^ 2 * counterexampleFollowerDensity t x) =
      fun x : ℝ ↦ ((x - counterexampleFollowerMean t) ^ 2 * counterexampleFollowerDensity t x +
        (2 * counterexampleFollowerMean t) *
          ((x - counterexampleFollowerMean t) * counterexampleFollowerDensity t x)) +
        counterexampleFollowerMean t ^ 2 * counterexampleFollowerDensity t x := by
    ext x; ring
  have hint_mid : Integrable (fun x : ℝ ↦
      (2 * counterexampleFollowerMean t) *
        ((x - counterexampleFollowerMean t) * counterexampleFollowerDensity t x)) volume :=
    h1.const_mul _
  have hint_last : Integrable (fun x : ℝ ↦
      counterexampleFollowerMean t ^ 2 * counterexampleFollowerDensity t x) volume :=
    h0.const_mul _
  rw [mfLyapunov_def, heq_expand,
    MeasureTheory.integral_add
      (f := fun x : ℝ ↦
        (x - counterexampleFollowerMean t) ^ 2 * counterexampleFollowerDensity t x +
        (2 * counterexampleFollowerMean t) *
          ((x - counterexampleFollowerMean t) * counterexampleFollowerDensity t x))
      (g := fun x : ℝ ↦ counterexampleFollowerMean t ^ 2 * counterexampleFollowerDensity t x)
      (h2.add hint_mid) hint_last,
    MeasureTheory.integral_add
      (f := fun x : ℝ ↦
        (x - counterexampleFollowerMean t) ^ 2 * counterexampleFollowerDensity t x)
      (g := fun x : ℝ ↦
        (2 * counterexampleFollowerMean t) *
          ((x - counterexampleFollowerMean t) * counterexampleFollowerDensity t x))
      h2 hint_mid,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    hsub2, hsub1, integral_counterexampleFollowerDensity]
  ring

private theorem nonlocalOp_const_ceDensity (t x : ℝ) :
    nonlocalOp (fun _ _ ↦ (1 : ℝ)) (counterexampleFollowerDensity t) x =
      -(1 / 2) * (x - counterexampleFollowerMean t) := by
  have heq : (fun y : ℝ ↦ (1 : ℝ) * (y - x) * counterexampleFollowerDensity t y) =
      fun y : ℝ ↦ y * counterexampleFollowerDensity t y -
        x * counterexampleFollowerDensity t y := by
    ext y; ring
  rw [nonlocalOp_def, heq,
    MeasureTheory.integral_sub (integrable_mul_counterexampleFollowerDensity t)
      ((integrable_counterexampleFollowerDensity t).const_mul x),
    MeasureTheory.integral_const_mul, ← firstMoment_def,
    firstMoment_counterexampleFollowerDensity, integral_counterexampleFollowerDensity]
  ring

private theorem lfFollowerFlux_ceDensity (t x : ℝ) :
    lfFollowerFlux (fun _ _ ↦ (1 : ℝ)) ({0} : Finset (Fin 1)) (1 / 2)
        (counterexampleFollowerDensity t) (fun _ ↦ counterexampleLeaderPos t) x =
      ((1 / 2) * (counterexampleLeaderPos t - counterexampleFollowerMean t) -
        (x - counterexampleFollowerMean t)) * counterexampleFollowerDensity t x := by
  rw [lfFollowerFlux_def, nonlocalOp_const_ceDensity]
  simp only [Finset.sum_singleton]
  ring

private theorem hasDerivAt_counterexampleFollowerDensity_x (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ counterexampleFollowerDensity t y)
      (-(x - counterexampleFollowerMean t) * Real.exp (2 * t) *
        counterexampleFollowerDensity t x) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ y - counterexampleFollowerMean t) 1 x :=
    (hasDerivAt_id x).sub_const _
  have hsq : HasDerivAt (fun y : ℝ ↦ (y - counterexampleFollowerMean t) ^ 2)
      (2 * (x - counterexampleFollowerMean t)) x := by
    convert hsub.pow 2 using 1
    norm_num
  have harg : HasDerivAt
      (fun y : ℝ ↦ -(y - counterexampleFollowerMean t) ^ 2 * Real.exp (2 * t) / 2)
      (-(x - counterexampleFollowerMean t) * Real.exp (2 * t)) x := by
    convert ((hsq.neg.mul_const (Real.exp (2 * t))).div_const 2) using 1
    ring
  convert harg.exp.const_mul ((1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi))) using 1
  · ext y; rw [counterexampleFollowerDensity_apply]
  · rw [counterexampleFollowerDensity_apply]; ring

private theorem hasDerivAt_counterexampleFollowerDensity_t (t x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ counterexampleFollowerDensity r x)
      (counterexampleFollowerDt t x) t := by
  have hpre : HasDerivAt
      (fun r : ℝ ↦ (1 / 2) * (Real.exp r / Real.sqrt (2 * Real.pi)))
      ((1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi))) t := by
    convert ((Real.hasDerivAt_exp t).div_const (Real.sqrt (2 * Real.pi))).const_mul (1 / 2) using 1
  have hdiff : HasDerivAt (fun r : ℝ ↦ x - counterexampleFollowerMean r)
      (-((1 / 2) * (counterexampleLeaderPos t - counterexampleFollowerMean t))) t := by
    convert (hasDerivAt_const t x).fun_sub (hasDerivAt_counterexampleFollowerMean t) using 1
    ring
  have hsq : HasDerivAt (fun r : ℝ ↦ (x - counterexampleFollowerMean r) ^ 2)
      (2 * (x - counterexampleFollowerMean t) *
        (-((1 / 2) * (counterexampleLeaderPos t - counterexampleFollowerMean t)))) t := by
    convert hdiff.pow 2 using 1
    norm_num
  have hexp2 : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r)) (2 * Real.exp (2 * t)) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r) (2 * 1) t :=
      (hasDerivAt_id t).const_mul 2
    convert hlin.exp using 1
    ring
  have hprod := hsq.fun_neg.fun_mul hexp2
  have harg : HasDerivAt
      (fun r : ℝ ↦ -(x - counterexampleFollowerMean r) ^ 2 * Real.exp (2 * r) / 2)
      ((1 / 2) * (counterexampleLeaderPos t - counterexampleFollowerMean t) *
          (x - counterexampleFollowerMean t) * Real.exp (2 * t) -
        (x - counterexampleFollowerMean t) ^ 2 * Real.exp (2 * t)) t := by
    convert hprod.div_const 2 using 1
    ring
  convert hpre.mul harg.exp using 1
  · ext r
    dsimp only [Pi.mul_apply]
    rw [counterexampleFollowerDensity_apply]
  · rw [counterexampleFollowerDt_apply, counterexampleFollowerDensity_apply]
    ring

private theorem tendsto_pow_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun u : ℝ ↦ u ^ n * Real.exp (-b * u ^ 2)) atTop (nhds 0) := by
  have hlim_rpow : Tendsto (fun u : ℝ ↦ u ^ (n : ℝ) * Real.exp (-b * u ^ 2)) atTop (nhds 0) := by
    refine (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (n : ℝ)).tendsto_zero_of_tendsto
      (y := (0 : ℝ)) ?_
    exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
  refine hlim_rpow.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u _
  simp

private theorem tendsto_pow_mul_ceDensity_atTop (t : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ (x - counterexampleFollowerMean t) ^ n *
      counterexampleFollowerDensity t x) atTop (nhds 0) := by
  have hb : 0 < Real.exp (2 * t) / 2 := by positivity
  have hshift := (tendsto_pow_mul_exp_neg_mul_sq_atTop hb n).comp
    (Filter.tendsto_atTop_add_const_right atTop (-counterexampleFollowerMean t) Filter.tendsto_id)
  rw [sub_pow_mul_ceDensity_fun_eq]
  simpa only [Function.comp_def, id_eq, sub_eq_add_neg, mul_zero] using
    hshift.const_mul ((1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi)))

private theorem tendsto_pow_mul_ceDensity_atBot (t : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ (x - counterexampleFollowerMean t) ^ n *
      counterexampleFollowerDensity t x) atBot (nhds 0) := by
  have hb : 0 < Real.exp (2 * t) / 2 := by positivity
  have hlim_neg : Tendsto (fun u : ℝ ↦ u ^ n *
      Real.exp (-(Real.exp (2 * t) / 2) * u ^ 2)) atBot (nhds 0) := by
    have hcomp := (tendsto_pow_mul_exp_neg_mul_sq_atTop hb n).comp Filter.tendsto_neg_atBot_atTop
    have heq_neg : (fun u : ℝ ↦ (-u) ^ n *
        Real.exp (-(Real.exp (2 * t) / 2) * (-u) ^ 2)) =
        fun u : ℝ ↦ (-1 : ℝ) ^ n * (u ^ n *
          Real.exp (-(Real.exp (2 * t) / 2) * u ^ 2)) := by
      ext u
      rw [neg_pow u n]
      ring_nf
    rw [Function.comp_def, heq_neg] at hcomp
    have hmul := hcomp.const_mul ((-1 : ℝ) ^ n)
    have hcancel : (fun u : ℝ ↦ (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n *
        (u ^ n * Real.exp (-(Real.exp (2 * t) / 2) * u ^ 2)))) =
        fun u : ℝ ↦ u ^ n * Real.exp (-(Real.exp (2 * t) / 2) * u ^ 2) := by
      ext u
      rw [← mul_assoc, ← sq, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hcancel, mul_zero] at hmul
    exact hmul
  have hshift := hlim_neg.comp
    (Filter.tendsto_atBot_add_const_right atBot (-counterexampleFollowerMean t) Filter.tendsto_id)
  rw [sub_pow_mul_ceDensity_fun_eq]
  simpa only [Function.comp_def, id_eq, sub_eq_add_neg, mul_zero] using
    hshift.const_mul ((1 / 2) * (Real.exp t / Real.sqrt (2 * Real.pi)))

private theorem integrable_sq_mul_ceDensity (t : ℝ) :
    Integrable (fun x : ℝ ↦ (x - 0) ^ 2 * counterexampleFollowerDensity t x) volume := by
  have heq : (fun x : ℝ ↦ (x - 0) ^ 2 * counterexampleFollowerDensity t x) =
      fun x : ℝ ↦ ((x - counterexampleFollowerMean t) ^ 2 * counterexampleFollowerDensity t x +
        (2 * counterexampleFollowerMean t) *
          ((x - counterexampleFollowerMean t) * counterexampleFollowerDensity t x)) +
        counterexampleFollowerMean t ^ 2 * counterexampleFollowerDensity t x := by
    ext x; ring
  rw [heq]
  have h1 : Integrable (fun x : ℝ ↦
      (x - counterexampleFollowerMean t) * counterexampleFollowerDensity t x) volume := by
    simpa only [pow_one] using integrable_sub_pow_mul_ceDensity t 1
  exact ((integrable_sub_pow_mul_ceDensity t 2).add (h1.const_mul _)).add
    ((integrable_counterexampleFollowerDensity t).const_mul _)

private theorem integrable_sq_mul_ceDt_zero :
    Integrable (fun x : ℝ ↦ (x - 0) ^ 2 * counterexampleFollowerDt 0 x) volume := by
  have heq : (fun x : ℝ ↦ (x - 0) ^ 2 * counterexampleFollowerDt 0 x) =
      fun x : ℝ ↦
        (counterexampleFollowerMean 0 ^ 2 * counterexampleFollowerDensity 0 x +
          (2 * counterexampleFollowerMean 0 +
            (1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) *
              Real.exp 0 * counterexampleFollowerMean 0 ^ 2) *
            ((x - counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 x)) +
        ((1 + (1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) * Real.exp 0 *
            (2 * counterexampleFollowerMean 0) -
            Real.exp 0 * counterexampleFollowerMean 0 ^ 2) *
            ((x - counterexampleFollowerMean 0) ^ 2 * counterexampleFollowerDensity 0 x) +
          ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) * Real.exp 0 -
            Real.exp 0 * (2 * counterexampleFollowerMean 0)) *
            ((x - counterexampleFollowerMean 0) ^ 3 * counterexampleFollowerDensity 0 x) -
          Real.exp 0 *
            ((x - counterexampleFollowerMean 0) ^ 4 * counterexampleFollowerDensity 0 x)) := by
    ext x
    rw [counterexampleFollowerDt_apply]
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [heq]
  have h0 := integrable_counterexampleFollowerDensity 0
  have h1 : Integrable (fun x : ℝ ↦
      (x - counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 x) volume := by
    simpa only [pow_one] using integrable_sub_pow_mul_ceDensity 0 1
  have h2 := integrable_sub_pow_mul_ceDensity 0 2
  have h3 := integrable_sub_pow_mul_ceDensity 0 3
  have h4 := integrable_sub_pow_mul_ceDensity 0 4
  exact ((h0.const_mul _).add (h1.const_mul _)).add
    (((h2.const_mul _).add (h3.const_mul _)).sub (h4.const_mul _))

private theorem exists_dom_ceDt_zero :
    ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ x : ℝ, ∀ s ∈ ball (0 : ℝ) 1, |(x - 0) ^ 2 * counterexampleFollowerDt s x| ≤ g x := by
  let Mμ : ℝ := (197 / 98) * Real.exp 1 + (1 / 98) * Real.exp 50
  let ML : ℝ := (197 / 98) * Real.exp 1 + (99 / 98) * Real.exp 50
  have hMμ : 0 ≤ Mμ := by dsimp only [Mμ]; positivity
  have hML : 0 ≤ ML := by dsimp only [ML]; positivity
  let b0 : ℝ := Real.exp (-2) / 4
  have hb0 : 0 < b0 := by dsimp only [b0]; positivity
  let C0 : ℝ := (1 / 2) * (Real.exp 1 / Real.sqrt (2 * Real.pi)) *
    Real.exp (Mμ ^ 2 * Real.exp (-2) / 2)
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  let Kpoly : ℝ := 1 + (1 / 2) * (ML + Mμ) * (1 + Mμ) * Real.exp 2 +
    (2 + 2 * Mμ ^ 2) * Real.exp 2
  have hKpoly : 0 ≤ Kpoly := by dsimp only [Kpoly]; positivity
  let g : ℝ → ℝ := fun x ↦ (C0 * Kpoly) *
    (x ^ 2 * Real.exp (-b0 * x ^ 2) + x ^ 4 * Real.exp (-b0 * x ^ 2))
  refine ⟨g, ((integrable_pow_mul_exp_neg_mul_sq_ce hb0 2).add
    (integrable_pow_mul_exp_neg_mul_sq_ce hb0 4)).const_mul (C0 * Kpoly), ?_⟩
  intro x s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs
  have hs_lo : -1 < s := hs.1
  have hs_hi : s < 1 := hs.2
  have hμ_abs : |counterexampleFollowerMean s| ≤ Mμ := by
    rw [counterexampleFollowerMean_apply]
    have h1 : Real.exp (-s) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-50 * s) ≤ Real.exp 50 := Real.exp_le_exp.mpr (by linarith)
    calc |(197 / 98) * Real.exp (-s) - (1 / 98) * Real.exp (-50 * s)|
        ≤ |(197 / 98) * Real.exp (-s)| + |(1 / 98) * Real.exp (-50 * s)| := abs_sub _ _
      _ = (197 / 98) * Real.exp (-s) + (1 / 98) * Real.exp (-50 * s) := by
          rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      _ ≤ Mμ := by
          dsimp only [Mμ]
          gcongr
  have hL_abs : |counterexampleLeaderPos s| ≤ ML := by
    rw [counterexampleLeaderPos_apply]
    have h1 : Real.exp (-s) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-50 * s) ≤ Real.exp 50 := Real.exp_le_exp.mpr (by linarith)
    calc |-(197 / 98) * Real.exp (-s) + (99 / 98) * Real.exp (-50 * s)|
        ≤ |-(197 / 98) * Real.exp (-s)| + |(99 / 98) * Real.exp (-50 * s)| := abs_add_le _ _
      _ = (197 / 98) * Real.exp (-s) + (99 / 98) * Real.exp (-50 * s) := by
          rw [neg_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      _ ≤ ML := by
          dsimp only [ML]
          gcongr
  have hμ_sq : counterexampleFollowerMean s ^ 2 ≤ Mμ ^ 2 := by
    have h := mul_self_le_mul_self (abs_nonneg _) hμ_abs
    rw [← sq, ← sq, sq_abs] at h
    exact h
  have hexp_s : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hexp_2s_hi : Real.exp (2 * s) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  have hexp_2s_lo : Real.exp (-2) ≤ Real.exp (2 * s) := Real.exp_le_exp.mpr (by linarith)
  have hquad_lower :
      ((1 / 2) * x ^ 2 - Mμ ^ 2) * (Real.exp (-2) / 2) ≤
        (x - counterexampleFollowerMean s) ^ 2 * Real.exp (2 * s) / 2 := by
    have hx_sq : (1 / 2) * x ^ 2 - Mμ ^ 2 ≤ (x - counterexampleFollowerMean s) ^ 2 := by
      nlinarith [sq_nonneg (x - 2 * counterexampleFollowerMean s)]
    have h1 : ((1 / 2) * x ^ 2 - Mμ ^ 2) * (Real.exp (-2) / 2) ≤
        (x - counterexampleFollowerMean s) ^ 2 * (Real.exp (-2) / 2) :=
      mul_le_mul_of_nonneg_right hx_sq (by positivity)
    have h2 : (x - counterexampleFollowerMean s) ^ 2 * (Real.exp (-2) / 2) ≤
        (x - counterexampleFollowerMean s) ^ 2 * (Real.exp (2 * s) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith
  have hdens_le :
      counterexampleFollowerDensity s x ≤ C0 * Real.exp (-b0 * x ^ 2) := by
    rw [counterexampleFollowerDensity_apply]
    have hpre_le : (1 / 2) * (Real.exp s / Real.sqrt (2 * Real.pi)) ≤
        (1 / 2) * (Real.exp 1 / Real.sqrt (2 * Real.pi)) := by
      have hsqrt : 0 < Real.sqrt (2 * Real.pi) := by positivity
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_s hsqrt.le) (by norm_num)
    have hexp_le :
        Real.exp (-(x - counterexampleFollowerMean s) ^ 2 * Real.exp (2 * s) / 2) ≤
          Real.exp (Mμ ^ 2 * Real.exp (-2) / 2) * Real.exp (-b0 * x ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [b0]
      linarith
    calc ((1 / 2) * (Real.exp s / Real.sqrt (2 * Real.pi))) *
          Real.exp (-(x - counterexampleFollowerMean s) ^ 2 * Real.exp (2 * s) / 2)
        ≤ ((1 / 2) * (Real.exp 1 / Real.sqrt (2 * Real.pi))) *
            (Real.exp (Mμ ^ 2 * Real.exp (-2) / 2) * Real.exp (-b0 * x ^ 2)) :=
          mul_le_mul hpre_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = C0 * Real.exp (-b0 * x ^ 2) := by
          dsimp only [C0]
          ring
  have hx_le_one_add_sq : |x| ≤ 1 + x ^ 2 := by
    have h : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
    nlinarith [abs_nonneg x, sq_abs x]
  have hdiff_abs : |x - counterexampleFollowerMean s| ≤ (1 + Mμ) * (1 + x ^ 2) := by
    have h1 : |x - counterexampleFollowerMean s| ≤ 1 + Mμ + x ^ 2 := by
      calc |x - counterexampleFollowerMean s|
          ≤ |x| + |counterexampleFollowerMean s| := abs_sub _ _
        _ ≤ (1 + x ^ 2) + Mμ := add_le_add hx_le_one_add_sq hμ_abs
        _ = 1 + Mμ + x ^ 2 := by ring
    nlinarith [sq_nonneg x]
  have hdiff_sq : (x - counterexampleFollowerMean s) ^ 2 ≤ (2 + 2 * Mμ ^ 2) * (1 + x ^ 2) := by
    have h1 : (x - counterexampleFollowerMean s) ^ 2 ≤ 2 * x ^ 2 + 2 * Mμ ^ 2 := by
      nlinarith [sq_nonneg (x + counterexampleFollowerMean s)]
    nlinarith [sq_nonneg x]
  have hLM : |counterexampleLeaderPos s - counterexampleFollowerMean s| ≤ ML + Mμ := by
    calc |counterexampleLeaderPos s - counterexampleFollowerMean s|
        ≤ |counterexampleLeaderPos s| + |counterexampleFollowerMean s| := abs_sub _ _
      _ ≤ ML + Mμ := add_le_add hL_abs hμ_abs
  have ht1 :
      |(1 / 2) * (counterexampleLeaderPos s - counterexampleFollowerMean s) *
          (x - counterexampleFollowerMean s) * Real.exp (2 * s)| ≤
        ((1 / 2) * (ML + Mμ) * (1 + Mμ) * Real.exp 2) * (1 + x ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.exp_pos _)]
    have h1 : (1 / 2) * |counterexampleLeaderPos s - counterexampleFollowerMean s| ≤
        (1 / 2) * (ML + Mμ) := by linarith
    have h2 :
        ((1 / 2) * |counterexampleLeaderPos s - counterexampleFollowerMean s| *
          |x - counterexampleFollowerMean s|) * Real.exp (2 * s) ≤
        ((1 / 2) * (ML + Mμ) * ((1 + Mμ) * (1 + x ^ 2))) * Real.exp 2 := by
      gcongr
    have h3 :
        ((1 / 2) * (ML + Mμ) * ((1 + Mμ) * (1 + x ^ 2))) * Real.exp 2 =
          ((1 / 2) * (ML + Mμ) * (1 + Mμ) * Real.exp 2) * (1 + x ^ 2) := by ring
    linarith
  have ht2 :
      |(x - counterexampleFollowerMean s) ^ 2 * Real.exp (2 * s)| ≤
        ((2 + 2 * Mμ ^ 2) * Real.exp 2) * (1 + x ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    have h1 :
        (x - counterexampleFollowerMean s) ^ 2 * Real.exp (2 * s) ≤
          ((2 + 2 * Mμ ^ 2) * (1 + x ^ 2)) * Real.exp 2 := by
      gcongr
    have h2 :
        ((2 + 2 * Mμ ^ 2) * (1 + x ^ 2)) * Real.exp 2 =
          ((2 + 2 * Mμ ^ 2) * Real.exp 2) * (1 + x ^ 2) := by ring
    linarith
  have hpoly_le :
      |1 + (1 / 2) * (counterexampleLeaderPos s - counterexampleFollowerMean s) *
          (x - counterexampleFollowerMean s) * Real.exp (2 * s) -
        (x - counterexampleFollowerMean s) ^ 2 * Real.exp (2 * s)| ≤
        Kpoly * (1 + x ^ 2) := by
    have h1_le : (1 : ℝ) ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    calc |1 + (1 / 2) * (counterexampleLeaderPos s - counterexampleFollowerMean s) *
            (x - counterexampleFollowerMean s) * Real.exp (2 * s) -
          (x - counterexampleFollowerMean s) ^ 2 * Real.exp (2 * s)|
        ≤ |1 + (1 / 2) * (counterexampleLeaderPos s - counterexampleFollowerMean s) *
            (x - counterexampleFollowerMean s) * Real.exp (2 * s)| +
          |(x - counterexampleFollowerMean s) ^ 2 * Real.exp (2 * s)| := abs_sub _ _
      _ ≤ (|(1 : ℝ)| + |(1 / 2) * (counterexampleLeaderPos s - counterexampleFollowerMean s) *
            (x - counterexampleFollowerMean s) * Real.exp (2 * s)|) +
          |(x - counterexampleFollowerMean s) ^ 2 * Real.exp (2 * s)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ ((1 + x ^ 2) + ((1 / 2) * (ML + Mμ) * (1 + Mμ) * Real.exp 2) * (1 + x ^ 2)) +
            ((2 + 2 * Mμ ^ 2) * Real.exp 2) * (1 + x ^ 2) := by
          rw [abs_one]
          linarith
      _ = Kpoly * (1 + x ^ 2) := by
          dsimp only [Kpoly]
          ring
  have hpoly_alg : ∀ x C K b : ℝ,
      (x - 0) ^ 2 * ((K * (1 + x ^ 2)) * (C * Real.exp (-b * x ^ 2))) =
        (C * K) * (x ^ 2 * Real.exp (-b * x ^ 2) + x ^ 4 * Real.exp (-b * x ^ 2)) := by
    intro x C K b; ring
  rw [counterexampleFollowerDt_apply, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (counterexampleFollowerDensity_nonneg s x)]
  calc (x - 0) ^ 2 *
        (|1 + (1 / 2) * (counterexampleLeaderPos s - counterexampleFollowerMean s) *
            (x - counterexampleFollowerMean s) * Real.exp (2 * s) -
          (x - counterexampleFollowerMean s) ^ 2 * Real.exp (2 * s)| *
        counterexampleFollowerDensity s x)
      ≤ (x - 0) ^ 2 * ((Kpoly * (1 + x ^ 2)) * (C0 * Real.exp (-b0 * x ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact mul_le_mul hpoly_le hdens_le (counterexampleFollowerDensity_nonneg s x)
          (mul_nonneg hKpoly (by positivity))
    _ = g x := hpoly_alg x C0 Kpoly b0

/-- `counterexampleFollowerDensity` and `counterexampleFollowerDt` coupled with a single leader at
`counterexampleLeaderPos` form a classical hybrid mean-field/microscopic solution at `t = 0` for
`P ≡ 1`, `JL = {0}`, `ρF = 1/2`, `ωL = 1/2`, `k = -100`, and `c = 0`. -/
theorem isLeaderFollowerMFSolAt_counterexample :
    IsLeaderFollowerMFSolAt (fun _ _ ↦ (1 : ℝ)) ({0} : Finset (Fin 1)) (1 / 2) (1 / 2) (-100) 0
      counterexampleFollowerDensity counterexampleFollowerDt
      (fun t _ ↦ counterexampleLeaderPos t) 0 := by
  refine ⟨counterexampleFollowerDensity_nonneg 0,
    integral_counterexampleFollowerDensity 0,
    integrable_counterexampleFollowerDensity 0, ?_, ?_, ?_, ?_,
    integrable_sq_mul_ceDt_zero, ?_,
    integrable_mul_counterexampleFollowerDensity 0, ?_, ?_, ?_, ?_⟩
  · intro x
    have hfun : (fun y : ℝ ↦ lfFollowerFlux (fun _ _ ↦ (1 : ℝ)) ({0} : Finset (Fin 1)) (1 / 2)
        (counterexampleFollowerDensity 0) (fun _ ↦ counterexampleLeaderPos 0) y) =
        fun y : ℝ ↦ ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) -
          (y - counterexampleFollowerMean 0)) * counterexampleFollowerDensity 0 y := by
      ext y; exact lfFollowerFlux_ceDensity 0 y
    rw [hfun]
    have hlin : HasDerivAt
        (fun y : ℝ ↦ (1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) -
          (y - counterexampleFollowerMean 0)) (-1) x := by
      convert (((hasDerivAt_id x).sub_const (counterexampleFollowerMean 0)).fun_neg.const_add
        ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0))) using 1
      funext y; simp only [id_eq]; ring
    convert hlin.mul (hasDerivAt_counterexampleFollowerDensity_x 0 x) using 1
    rw [counterexampleFollowerDt_apply]
    ring
  · have hfun : (fun x : ℝ ↦ (x - 0) ^ 2 * lfFollowerFlux (fun _ _ ↦ (1 : ℝ))
        ({0} : Finset (Fin 1)) (1 / 2) (counterexampleFollowerDensity 0)
        (fun _ ↦ counterexampleLeaderPos 0) x) =
        fun x : ℝ ↦
          (((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) *
              counterexampleFollowerMean 0 ^ 2) *
            ((x - counterexampleFollowerMean 0) ^ 0 * counterexampleFollowerDensity 0 x) +
          ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) *
              (2 * counterexampleFollowerMean 0) - counterexampleFollowerMean 0 ^ 2) *
            ((x - counterexampleFollowerMean 0) ^ 1 * counterexampleFollowerDensity 0 x)) +
          (((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) -
              2 * counterexampleFollowerMean 0) *
            ((x - counterexampleFollowerMean 0) ^ 2 * counterexampleFollowerDensity 0 x) -
          (x - counterexampleFollowerMean 0) ^ 3 * counterexampleFollowerDensity 0 x) := by
      ext x
      rw [lfFollowerFlux_ceDensity]
      ring
    rw [hfun]
    have h0 := (tendsto_pow_mul_ceDensity_atBot 0 0).const_mul
      ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) *
        counterexampleFollowerMean 0 ^ 2)
    have h1 := (tendsto_pow_mul_ceDensity_atBot 0 1).const_mul
      ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) *
        (2 * counterexampleFollowerMean 0) - counterexampleFollowerMean 0 ^ 2)
    have h2 := (tendsto_pow_mul_ceDensity_atBot 0 2).const_mul
      ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) -
        2 * counterexampleFollowerMean 0)
    have h3 := tendsto_pow_mul_ceDensity_atBot 0 3
    simpa only [mul_zero, add_zero, sub_zero] using (h0.add h1).add (h2.sub h3)
  · have hfun : (fun x : ℝ ↦ (x - 0) ^ 2 * lfFollowerFlux (fun _ _ ↦ (1 : ℝ))
        ({0} : Finset (Fin 1)) (1 / 2) (counterexampleFollowerDensity 0)
        (fun _ ↦ counterexampleLeaderPos 0) x) =
        fun x : ℝ ↦
          (((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) *
              counterexampleFollowerMean 0 ^ 2) *
            ((x - counterexampleFollowerMean 0) ^ 0 * counterexampleFollowerDensity 0 x) +
          ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) *
              (2 * counterexampleFollowerMean 0) - counterexampleFollowerMean 0 ^ 2) *
            ((x - counterexampleFollowerMean 0) ^ 1 * counterexampleFollowerDensity 0 x)) +
          (((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) -
              2 * counterexampleFollowerMean 0) *
            ((x - counterexampleFollowerMean 0) ^ 2 * counterexampleFollowerDensity 0 x) -
          (x - counterexampleFollowerMean 0) ^ 3 * counterexampleFollowerDensity 0 x) := by
      ext x
      rw [lfFollowerFlux_ceDensity]
      ring
    rw [hfun]
    have h0 := (tendsto_pow_mul_ceDensity_atTop 0 0).const_mul
      ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) *
        counterexampleFollowerMean 0 ^ 2)
    have h1 := (tendsto_pow_mul_ceDensity_atTop 0 1).const_mul
      ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) *
        (2 * counterexampleFollowerMean 0) - counterexampleFollowerMean 0 ^ 2)
    have h2 := (tendsto_pow_mul_ceDensity_atTop 0 2).const_mul
      ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) -
        2 * counterexampleFollowerMean 0)
    have h3 := tendsto_pow_mul_ceDensity_atTop 0 3
    simpa only [mul_zero, add_zero, sub_zero] using (h0.add h1).add (h2.sub h3)
  · exact ⟨1, zero_lt_one,
      fun s _ ↦ (integrable_sq_mul_ceDensity s).aestronglyMeasurable,
      integrable_sq_mul_ceDensity 0,
      integrable_sq_mul_ceDt_zero.aestronglyMeasurable,
      exists_dom_ceDt_zero,
      fun x s _ ↦ hasDerivAt_counterexampleFollowerDensity_t s x⟩
  · have heq : (fun x : ℝ ↦ (x - 0) * lfFollowerFlux (fun _ _ ↦ (1 : ℝ))
        ({0} : Finset (Fin 1)) (1 / 2) (counterexampleFollowerDensity 0)
        (fun _ ↦ counterexampleLeaderPos 0) x) =
        fun x : ℝ ↦
          ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) *
              counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 x +
          ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0) -
              counterexampleFollowerMean 0) *
            ((x - counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 x) -
          (x - counterexampleFollowerMean 0) ^ 2 * counterexampleFollowerDensity 0 x := by
      ext x
      rw [lfFollowerFlux_ceDensity]
      ring
    rw [heq]
    have h0 := integrable_counterexampleFollowerDensity 0
    have h1 : Integrable (fun x : ℝ ↦
        (x - counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 x) volume := by
      simpa only [pow_one] using integrable_sub_pow_mul_ceDensity 0 1
    have h2 := integrable_sub_pow_mul_ceDensity 0 2
    exact ((h0.const_mul _).add (h1.const_mul _)).sub h2
  · have heq : (Function.uncurry fun x y : ℝ ↦
        (x - 0) * (1 : ℝ) * (y - x) * counterexampleFollowerDensity 0 x *
          counterexampleFollowerDensity 0 y) =
        fun z : ℝ × ℝ ↦
          (((z.1 - counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 z.1) *
            ((z.2 - counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 z.2) +
          counterexampleFollowerMean 0 *
            (counterexampleFollowerDensity 0 z.1 *
              ((z.2 - counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 z.2))) -
          (((z.1 - counterexampleFollowerMean 0) ^ 2 * counterexampleFollowerDensity 0 z.1) *
            counterexampleFollowerDensity 0 z.2 +
          counterexampleFollowerMean 0 *
            (((z.1 - counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 z.1) *
              counterexampleFollowerDensity 0 z.2)) := by
      ext z
      dsimp only [Function.uncurry]
      ring
    rw [MeasureTheory.Measure.volume_eq_prod, heq]
    have h0 := integrable_counterexampleFollowerDensity 0
    have h1 : Integrable (fun x : ℝ ↦
        (x - counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 x) volume := by
      simpa only [pow_one] using integrable_sub_pow_mul_ceDensity 0 1
    have h2 := integrable_sub_pow_mul_ceDensity 0 2
    exact ((h1.mul_prod h1).add ((h0.mul_prod h1).const_mul _)).sub
      ((h2.mul_prod h0).add ((h1.mul_prod h0).const_mul _))
  · have heq : (Function.uncurry fun x y : ℝ ↦
        (1 : ℝ) * (y - x) ^ 2 * counterexampleFollowerDensity 0 x *
          counterexampleFollowerDensity 0 y) =
        fun z : ℝ × ℝ ↦
          (counterexampleFollowerDensity 0 z.1 *
            ((z.2 - counterexampleFollowerMean 0) ^ 2 * counterexampleFollowerDensity 0 z.2) -
          (2 : ℝ) *
            (((z.1 - counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 z.1) *
              ((z.2 - counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 z.2))) +
          ((z.1 - counterexampleFollowerMean 0) ^ 2 * counterexampleFollowerDensity 0 z.1) *
            counterexampleFollowerDensity 0 z.2 := by
      ext z
      dsimp only [Function.uncurry]
      ring
    rw [MeasureTheory.Measure.volume_eq_prod, heq]
    have h0 := integrable_counterexampleFollowerDensity 0
    have h1 : Integrable (fun x : ℝ ↦
        (x - counterexampleFollowerMean 0) * counterexampleFollowerDensity 0 x) volume := by
      simpa only [pow_one] using integrable_sub_pow_mul_ceDensity 0 1
    have h2 := integrable_sub_pow_mul_ceDensity 0 2
    exact ((h0.mul_prod h2).sub ((h1.mul_prod h1).const_mul 2)).add (h2.mul_prod h0)
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    have hfun : (fun y : ℝ ↦
        (1 : ℝ) * (y - counterexampleLeaderPos 0) * counterexampleFollowerDensity 0 y) =
        fun y : ℝ ↦ y * counterexampleFollowerDensity 0 y -
          counterexampleLeaderPos 0 * counterexampleFollowerDensity 0 y := by
      ext y; ring
    have hint_y :
        ∫ y : ℝ, (1 : ℝ) * (y - counterexampleLeaderPos 0) * counterexampleFollowerDensity 0 y =
          (1 / 2) * (counterexampleFollowerMean 0 - counterexampleLeaderPos 0) := by
      rw [hfun,
        MeasureTheory.integral_sub (integrable_mul_counterexampleFollowerDensity 0)
          ((integrable_counterexampleFollowerDensity 0).const_mul _),
        MeasureTheory.integral_const_mul, ← firstMoment_def,
        firstMoment_counterexampleFollowerDensity, integral_counterexampleFollowerDensity]
      ring
    convert hasDerivAt_counterexampleLeaderPos 0 using 1
    rw [hint_y, firstMoment_counterexampleFollowerDensity]
    simp only [Finset.sum_singleton]
    ring
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    have hfun : (fun y : ℝ ↦
        (1 : ℝ) * (y - counterexampleLeaderPos 0) * counterexampleFollowerDensity 0 y) =
        fun y : ℝ ↦ y * counterexampleFollowerDensity 0 y -
          counterexampleLeaderPos 0 * counterexampleFollowerDensity 0 y := by
      ext y; ring
    rw [hfun]
    exact (integrable_mul_counterexampleFollowerDensity 0).sub
      ((integrable_counterexampleFollowerDensity 0).const_mul _)

/-- Counterexample to Proposition 4.5: for `P ≡ 1`, `JL = {0}`,
`ρF = 1/2`, `ωL = 1/2`, `c = 0`, and `k = -100` (`|k| = 100 > 2 = 2 pBar`), the Gaussian follower
density `counterexampleFollowerDensity` coupled to `counterexampleLeaderPos` satisfies all
standing and classical solution hypotheses at `t = 0`, yet the total hybrid Lyapunov functional
equals `3 > 0` while its time derivative equals `89 / 2 > 0`, refuting
`d/dt (L^ν + L^η) ≤ β (L^ν + L^η)` for any `β < 0`. -/
theorem mf_sparse_control_counterexample :
    IsSymmetricKernel (fun _ _ ↦ (1 : ℝ)) ∧
    IsPosOffDiagKernel (fun _ _ ↦ (1 : ℝ)) ∧
    (0 : ℝ) < 1 / 2 ∧
    (-100 : ℝ) < 0 ∧
    2 * (1 : ℝ) < |(-100 : ℝ)| ∧
    IsLeaderFollowerMFSolAt (fun _ _ ↦ (1 : ℝ)) ({0} : Finset (Fin 1)) (1 / 2) (1 / 2) (-100) 0
      counterexampleFollowerDensity counterexampleFollowerDt
      (fun t _ ↦ counterexampleLeaderPos t) 0 ∧
    mfLyapunov 0 (counterexampleFollowerDensity 0) +
      leaderLyapunov ({0} : Finset (Fin 1)) (1 / 2) 0 (fun _ ↦ counterexampleLeaderPos 0) = 3 ∧
    deriv (fun s ↦ mfLyapunov 0 (counterexampleFollowerDensity s) +
      leaderLyapunov ({0} : Finset (Fin 1)) (1 / 2) 0
        (fun _ ↦ counterexampleLeaderPos s)) 0 = 89 / 2 ∧
    ¬ ∃ β < 0,
      deriv (fun s ↦ mfLyapunov 0 (counterexampleFollowerDensity s) +
        leaderLyapunov ({0} : Finset (Fin 1)) (1 / 2) 0 (fun _ ↦ counterexampleLeaderPos s)) 0 ≤
      β * (mfLyapunov 0 (counterexampleFollowerDensity 0) +
        leaderLyapunov ({0} : Finset (Fin 1)) (1 / 2) 0
          (fun _ ↦ counterexampleLeaderPos 0)) := by
  have hL_eq : ∀ s : ℝ,
      mfLyapunov 0 (counterexampleFollowerDensity s) +
        leaderLyapunov ({0} : Finset (Fin 1)) (1 / 2) 0 (fun _ ↦ counterexampleLeaderPos s) =
      (1 / 2) * (Real.exp (-2 * s) + counterexampleFollowerMean s ^ 2 +
        counterexampleLeaderPos s ^ 2) := by
    intro s
    rw [mfLyapunov_zero_counterexampleFollowerDensity, leaderLyapunov_def]
    simp only [Finset.sum_singleton, sub_zero]
    ring
  have hL0 :
      mfLyapunov 0 (counterexampleFollowerDensity 0) +
        leaderLyapunov ({0} : Finset (Fin 1)) (1 / 2) 0
          (fun _ ↦ counterexampleLeaderPos 0) = 3 := by
    rw [hL_eq 0]
    simp only [mul_zero, Real.exp_zero, counterexampleFollowerMean_zero,
      counterexampleLeaderPos_zero]
    norm_num
  have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2 * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul (-2)
    convert hlin.exp using 1
    simp
  have hF_sq : HasDerivAt (fun s : ℝ ↦ counterexampleFollowerMean s ^ 2)
      (2 * counterexampleFollowerMean 0 *
        ((1 / 2) * (counterexampleLeaderPos 0 - counterexampleFollowerMean 0))) 0 := by
    convert (hasDerivAt_counterexampleFollowerMean 0).pow 2 using 1
    norm_num
  have hL_sq : HasDerivAt (fun s : ℝ ↦ counterexampleLeaderPos s ^ 2)
      (2 * counterexampleLeaderPos 0 *
        ((1 / 2) * (counterexampleFollowerMean 0 - counterexampleLeaderPos 0) +
          (-100) * ((1 / 2) * counterexampleFollowerMean 0 +
            (1 / 2) * counterexampleLeaderPos 0))) 0 := by
    convert (hasDerivAt_counterexampleLeaderPos 0).pow 2 using 1
    norm_num
  have hderiv_tot :
      HasDerivAt (fun s : ℝ ↦ mfLyapunov 0 (counterexampleFollowerDensity s) +
        leaderLyapunov ({0} : Finset (Fin 1)) (1 / 2) 0 (fun _ ↦ counterexampleLeaderPos s))
        (89 / 2) 0 := by
    have hfun : (fun s : ℝ ↦ mfLyapunov 0 (counterexampleFollowerDensity s) +
        leaderLyapunov ({0} : Finset (Fin 1)) (1 / 2) 0 (fun _ ↦ counterexampleLeaderPos s)) =
        fun s : ℝ ↦ (1 / 2) * (Real.exp (-2 * s) + counterexampleFollowerMean s ^ 2 +
          counterexampleLeaderPos s ^ 2) := by
      ext s; exact hL_eq s
    rw [hfun]
    convert ((hexp_d.add hF_sq).add hL_sq).const_mul (1 / 2) using 1
    simp only [counterexampleFollowerMean_zero, counterexampleLeaderPos_zero]
    norm_num
  have hd0 :
      deriv (fun s ↦ mfLyapunov 0 (counterexampleFollowerDensity s) +
        leaderLyapunov ({0} : Finset (Fin 1)) (1 / 2) 0 (fun _ ↦ counterexampleLeaderPos s)) 0 =
        89 / 2 :=
    hderiv_tot.deriv
  refine ⟨fun _ _ ↦ rfl, ⟨fun _ _ ↦ zero_le_one, fun _ _ _ ↦ zero_lt_one⟩, by norm_num,
    by norm_num, by norm_num, isLeaderFollowerMFSolAt_counterexample, hL0, hd0, ?_⟩
  rintro ⟨β, hβ, hle⟩
  rw [hL0, hd0] at hle
  nlinarith

end MeanFieldCounterexample

end Papers.arxiv_2503_14113
