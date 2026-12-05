module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingjian Li, Kelvin Kan, Deepanshu Verma,
   Krishna Kumar, Stanley Osher, and Ján Drgoňa, "Zero-Shot Transferable Solution Method for
   Parametric Optimal Control Problems", arXiv:2509.18404 (2026-03-11),
   https://arxiv.org/abs/2509.18404. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Shared Definitions for Parametric Optimal Control with Function Encoders

This module defines the shared mathematical objects underlying the formalization of
*Zero-Shot Transferable Solution Method for Parametric Optimal Control Problems*
(`arXiv:2509.18404` (`2026-03-11`)):

1. `OptimalControl.ParametricControlProblem`: finite-horizon parametric optimal control problem in
   `ℝ^n` (state) and `ℝ^m` (control) with fixed-form dynamics `f(x, u, t)`, admissible control set
   `𝒰 ⊆ ℝ^m`, and task-parameterized Bolza running cost `L(x, u, t; η)` and terminal cost
   `G(x; η)`.
2. `OptimalControl.GaussianObstacle`: Gaussian state-penalty obstacle
   `Q(x; A, μ, σ) = A * exp (-(1 / (2 * σ ^ 2)) * ‖x - μ‖ ^ 2)` and finite obstacle superpositions.
3. `OptimalControl.packStateTime` / `OptimalControl.unpackStateTime` /
   `OptimalControl.homeomorphStateTime`: canonical topological and norm-preserving identification
   between state-time pairs `(x, t) ∈ EuclideanSpace ℝ (Fin n) × ℝ` and
   `EuclideanSpace ℝ (Fin (n + 1))`.

## Main declarations

- `OptimalControl.ParametricControlProblem`, `OptimalControl.ParametricControlProblem.dynTimeFirst`,
  `OptimalControl.ParametricControlProblem.runningCostTimeFirst`
- `OptimalControl.GaussianObstacle`, `OptimalControl.GaussianObstacle.eval`,
  `OptimalControl.GaussianObstacle.sumEval`, `OptimalControl.GaussianObstacle.contDiff_eval`
- `OptimalControl.packStateTime`, `OptimalControl.unpackStateTime`,
  `OptimalControl.norm_sq_packStateTime`, `OptimalControl.homeomorphStateTime`

## Source correspondence

- `\eqref{eq:control_dynamics}`, `\eqref{eq:control_obj_parameterized}`, `\eqref{eq:feedback_form}`:
  `OptimalControl.ParametricControlProblem`, `OptimalControl.packStateTime`.
- Section 5 Gaussian obstacles (`sec:example_2d`, `sec:example_bike`):
  `OptimalControl.GaussianObstacle`, `OptimalControl.GaussianObstacle.eval`,
  `OptimalControl.GaussianObstacle.sumEval`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2509_18404

namespace OptimalControl

/-! ### Parametric Optimal Control Problems -/

section ParametricProblem

/-- A continuous-time **parametric optimal control problem** with fixed-form state dynamics
`dynamics : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)`,
control constraint set `controlConstraint ⊆ EuclideanSpace ℝ (Fin m)`, time horizon `horizon : ℝ`,
and task-parameterized running cost `runningCost η` and terminal cost `terminalCost η`. -/
@[ext]
structure ParametricControlProblem (n m : ℕ) (Θ : Type*) where
  /-- Time horizon `T`. -/
  horizon : ℝ
  /-- System dynamics `f(x, u, t)`. -/
  dynamics : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)
  /-- Admissible control set `𝒰 ⊆ ℝ^m`. -/
  controlConstraint : Set (EuclideanSpace ℝ (Fin m))
  /-- Task-parameterized running cost `L(x, u, t; η)`. -/
  runningCost : Θ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ
  /-- Task-parameterized terminal cost `G(x; η)`. -/
  terminalCost : Θ → EuclideanSpace ℝ (Fin n) → ℝ

namespace ParametricControlProblem

variable {n m : ℕ} {Θ : Type*}

/-- Time-first currying `t ↦ x ↦ u ↦ P.dynamics x u t` matching `Dynamics` APIs. -/
def dynTimeFirst (P : ParametricControlProblem n m Θ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  P.dynamics x u t

/-- Definitional unfolding of `ParametricControlProblem.dynTimeFirst`. -/
lemma dynTimeFirst_def (P : ParametricControlProblem n m Θ) :
    P.dynTimeFirst = fun t x u ↦ P.dynamics x u t := rfl

/-- Pointwise evaluation of `ParametricControlProblem.dynTimeFirst`. -/
@[simp, grind =]
lemma dynTimeFirst_apply (P : ParametricControlProblem n m Θ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    P.dynTimeFirst t x u = P.dynamics x u t := rfl

/-- Time-first currying `t ↦ x ↦ u ↦ P.runningCost η x u t` matching `Dynamics` APIs. -/
def runningCostTimeFirst (P : ParametricControlProblem n m Θ) (η : Θ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.runningCost η x u t

/-- Definitional unfolding of `ParametricControlProblem.runningCostTimeFirst`. -/
lemma runningCostTimeFirst_def (P : ParametricControlProblem n m Θ) (η : Θ) :
    P.runningCostTimeFirst η = fun t x u ↦ P.runningCost η x u t := rfl

/-- Pointwise evaluation of `ParametricControlProblem.runningCostTimeFirst`. -/
@[simp, grind =]
lemma runningCostTimeFirst_apply (P : ParametricControlProblem n m Θ) (η : Θ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    P.runningCostTimeFirst η t x u = P.runningCost η x u t := rfl

end ParametricControlProblem

end ParametricProblem

/-! ### Gaussian Obstacles -/

section GaussianObstacles

/-- A Gaussian state-cost obstacle with peak amplitude `amplitude`, center `center`, and width
parameter `spread`. -/
@[ext]
structure GaussianObstacle (d : ℕ) where
  /-- Amplitude `A`. -/
  amplitude : ℝ
  /-- Obstacle center `μ ∈ ℝ^d`. -/
  center : EuclideanSpace ℝ (Fin d)
  /-- Standard-deviation width parameter `σ`. -/
  spread : ℝ

namespace GaussianObstacle

variable {d : ℕ}

/-- Gaussian obstacle penalty `Q(x; A, μ, σ) = A * exp (-(1 / (2 * σ ^ 2)) * ‖x - μ‖ ^ 2)`. -/
noncomputable def eval (obs : GaussianObstacle d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  obs.amplitude * Real.exp (-(1 / (2 * obs.spread ^ 2)) * ‖x - obs.center‖ ^ 2)

/-- Definitional expansion of `GaussianObstacle.eval`. -/
lemma eval_def (obs : GaussianObstacle d) :
    obs.eval = fun x ↦
      obs.amplitude * Real.exp (-(1 / (2 * obs.spread ^ 2)) * ‖x - obs.center‖ ^ 2) := rfl

/-- Pointwise evaluation of `GaussianObstacle.eval`. -/
@[simp, grind =]
lemma eval_apply (obs : GaussianObstacle d) (x : EuclideanSpace ℝ (Fin d)) :
    obs.eval x = obs.amplitude * Real.exp (-(1 / (2 * obs.spread ^ 2)) * ‖x - obs.center‖ ^ 2) :=
  rfl

/-- At the obstacle center, `obs.eval obs.center = obs.amplitude`. -/
lemma eval_center (obs : GaussianObstacle d) : obs.eval obs.center = obs.amplitude := by
  simp [eval_apply]

/-- Nonnegativity of `GaussianObstacle.eval` when `0 ≤ obs.amplitude`. -/
lemma eval_nonneg (obs : GaussianObstacle d) (hA : 0 ≤ obs.amplitude)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ obs.eval x :=
  mul_nonneg hA (Real.exp_pos _).le

/-- Strict positivity of `GaussianObstacle.eval` when `0 < obs.amplitude`. -/
lemma eval_pos (obs : GaussianObstacle d) (hA : 0 < obs.amplitude)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < obs.eval x :=
  mul_pos hA (Real.exp_pos _)

/-- Upper bound `obs.eval x ≤ obs.amplitude` when `0 ≤ obs.amplitude`. -/
lemma eval_le_amplitude (obs : GaussianObstacle d) (hA : 0 ≤ obs.amplitude)
    (x : EuclideanSpace ℝ (Fin d)) : obs.eval x ≤ obs.amplitude := by
  have hexp : Real.exp (-(1 / (2 * obs.spread ^ 2)) * ‖x - obs.center‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  calc obs.eval x = obs.amplitude * Real.exp _ := eval_apply obs x
    _ ≤ obs.amplitude * 1 := mul_le_mul_of_nonneg_left hexp hA
    _ = obs.amplitude := mul_one _

/-- Away from `obs.center`, positive `amplitude` and nonzero `spread` give strict decay
`obs.eval x < obs.amplitude`. -/
lemma eval_lt_amplitude_of_ne (obs : GaussianObstacle d) (hA : 0 < obs.amplitude)
    (hσ : obs.spread ≠ 0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ obs.center) :
    obs.eval x < obs.amplitude := by
  have hnorm : 0 < ‖x - obs.center‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hden : 0 < 2 * obs.spread ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hσ)
  have hexp : Real.exp (-(1 / (2 * obs.spread ^ 2)) * ‖x - obs.center‖ ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr hden)) hnorm
  calc obs.eval x = obs.amplitude * Real.exp _ := eval_apply obs x
    _ < obs.amplitude * 1 := mul_lt_mul_of_pos_left hexp hA
    _ = obs.amplitude := mul_one _

/-- Smoothness (`ContDiff ℝ m`) of `GaussianObstacle.eval` for every smoothness order `m`. -/
theorem contDiff_eval (obs : GaussianObstacle d) (m : WithTop ℕ∞) : ContDiff ℝ m obs.eval := by
  have heq : obs.eval = fun x : EuclideanSpace ℝ (Fin d) ↦
      obs.amplitude * Real.exp
        (-(1 / (2 * obs.spread ^ 2)) * ∑ i : Fin d, (x.ofLp i - obs.center.ofLp i) ^ 2) := by
    ext x
    rw [eval_apply, EuclideanSpace.norm_sq_eq]
    congr 3
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [heq]
  have hsq : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, (x.ofLp i - obs.center.ofLp i) ^ 2) :=
    ContDiff.sum fun i _ ↦ by
      let coord : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
        { toFun := fun x ↦ x.ofLp i
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i }
      exact (coord.contDiff.sub contDiff_const).pow 2
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hsq))

/-- Superposition of finitely many Gaussian obstacles `∑ i, (obs i).eval x`. -/
noncomputable def sumEval {k : ℕ} (obs : Fin k → GaussianObstacle d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin k, (obs i).eval x

/-- Definitional expansion of `GaussianObstacle.sumEval`. -/
lemma sumEval_def {k : ℕ} (obs : Fin k → GaussianObstacle d) :
    sumEval obs = fun x ↦ ∑ i : Fin k, (obs i).eval x := rfl

/-- Pointwise evaluation of `GaussianObstacle.sumEval`. -/
@[simp, grind =]
lemma sumEval_apply {k : ℕ} (obs : Fin k → GaussianObstacle d)
    (x : EuclideanSpace ℝ (Fin d)) :
    sumEval obs x = ∑ i : Fin k, (obs i).eval x := rfl

/-- Nonnegativity of `GaussianObstacle.sumEval` when every obstacle has nonnegative amplitude. -/
lemma sumEval_nonneg {k : ℕ} (obs : Fin k → GaussianObstacle d)
    (hA : ∀ i, 0 ≤ (obs i).amplitude) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sumEval obs x :=
  Finset.sum_nonneg fun i _ ↦ (obs i).eval_nonneg (hA i) x

/-- Smoothness of `GaussianObstacle.sumEval`. -/
theorem contDiff_sumEval {k : ℕ} (obs : Fin k → GaussianObstacle d) (m : WithTop ℕ∞) :
    ContDiff ℝ m (sumEval obs) :=
  ContDiff.sum fun i _ ↦ (obs i).contDiff_eval m

end GaussianObstacle

end GaussianObstacles

/-! ### State–Time Packing Equivalence -/

section StateTimePacking

variable {n : ℕ}

/-- Embeds a state-time pair `(x, t) ∈ EuclideanSpace ℝ (Fin n) × ℝ` into
`EuclideanSpace ℝ (Fin (n + 1))` by appending `t` as the last coordinate. -/
def packStateTime (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp t)

/-- Projects `z ∈ EuclideanSpace ℝ (Fin (n + 1))` back to `(x, t)` using the initial `n`
coordinates and the final coordinate. -/
def unpackStateTime (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) × ℝ :=
  (WithLp.toLp 2 (Fin.init z.ofLp), z.ofLp (Fin.last n))

/-- Definitional expansion of `OptimalControl.packStateTime`. -/
lemma packStateTime_def (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    packStateTime x t = WithLp.toLp 2 (Fin.snoc x.ofLp t) := rfl

/-- Definitional expansion of `OptimalControl.unpackStateTime`. -/
lemma unpackStateTime_def (z : EuclideanSpace ℝ (Fin (n + 1))) :
    unpackStateTime z = (WithLp.toLp 2 (Fin.init z.ofLp), z.ofLp (Fin.last n)) := rfl

@[simp, grind =]
lemma packStateTime_ofLp_castSucc (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    (packStateTime x t).ofLp i.castSucc = x.ofLp i := by
  simp [packStateTime_def]

@[simp, grind =]
lemma packStateTime_ofLp_last (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (packStateTime x t).ofLp (Fin.last n) = t := by
  simp [packStateTime_def]

@[simp, grind =]
lemma unpackStateTime_fst_ofLp (z : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    (unpackStateTime z).1.ofLp i = z.ofLp i.castSucc := rfl

@[simp, grind =]
lemma unpackStateTime_snd (z : EuclideanSpace ℝ (Fin (n + 1))) :
    (unpackStateTime z).2 = z.ofLp (Fin.last n) := rfl

@[simp, grind =]
lemma unpackStateTime_packStateTime (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    unpackStateTime (packStateTime x t) = (x, t) := by
  ext i
  · simp [unpackStateTime_fst_ofLp]
  · simp [unpackStateTime_snd]

lemma packStateTime_unpackStateTime (z : EuclideanSpace ℝ (Fin (n + 1))) :
    packStateTime (unpackStateTime z).1 (unpackStateTime z).2 = z := by
  refine PiLp.ext fun j ↦ ?_
  induction j using Fin.lastCases with
  | last => simp [packStateTime_ofLp_last]
  | cast i => simp [packStateTime_ofLp_castSucc]

/-- Injectivity of `packStateTime` on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
lemma packStateTime_injective :
    Function.Injective (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ packStateTime p.1 p.2) :=
  fun p q hpq ↦ by simpa using congrArg unpackStateTime hpq

/-- Euclidean squared norm of `packStateTime x t` splits as `‖x‖ ^ 2 + t ^ 2`. -/
theorem norm_sq_packStateTime (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖packStateTime x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [Real.norm_eq_abs, sq_abs]

/-- Continuity of `p ↦ packStateTime p.1 p.2`. -/
@[fun_prop]
theorem continuous_packStateTime :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ packStateTime p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  induction j using Fin.lastCases with
  | last =>
    simpa only [Fin.snoc_last] using continuous_snd
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact Continuous.comp
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i) continuous_fst

/-- Continuity of `unpackStateTime`. -/
@[fun_prop]
theorem continuous_unpackStateTime :
    Continuous (unpackStateTime : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) × ℝ) :=
  Continuous.prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i.castSucc))
    (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n))

/-- Homeomorphism identifying `EuclideanSpace ℝ (Fin n) × ℝ` with
`EuclideanSpace ℝ (Fin (n + 1))`. -/
def homeomorphStateTime (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := packStateTime p.1 p.2
  invFun := unpackStateTime
  left_inv p := unpackStateTime_packStateTime p.1 p.2
  right_inv := packStateTime_unpackStateTime
  continuous_toFun := continuous_packStateTime
  continuous_invFun := continuous_unpackStateTime

@[simp, grind =]
lemma homeomorphStateTime_apply (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    homeomorphStateTime n p = packStateTime p.1 p.2 := rfl

@[simp, grind =]
lemma homeomorphStateTime_symm_apply (z : EuclideanSpace ℝ (Fin (n + 1))) :
    (homeomorphStateTime n).symm z = unpackStateTime z := rfl

end StateTimePacking

end OptimalControl

end Papers.arxiv_2509_18404
