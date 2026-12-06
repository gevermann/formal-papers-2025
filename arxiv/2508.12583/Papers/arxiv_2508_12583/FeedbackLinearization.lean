module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Faisal, "Feedback Linearization for
   Replicator Dynamics: A Control Framework for Evolutionary Game Convergence", arXiv:2508.12583
   (v1), https://arxiv.org/abs/2508.12583. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12583.Defs
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation

/-!
# Closed-Loop Feedback Linearization, Simplex Invariance, and Exponential Stability

Formalization of Section 6 (Equations (9)–(15) and Proof 2) of Adil Faisal, *Feedback
Linearization for Replicator Dynamics: A Control Framework for Evolutionary Game Convergence*
(`arXiv:2508.12583v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_12583.quadLyapunov_self`,
  `Papers.arxiv_2508_12583.quadLyapunov_nonneg`,
  `Papers.arxiv_2508_12583.quadLyapunov_eq_zero_iff`,
  `Papers.arxiv_2508_12583.quadLyapunov_pos_of_ne`: positive-definiteness of the quadratic
  Lyapunov candidate `quadLyapunov`.
- `Papers.arxiv_2508_12583.closedLoopTraj₁`,
  `Papers.arxiv_2508_12583.closedLoopTraj₂` (with `closedLoopTraj₁_def`, `closedLoopTraj₂_def`),
  `Papers.arxiv_2508_12583.hasDerivAt_closedLoopTraj₁`,
  `Papers.arxiv_2508_12583.hasDerivAt_closedLoopTraj₂`,
  `Papers.arxiv_2508_12583.eq_closedLoopTraj₁`,
  `Papers.arxiv_2508_12583.eq_closedLoopTraj₂`,
  `Papers.arxiv_2508_12583.closedLoopTraj₁_pos`,
  `Papers.arxiv_2508_12583.closedLoopTraj₂_pos`,
  `Papers.arxiv_2508_12583.closedLoopTraj₁_mem_simplexSet`,
  `Papers.arxiv_2508_12583.closedLoopTraj₂_mem_simplexSet`,
  `Papers.arxiv_2508_12583.exists_nonuniform_closedLoopTraj₁_not_mem_simplexSet`: explicit
  closed-form exponential trajectories of the linearized ODEs, uniqueness, positivity, simplex
  invariance under uniform nonnegative gains, and a non-uniform gain witness leaving the simplex.
- `Papers.arxiv_2508_12583.klLyapunovLieDerivClosedLoop` (with
  `klLyapunovLieDerivClosedLoop_def`),
  `Papers.arxiv_2508_12583.hasDerivAt_klLyapunov_closedLoop`,
  `Papers.arxiv_2508_12583.klLyapunovLieDerivClosedLoop_nonpos_of_uniform`,
  `Papers.arxiv_2508_12583.exists_nonuniform_klLyapunovLieDerivClosedLoop_pos`: Lie derivative of
  `klLyapunov` along the closed-loop dynamics, nonpositivity for uniform gains on the simplex, and
  an explicit `Fin 2` interior simplex witness showing that non-uniform positive gains can yield a
  strictly positive KL Lie derivative.
- `Papers.arxiv_2508_12583.hasDerivAt_quadLyapunov_closedLoop`,
  `Papers.arxiv_2508_12583.hasDerivAt_quadLyapunov_controlledReplicator`,
  `Papers.arxiv_2508_12583.quadLyapunovLieDeriv_nonpos`,
  `Papers.arxiv_2508_12583.quadLyapunovLieDeriv_lt_zero_of_ne`,
  `Papers.arxiv_2508_12583.quadLyapunovLieDeriv_le_neg_two_mul`,
  `Papers.arxiv_2508_12583.quadLyapunov_exp_decay_closedLoop`,
  `Papers.arxiv_2508_12583.tendsto_equilibrium_of_closedLoop`,
  `Papers.arxiv_2508_12583.tendsto_bimatrixPayoffDiff_zero_of_closedLoop`,
  `Papers.arxiv_2508_12583.tendsto_bimatrixPayoffDiff_zero_of_closedLoop_ode`: quadratic Lyapunov
  decay, global exponential and asymptotic stability for arbitrary positive gains, and convergence
  of excess payoffs to zero.

## Source correspondence

- Equations (9)–(15) (`main.tex`, Section 6): controlled replicator
  dynamics, feedback-linearizing control inputs, and decoupled linear closed-loop systems.
- Proof 2 (`main.tex`, Section 6): breakdown of the KL Lyapunov
  candidate outside uniform-gain / componentwise regimes, quadratic Lyapunov positive-definiteness,
  negative-definite Lie derivative $\dot{V}_2(x,y) = -\sum_i k_i(x_i - x_i^*)^2 -
  \sum_j c_j(y_j - y_j^*)^2 < 0$, global convergence $(x(t), y(t)) \to (x^*, y^*)$, and
  convergence of payoff deviations $\{Ay\}_i - x^T A y \to 0$ and $\{Bx\}_j - y^T B x \to 0$.

## Formalization Notes

`closedLoopTraj₁_mem_simplexSet` and `closedLoopTraj₂_mem_simplexSet` require uniform gains
(`k i = α`, `c j = β`), since distinct positive gains generally leave the simplex hyperplane
(`exists_nonuniform_closedLoopTraj₁_not_mem_simplexSet`), while positivity and quadratic exponential
convergence hold for arbitrary positive gains. See `Papers/arxiv_2508_12583/Defs.lean` and
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2508_12583

public section

open Filter Matrix GameTheory InformationTheory Topology

/-! ### 1. Quadratic Lyapunov Positive-Definiteness -/

section QuadDefiniteness

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- The quadratic Lyapunov candidate `quadLyapunov` vanishes at `(xStar, yStar)`. -/
theorem quadLyapunov_self (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ) :
    quadLyapunov xStar yStar xStar yStar = 0 := by
  simp [quadLyapunov_apply]

/-- Nonnegativity `0 ≤ quadLyapunov xStar yStar x y` for all `(x, y)`. -/
theorem quadLyapunov_nonneg (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    0 ≤ quadLyapunov xStar yStar x y := by
  rw [quadLyapunov_apply]
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦ by positivity)
    (Finset.sum_nonneg fun j _ ↦ by positivity)

/-- `quadLyapunov xStar yStar x y = 0` if and only if `(x, y) = (xStar, yStar)`. -/
theorem quadLyapunov_eq_zero_iff (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    quadLyapunov xStar yStar x y = 0 ↔ x = xStar ∧ y = yStar := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [quadLyapunov_apply] at h
    have hsum := (add_eq_zero_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ by positivity)
      (Finset.sum_nonneg fun j _ ↦ by positivity)).mp h
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ by positivity).mp
        hsum.1 i (Finset.mem_univ i)
      have hsq : (x i - xStar i) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ by positivity).mp
        hsum.2 j (Finset.mem_univ j)
      have hsq : (y j - yStar j) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro ⟨rfl, rfl⟩
    exact quadLyapunov_self x y

/-- Strict positivity `0 < quadLyapunov xStar yStar x y` whenever `(x, y) ≠ (xStar, yStar)`. -/
theorem quadLyapunov_pos_of_ne {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ} {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hne : (x, y) ≠ (xStar, yStar)) :
    0 < quadLyapunov xStar yStar x y :=
  lt_of_le_of_ne (quadLyapunov_nonneg xStar yStar x y)
    (fun h ↦ hne (Prod.ext_iff.mpr ((quadLyapunov_eq_zero_iff xStar yStar x y).mp h.symm)))

end QuadDefiniteness

/-! ### 2. Closed-Loop Exponential Trajectories and Simplex Invariance -/

section ClosedLoopTrajectory

variable {ι₁ ι₂ : Type*}

/-- Closed-form exponential trajectory `x_i(t) = x_i^* + (x_{0,i} - x_i^*) e^{-k_i t}` solving the
linearized closed-loop dynamics for player 1 (Eq. (15)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def closedLoopTraj₁ (xStar k x₀ : ι₁ → ℝ) (t : ℝ) (i : ι₁) : ℝ :=
  xStar i + (x₀ i - xStar i) * Real.exp (-k i * t)

lemma closedLoopTraj₁_def (xStar k x₀ : ι₁ → ℝ) (t : ℝ) :
    closedLoopTraj₁ xStar k x₀ t = fun i ↦ xStar i + (x₀ i - xStar i) * Real.exp (-k i * t) := rfl

/-- Componentwise evaluation of `closedLoopTraj₁`. -/
@[simp]
theorem closedLoopTraj₁_apply (xStar k x₀ : ι₁ → ℝ) (t : ℝ) (i : ι₁) :
    closedLoopTraj₁ xStar k x₀ t i = xStar i + (x₀ i - xStar i) * Real.exp (-k i * t) := rfl

/-- Closed-form exponential trajectory `y_j(t) = y_j^* + (y_{0,j} - y_j^*) e^{-c_j t}` solving the
linearized closed-loop dynamics for player 2 (Eq. (15)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def closedLoopTraj₂ (yStar c y₀ : ι₂ → ℝ) (t : ℝ) (j : ι₂) : ℝ :=
  yStar j + (y₀ j - yStar j) * Real.exp (-c j * t)

lemma closedLoopTraj₂_def (yStar c y₀ : ι₂ → ℝ) (t : ℝ) :
    closedLoopTraj₂ yStar c y₀ t = fun j ↦ yStar j + (y₀ j - yStar j) * Real.exp (-c j * t) := rfl

/-- Componentwise evaluation of `closedLoopTraj₂`. -/
@[simp]
theorem closedLoopTraj₂_apply (yStar c y₀ : ι₂ → ℝ) (t : ℝ) (j : ι₂) :
    closedLoopTraj₂ yStar c y₀ t j = yStar j + (y₀ j - yStar j) * Real.exp (-c j * t) := rfl

/-- At `t = 0`, `closedLoopTraj₁` evaluates to the initial strategy `x₀`. -/
@[simp]
theorem closedLoopTraj₁_zero (xStar k x₀ : ι₁ → ℝ) :
    closedLoopTraj₁ xStar k x₀ 0 = x₀ := by
  ext i
  simp [closedLoopTraj₁_apply]

/-- At `t = 0`, `closedLoopTraj₂` evaluates to the initial strategy `y₀`. -/
@[simp]
theorem closedLoopTraj₂_zero (yStar c y₀ : ι₂ → ℝ) :
    closedLoopTraj₂ yStar c y₀ 0 = y₀ := by
  ext j
  simp [closedLoopTraj₂_apply]

/-- `closedLoopTraj₁` solves `ẋ_i = -k_i (x_i - x_i^*)` at every `t : ℝ`. -/
theorem hasDerivAt_closedLoopTraj₁ (xStar k x₀ : ι₁ → ℝ) (t : ℝ) (i : ι₁) :
    HasDerivAt (fun s ↦ closedLoopTraj₁ xStar k x₀ s i)
      (closedLoopVecField₁ xStar k (closedLoopTraj₁ xStar k x₀ t) i) t := by
  have hlin : HasDerivAt (fun s ↦ -k i * s) (-k i) t := by
    simpa using (hasDerivAt_id t).const_mul (-k i)
  have hd := ((hlin.exp).const_mul (x₀ i - xStar i)).const_add (xStar i)
  refine hd.congr_deriv ?_
  simp only [closedLoopVecField₁_apply, closedLoopTraj₁_apply]
  ring

/-- `closedLoopTraj₂` solves `ẏ_j = -c_j (y_j - y_j^*)` at every `t : ℝ`. -/
theorem hasDerivAt_closedLoopTraj₂ (yStar c y₀ : ι₂ → ℝ) (t : ℝ) (j : ι₂) :
    HasDerivAt (fun s ↦ closedLoopTraj₂ yStar c y₀ s j)
      (closedLoopVecField₂ yStar c (closedLoopTraj₂ yStar c y₀ t) j) t := by
  have hlin : HasDerivAt (fun s ↦ -c j * s) (-c j) t := by
    simpa using (hasDerivAt_id t).const_mul (-c j)
  have hd := ((hlin.exp).const_mul (y₀ j - yStar j)).const_add (yStar j)
  refine hd.congr_deriv ?_
  simp only [closedLoopVecField₂_apply, closedLoopTraj₂_apply]
  ring

private lemma const_of_hasDerivAt_eq_zero {g : ℝ → ℝ} (hg : ∀ s, HasDerivAt g 0 s) (t : ℝ) :
    g t = g 0 := by
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hcont.continuousOn
      (fun s _ ↦ hg s)
    have hnum : g 0 - g t = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hgt hcont.continuousOn
      (fun s _ ↦ hg s)
    have hnum : g t - g 0 = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hgt.ne')
    linarith

/-- Uniqueness of solutions to the decoupled linear closed-loop ODE for player 1: any global
solution `x` equals `closedLoopTraj₁ xStar k (x 0)`. -/
theorem eq_closedLoopTraj₁ {xStar k : ι₁ → ℝ} {x : ℝ → ι₁ → ℝ} {i : ι₁}
    (hx : ∀ s, HasDerivAt (fun r ↦ x r i) (closedLoopVecField₁ xStar k (x s) i) s) (t : ℝ) :
    x t i = closedLoopTraj₁ xStar k (x 0) t i := by
  let g : ℝ → ℝ := fun s ↦ (x s i - xStar i) * Real.exp (k i * s)
  have hdg : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hd1 : HasDerivAt (fun r ↦ x r i - xStar i) (-k i * (x s i - xStar i)) s := by
      simpa [closedLoopVecField₁_apply] using (hx s).sub_const (xStar i)
    have hd2 : HasDerivAt (fun r ↦ Real.exp (k i * r)) (Real.exp (k i * s) * k i) s := by
      simpa using ((hasDerivAt_id s).const_mul (k i)).exp
    refine (hd1.mul hd2).congr_deriv ?_
    ring
  have hconst : g t = g 0 := const_of_hasDerivAt_eq_zero hdg t
  simp only [g, mul_zero, Real.exp_zero, mul_one] at hconst
  have hexp : Real.exp (k i * t) * Real.exp (-k i * t) = 1 := by
    rw [← Real.exp_add]
    have : k i * t + -k i * t = 0 := by ring
    rw [this, Real.exp_zero]
  have hsub : x t i - xStar i = (x 0 i - xStar i) * Real.exp (-k i * t) := by
    calc x t i - xStar i
        = ((x t i - xStar i) * Real.exp (k i * t)) * Real.exp (-k i * t) := by
            rw [mul_assoc, hexp, mul_one]
      _ = (x 0 i - xStar i) * Real.exp (-k i * t) := by rw [hconst]
  rw [closedLoopTraj₁_apply]
  linarith

/-- Uniqueness of solutions to the decoupled linear closed-loop ODE for player 2: any global
solution `y` equals `closedLoopTraj₂ yStar c (y 0)`. -/
theorem eq_closedLoopTraj₂ {yStar c : ι₂ → ℝ} {y : ℝ → ι₂ → ℝ} {j : ι₂}
    (hy : ∀ s, HasDerivAt (fun r ↦ y r j) (closedLoopVecField₂ yStar c (y s) j) s) (t : ℝ) :
    y t j = closedLoopTraj₂ yStar c (y 0) t j := by
  let g : ℝ → ℝ := fun s ↦ (y s j - yStar j) * Real.exp (c j * s)
  have hdg : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hd1 : HasDerivAt (fun r ↦ y r j - yStar j) (-c j * (y s j - yStar j)) s := by
      simpa [closedLoopVecField₂_apply] using (hy s).sub_const (yStar j)
    have hd2 : HasDerivAt (fun r ↦ Real.exp (c j * r)) (Real.exp (c j * s) * c j) s := by
      simpa using ((hasDerivAt_id s).const_mul (c j)).exp
    refine (hd1.mul hd2).congr_deriv ?_
    ring
  have hconst : g t = g 0 := const_of_hasDerivAt_eq_zero hdg t
  simp only [g, mul_zero, Real.exp_zero, mul_one] at hconst
  have hexp : Real.exp (c j * t) * Real.exp (-c j * t) = 1 := by
    rw [← Real.exp_add]
    have : c j * t + -c j * t = 0 := by ring
    rw [this, Real.exp_zero]
  have hsub : y t j - yStar j = (y 0 j - yStar j) * Real.exp (-c j * t) := by
    calc y t j - yStar j
        = ((y t j - yStar j) * Real.exp (c j * t)) * Real.exp (-c j * t) := by
            rw [mul_assoc, hexp, mul_one]
      _ = (y 0 j - yStar j) * Real.exp (-c j * t) := by rw [hconst]
  rw [closedLoopTraj₂_apply]
  linarith

private lemma closedLoopTraj_nonneg_of_nonneg {a b gain t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hgain : 0 ≤ gain) (ht : 0 ≤ t) :
    0 ≤ a + (b - a) * Real.exp (-gain * t) := by
  have he_le : Real.exp (-gain * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hgain) ht)
  have hconv : a + (b - a) * Real.exp (-gain * t) =
      (1 - Real.exp (-gain * t)) * a + Real.exp (-gain * t) * b := by ring
  rw [hconv]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr he_le) ha)
    (mul_nonneg (Real.exp_pos _).le hb)

private lemma closedLoopTraj_pos_of_pos {a b gain t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hgain : 0 ≤ gain) (ht : 0 ≤ t) :
    0 < a + (b - a) * Real.exp (-gain * t) := by
  have he_le : Real.exp (-gain * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hgain) ht)
  have hconv : a + (b - a) * Real.exp (-gain * t) =
      (1 - Real.exp (-gain * t)) * a + Real.exp (-gain * t) * b := by ring
  rw [hconv]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr he_le) ha.le)
    (mul_pos (Real.exp_pos _) hb)

/-- Forward componentwise strict positivity of `closedLoopTraj₁` for nonnegative gains `k i ≥ 0`
and `t ≥ 0` whenever `xStar i > 0` and `x₀ i > 0`. -/
theorem closedLoopTraj₁_pos {xStar k x₀ : ι₁ → ℝ} {i : ι₁} {t : ℝ}
    (hxStar : 0 < xStar i) (hx₀ : 0 < x₀ i) (hk : 0 ≤ k i) (ht : 0 ≤ t) :
    0 < closedLoopTraj₁ xStar k x₀ t i :=
  closedLoopTraj_pos_of_pos hxStar hx₀ hk ht

/-- Forward componentwise strict positivity of `closedLoopTraj₂` for nonnegative gains `c j ≥ 0`
and `t ≥ 0` whenever `yStar j > 0` and `y₀ j > 0`. -/
theorem closedLoopTraj₂_pos {yStar c y₀ : ι₂ → ℝ} {j : ι₂} {t : ℝ}
    (hyStar : 0 < yStar j) (hy₀ : 0 < y₀ j) (hc : 0 ≤ c j) (ht : 0 ≤ t) :
    0 < closedLoopTraj₂ yStar c y₀ t j :=
  closedLoopTraj_pos_of_pos hyStar hy₀ hc ht

/-- Forward invariance of `GameTheory.simplexSet ι₁` under `closedLoopTraj₁` when the gain
vector is uniform (`∀ i, k i = α` with `0 ≤ α`). -/
theorem closedLoopTraj₁_mem_simplexSet [Fintype ι₁] {xStar k x₀ : ι₁ → ℝ} {α t : ℝ}
    (hxStar : xStar ∈ GameTheory.simplexSet ι₁) (hx₀ : x₀ ∈ GameTheory.simplexSet ι₁)
    (hα : 0 ≤ α) (hk : ∀ i, k i = α) (ht : 0 ≤ t) :
    closedLoopTraj₁ xStar k x₀ t ∈ GameTheory.simplexSet ι₁ := by
  rw [GameTheory.mem_simplexSet_iff] at hxStar hx₀ ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [closedLoopTraj₁_apply, hk i]
    exact closedLoopTraj_nonneg_of_nonneg (hxStar.1 i) (hx₀.1 i) hα ht
  · simp only [closedLoopTraj₁_apply, hk, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, hxStar.2, hx₀.2]
    ring

/-- Forward invariance of `GameTheory.simplexSet ι₂` under `closedLoopTraj₂` when the gain
vector is uniform (`∀ j, c j = β` with `0 ≤ β`). -/
theorem closedLoopTraj₂_mem_simplexSet [Fintype ι₂] {yStar c y₀ : ι₂ → ℝ} {β t : ℝ}
    (hyStar : yStar ∈ GameTheory.simplexSet ι₂) (hy₀ : y₀ ∈ GameTheory.simplexSet ι₂)
    (hβ : 0 ≤ β) (hc : ∀ j, c j = β) (ht : 0 ≤ t) :
    closedLoopTraj₂ yStar c y₀ t ∈ GameTheory.simplexSet ι₂ := by
  rw [GameTheory.mem_simplexSet_iff] at hyStar hy₀ ⊢
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [closedLoopTraj₂_apply, hc j]
    exact closedLoopTraj_nonneg_of_nonneg (hyStar.1 j) (hy₀.1 j) hβ ht
  · simp only [closedLoopTraj₂_apply, hc, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, hyStar.2, hy₀.2]
    ring

/-- Explicit `Fin 2` interior simplex witness showing that non-uniform positive feedback gains
can drive `closedLoopTraj₁` strictly outside `GameTheory.simplexSet (Fin 2)` for `t > 0`
(explaining why `closedLoopTraj₁_mem_simplexSet` requires uniform gains). -/
theorem exists_nonuniform_closedLoopTraj₁_not_mem_simplexSet :
    ∃ (xStar k x₀ : Fin 2 → ℝ) (t : ℝ),
      xStar ∈ GameTheory.simplexSet (Fin 2) ∧
      x₀ ∈ GameTheory.simplexSet (Fin 2) ∧
      (∀ i, 0 < xStar i) ∧ (∀ i, 0 < x₀ i) ∧ (∀ i, 0 < k i) ∧ 0 < t ∧
      closedLoopTraj₁ xStar k x₀ t ∉ GameTheory.simplexSet (Fin 2) := by
  refine ⟨![1 / 2, 1 / 2], ![1, 2], ![1 / 4, 3 / 4], 1, ?_, ?_, ?_, ?_, ?_, one_pos, ?_⟩
  · rw [GameTheory.mem_simplexSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
  · rw [GameTheory.mem_simplexSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro hmem
    have hsum := (GameTheory.mem_simplexSet_iff.mp hmem).2
    simp only [Fin.sum_univ_two, closedLoopTraj₁_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at hsum
    have hexp : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
    linarith

end ClosedLoopTrajectory

/-! ### 3. KL Lie Derivative Along Closed-Loop Dynamics and Non-Uniform Gain Limitation -/

section KLLimitation

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Formal Lie derivative of `klLyapunov` along the closed-loop linearized dynamics (Section 6,
first attempt in Proof 2):
`∑_i x_i^* k_i (1 - x_i^* / x_i) + ∑_j y_j^* c_j (1 - y_j^* / y_j)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def klLyapunovLieDerivClosedLoop (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ)
    (k : ι₁ → ℝ) (c : ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (∑ i : ι₁, xStar i * k i * (1 - xStar i / x i)) +
    (∑ j : ι₂, yStar j * c j * (1 - yStar j / y j))

lemma klLyapunovLieDerivClosedLoop_def (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ)
    (k : ι₁ → ℝ) (c : ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    klLyapunovLieDerivClosedLoop xStar yStar k c x y =
      (∑ i : ι₁, xStar i * k i * (1 - xStar i / x i)) +
        (∑ j : ι₂, yStar j * c j * (1 - yStar j / y j)) := rfl

/-- Evaluation of `klLyapunovLieDerivClosedLoop`. -/
@[simp]
theorem klLyapunovLieDerivClosedLoop_apply (xStar : ι₁ → ℝ) (yStar : ι₂ → ℝ)
    (k : ι₁ → ℝ) (c : ι₂ → ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    klLyapunovLieDerivClosedLoop xStar yStar k c x y =
      (∑ i : ι₁, xStar i * k i * (1 - xStar i / x i)) +
        (∑ j : ι₂, yStar j * c j * (1 - yStar j / y j)) := rfl

private lemma hasDerivAt_const_mul_log_const_div {a g : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : HasDerivAt f (-g * (f t - a)) t) (hft : f t ≠ 0) :
    HasDerivAt (fun s ↦ a * Real.log (a / f s)) (a * g * (1 - a / f t)) t := by
  by_cases ha : a = 0
  · subst ha
    simpa using hasDerivAt_const t (0 : ℝ)
  · have hinv : HasDerivAt (fun s ↦ a * (f s)⁻¹) (a * (-(-g * (f t - a)) / f t ^ 2)) t :=
      (hf.inv hft).const_mul a
    have hdiv : HasDerivAt (fun s ↦ a / f s) (a * (-(-g * (f t - a)) / f t ^ 2)) t := by
      simpa only [div_eq_mul_inv] using hinv
    have hlog := (hdiv.log (div_ne_zero ha hft)).const_mul a
    refine hlog.congr_deriv ?_
    field_simp [ha, hft]

/-- Time derivative of `klLyapunov` along any solution of `closedLoopVecField₁` and
`closedLoopVecField₂` away from the coordinate axes (`x t i ≠ 0`, `y t j ≠ 0`). -/
theorem hasDerivAt_klLyapunov_closedLoop {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    {k : ι₁ → ℝ} {c : ι₂ → ℝ} {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s ↦ x s i) (closedLoopVecField₁ xStar k (x t) i) t)
    (hy : ∀ j, HasDerivAt (fun s ↦ y s j) (closedLoopVecField₂ yStar c (y t) j) t)
    (hx_ne : ∀ i, x t i ≠ 0) (hy_ne : ∀ j, y t j ≠ 0) :
    HasDerivAt (fun s ↦ klLyapunov xStar yStar (x s) (y s))
      (klLyapunovLieDerivClosedLoop xStar yStar k c (x t) (y t)) t := by
  have heq : (fun s ↦ klLyapunov xStar yStar (x s) (y s)) =
      fun s ↦ (∑ i : ι₁, xStar i * Real.log (xStar i / x s i)) +
        (∑ j : ι₂, yStar j * Real.log (yStar j / y s j)) := by
    ext s
    simp [klLyapunov_apply, InformationTheory.discreteKLDiv_eq_sum]
  rw [heq, klLyapunovLieDerivClosedLoop_apply]
  refine HasDerivAt.add (HasDerivAt.fun_sum fun i _ ↦ ?_) (HasDerivAt.fun_sum fun j _ ↦ ?_)
  · exact hasDerivAt_const_mul_log_const_div
      (by simpa [closedLoopVecField₁_apply] using hx i) (hx_ne i)
  · exact hasDerivAt_const_mul_log_const_div
      (by simpa [closedLoopVecField₂_apply] using hy j) (hy_ne j)

private lemma one_le_sum_sq_div {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp_sum : ∑ i, p i = 1) (hq_sum : ∑ i, q i = 1) (hq_pos : ∀ i, 0 < q i) :
    1 ≤ ∑ i, p i ^ 2 / q i := by
  have hnonneg : 0 ≤ ∑ i : ι, (p i - q i) ^ 2 / q i :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hq_pos i).le
  have hexpand : ∑ i : ι, (p i - q i) ^ 2 / q i = (∑ i, p i ^ 2 / q i) - 1 := by
    have hterm : ∀ i : ι, (p i - q i) ^ 2 / q i = p i ^ 2 / q i - 2 * p i + q i := fun i ↦ by
      have hqi : q i ≠ 0 := (hq_pos i).ne'
      field_simp [hqi]
      ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hp_sum, hq_sum]
    ring
  linarith

/-- On the interior of the product simplex, `klLyapunovLieDerivClosedLoop` is nonpositive
whenever the feedback gains are uniform (`k i = α ≥ 0`, `c j = β ≥ 0`). -/
theorem klLyapunovLieDerivClosedLoop_nonpos_of_uniform {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    {k : ι₁ → ℝ} {c : ι₂ → ℝ} {x : ι₁ → ℝ} {y : ι₂ → ℝ} {α β : ℝ}
    (hxStar : xStar ∈ GameTheory.simplexSet ι₁) (hyStar : yStar ∈ GameTheory.simplexSet ι₂)
    (hx : x ∈ GameTheory.simplexSet ι₁) (hy : y ∈ GameTheory.simplexSet ι₂)
    (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ j, 0 < y j)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hk : ∀ i, k i = α) (hc : ∀ j, c j = β) :
    klLyapunovLieDerivClosedLoop xStar yStar k c x y ≤ 0 := by
  rw [GameTheory.mem_simplexSet_iff] at hxStar hyStar hx hy
  rw [klLyapunovLieDerivClosedLoop_apply]
  have h1 : ∑ i : ι₁, xStar i * k i * (1 - xStar i / x i) =
      α * (1 - ∑ i : ι₁, xStar i ^ 2 / x i) := by
    have hterm : ∀ i : ι₁, xStar i * k i * (1 - xStar i / x i) =
        α * (xStar i - xStar i ^ 2 / x i) := fun i ↦ by
      rw [hk i]
      ring
    simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hxStar.2]
  have h2 : ∑ j : ι₂, yStar j * c j * (1 - yStar j / y j) =
      β * (1 - ∑ j : ι₂, yStar j ^ 2 / y j) := by
    have hterm : ∀ j : ι₂, yStar j * c j * (1 - yStar j / y j) =
        β * (yStar j - yStar j ^ 2 / y j) := fun j ↦ by
      rw [hc j]
      ring
    simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hyStar.2]
  have hb1 : 1 ≤ ∑ i : ι₁, xStar i ^ 2 / x i := one_le_sum_sq_div hxStar.2 hx.2 hx_pos
  have hb2 : 1 ≤ ∑ j : ι₂, yStar j ^ 2 / y j := one_le_sum_sq_div hyStar.2 hy.2 hy_pos
  rw [h1, h2]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hα (sub_nonpos.mpr hb1))
    (mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.mpr hb2))

/-- Explicit `Fin 2` interior simplex witness showing that with non-uniform positive gains
`k, c > 0`, `klLyapunovLieDerivClosedLoop` can be strictly positive (explaining why Proof 2 in
Section 6 replaces `klLyapunov` with `quadLyapunov`). -/
theorem exists_nonuniform_klLyapunovLieDerivClosedLoop_pos :
    ∃ (xStar yStar x y k c : Fin 2 → ℝ),
      xStar ∈ GameTheory.simplexSet (Fin 2) ∧
      yStar ∈ GameTheory.simplexSet (Fin 2) ∧
      x ∈ GameTheory.simplexSet (Fin 2) ∧
      y ∈ GameTheory.simplexSet (Fin 2) ∧
      (∀ i, 0 < xStar i) ∧ (∀ j, 0 < yStar j) ∧
      (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
      (∀ i, 0 < k i) ∧ (∀ j, 0 < c j) ∧
      0 < klLyapunovLieDerivClosedLoop xStar yStar k c x y := by
  refine ⟨![1 / 2, 1 / 2], ![1 / 2, 1 / 2], ![3 / 4, 1 / 4], ![1 / 2, 1 / 2],
    ![10, 1], ![1, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [GameTheory.mem_simplexSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
  · rw [GameTheory.mem_simplexSet_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
  · rw [GameTheory.mem_simplexSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
  · rw [GameTheory.mem_simplexSet_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
  · intro i; fin_cases i <;> norm_num
  · intro j; fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro j; fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro j; fin_cases j <;> norm_num
  · simp [klLyapunovLieDerivClosedLoop_apply, Fin.sum_univ_two]
    norm_num

end KLLimitation

/-! ### 4. Quadratic Lyapunov Global Exponential Stability and Payoff Convergence -/

section QuadStability

section FintypeQuad

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Time derivative of `quadLyapunov` along any solution of the closed-loop linearized dynamics
`closedLoopVecField₁` and `closedLoopVecField₂` equals `quadLyapunovLieDeriv`. -/
theorem hasDerivAt_quadLyapunov_closedLoop {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    {k : ι₁ → ℝ} {c : ι₂ → ℝ} {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s ↦ x s i) (closedLoopVecField₁ xStar k (x t) i) t)
    (hy : ∀ j, HasDerivAt (fun s ↦ y s j) (closedLoopVecField₂ yStar c (y t) j) t) :
    HasDerivAt (fun s ↦ quadLyapunov xStar yStar (x s) (y s))
      (quadLyapunovLieDeriv xStar yStar k c (x t) (y t)) t := by
  have heq : (fun s ↦ quadLyapunov xStar yStar (x s) (y s)) =
      fun s ↦ (∑ i : ι₁, (1 / 2 : ℝ) * (x s i - xStar i) ^ 2) +
        (∑ j : ι₂, (1 / 2 : ℝ) * (y s j - yStar j) ^ 2) := by
    ext s
    exact quadLyapunov_apply xStar yStar (x s) (y s)
  rw [heq, quadLyapunovLieDeriv_apply, ← Finset.sum_neg_distrib, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine HasDerivAt.add (HasDerivAt.fun_sum fun i _ ↦ ?_) (HasDerivAt.fun_sum fun j _ ↦ ?_)
  · have hd := (((hx i).sub_const (xStar i)).pow 2).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    simp only [closedLoopVecField₁_apply]
    ring
  · have hd := (((hy j).sub_const (yStar j)).pow 2).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    simp only [closedLoopVecField₂_apply]
    ring

/-- Time derivative of `quadLyapunov` along the controlled replicator dynamics (Eqs. (9)–(10))
with feedback-linearizing inputs `flControl₁` and `flControl₂` (Eq. (14)). -/
theorem hasDerivAt_quadLyapunov_controlledReplicator
    {A : Matrix ι₁ ι₂ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ} {k : ι₁ → ℝ} {c : ι₂ → ℝ}
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s ↦ x s i)
      (controlledReplicatorVecField₁ A (x t) (y t) (flControl₁ A xStar k (x t) (y t)) i) t)
    (hy : ∀ j, HasDerivAt (fun s ↦ y s j)
      (controlledReplicatorVecField₂ B (x t) (y t) (flControl₂ B yStar c (x t) (y t)) j) t) :
    HasDerivAt (fun s ↦ quadLyapunov xStar yStar (x s) (y s))
      (quadLyapunovLieDeriv xStar yStar k c (x t) (y t)) t := by
  refine hasDerivAt_quadLyapunov_closedLoop (fun i ↦ ?_) (fun j ↦ ?_)
  · simpa only [controlledReplicatorVecField₁_flControl₁] using hx i
  · simpa only [controlledReplicatorVecField₂_flControl₂] using hy j

/-- Nonpositivity of `quadLyapunovLieDeriv` for nonnegative feedback gains `k i ≥ 0, c j ≥ 0`. -/
theorem quadLyapunovLieDeriv_nonpos {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    {k : ι₁ → ℝ} {c : ι₂ → ℝ} (hk : ∀ i, 0 ≤ k i) (hc : ∀ j, 0 ≤ c j)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    quadLyapunovLieDeriv xStar yStar k c x y ≤ 0 := by
  rw [quadLyapunovLieDeriv_apply]
  have h1 : 0 ≤ ∑ i : ι₁, k i * (x i - xStar i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk i) (sq_nonneg _)
  have h2 : 0 ≤ ∑ j : ι₂, c j * (y j - yStar j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (sq_nonneg _)
  linarith

/-- Strict negative definiteness of `quadLyapunovLieDeriv` for strictly positive gains
`k i > 0, c j > 0` whenever `(x, y) ≠ (xStar, yStar)` (Proof 2). -/
theorem quadLyapunovLieDeriv_lt_zero_of_ne {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    {k : ι₁ → ℝ} {c : ι₂ → ℝ} (hk : ∀ i, 0 < k i) (hc : ∀ j, 0 < c j)
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hne : (x, y) ≠ (xStar, yStar)) :
    quadLyapunovLieDeriv xStar yStar k c x y < 0 := by
  rw [quadLyapunovLieDeriv_apply]
  have h1_nn : 0 ≤ ∑ i : ι₁, k i * (x i - xStar i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk i).le (sq_nonneg _)
  have h2_nn : 0 ≤ ∑ j : ι₂, c j * (y j - yStar j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j).le (sq_nonneg _)
  by_cases hx : x = xStar
  · have hy : y ≠ yStar := fun hy' ↦ hne (Prod.ext hx hy')
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy
    have h2_pos : 0 < ∑ j : ι₂, c j * (y j - yStar j) ^ 2 :=
      Finset.sum_pos' (fun j _ ↦ mul_nonneg (hc j).le (sq_nonneg _))
        ⟨j₀, Finset.mem_univ j₀, mul_pos (hc j₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀))⟩
    linarith
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have h1_pos : 0 < ∑ i : ι₁, k i * (x i - xStar i) ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hk i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hk i₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))⟩
    linarith

/-- Dissipation bound `quadLyapunovLieDeriv ≤ -(2 * α) * quadLyapunov` whenever every gain
satisfies `α ≤ k i` and `α ≤ c j`. -/
theorem quadLyapunovLieDeriv_le_neg_two_mul {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    {k : ι₁ → ℝ} {c : ι₂ → ℝ} {α : ℝ} (hk : ∀ i, α ≤ k i) (hc : ∀ j, α ≤ c j)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    quadLyapunovLieDeriv xStar yStar k c x y ≤ -(2 * α) * quadLyapunov xStar yStar x y := by
  rw [quadLyapunovLieDeriv_apply, quadLyapunov_apply]
  have h1 : ∑ i : ι₁, α * (x i - xStar i) ^ 2 ≤ ∑ i : ι₁, k i * (x i - xStar i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hk i) (sq_nonneg _)
  have h2 : ∑ j : ι₂, α * (y j - yStar j) ^ 2 ≤ ∑ j : ι₂, c j * (y j - yStar j) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
  have hlin : -(2 * α) * ((∑ i : ι₁, (1 / 2 : ℝ) * (x i - xStar i) ^ 2) +
      (∑ j : ι₂, (1 / 2 : ℝ) * (y j - yStar j) ^ 2)) =
      -(∑ i : ι₁, α * (x i - xStar i) ^ 2) - (∑ j : ι₂, α * (y j - yStar j) ^ 2) := by
    simp only [← Finset.mul_sum]
    ring
  rw [hlin]
  linarith

/-- Global exponential decay of `quadLyapunov` along any solution of the closed-loop linearized
dynamics for `t ≥ 0` when all gains satisfy `k i ≥ α` and `c j ≥ α`. -/
theorem quadLyapunov_exp_decay_closedLoop {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    {k : ι₁ → ℝ} {c : ι₂ → ℝ} {α : ℝ} (hk : ∀ i, α ≤ k i) (hc : ∀ j, α ≤ c j)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hx : ∀ s ≥ 0, ∀ i, HasDerivAt (fun r ↦ x r i) (closedLoopVecField₁ xStar k (x s) i) s)
    (hy : ∀ s ≥ 0, ∀ j, HasDerivAt (fun r ↦ y r j) (closedLoopVecField₂ yStar c (y s) j) s)
    {t : ℝ} (ht : 0 ≤ t) :
    quadLyapunov xStar yStar (x t) (y t) ≤
      quadLyapunov xStar yStar (x 0) (y 0) * Real.exp (-(2 * α) * t) := by
  have hd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun r ↦ quadLyapunov xStar yStar (x r) (y r))
        (quadLyapunovLieDeriv xStar yStar k c (x s) (y s)) s :=
    fun s hs ↦ hasDerivAt_quadLyapunov_closedLoop (hx s hs) (hy s hs)
  have hcont : ContinuousOn (fun r ↦ quadLyapunov xStar yStar (x r) (y r)) (Set.Ici 0) :=
    fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := fun r ↦ quadLyapunov xStar yStar (x r) (y r))
    (V' := fun r ↦ quadLyapunovLieDeriv xStar yStar k c (x r) (y r))
    (a := 0) (lam := 2 * α) hcont
    (fun s hs ↦ (hd s hs).hasDerivWithinAt)
    (fun s _ ↦ quadLyapunovLieDeriv_le_neg_two_mul hk hc (x s) (y s)) ht
  simpa only [sub_zero] using hcomp

/-- Convergence of excess payoffs `bimatrixPayoffDiff₁` and `bimatrixPayoffDiff₂` to `0`
whenever `(x(t), y(t))` converges to an interior equilibrium `(xStar, yStar)` (Section 6). -/
theorem tendsto_bimatrixPayoffDiff_zero_of_closedLoop {A : Matrix ι₁ ι₂ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ} (heq : IsInteriorEquilibrium A B xStar yStar)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hx : Tendsto x atTop (nhds xStar)) (hy : Tendsto y atTop (nhds yStar)) :
    (∀ i : ι₁, Tendsto (fun t ↦ bimatrixPayoffDiff₁ A (x t) (y t) i) atTop (nhds 0)) ∧
      (∀ j : ι₂, Tendsto (fun t ↦ bimatrixPayoffDiff₂ B (x t) (y t) j) atTop (nhds 0)) := by
  have hxy : Tendsto (fun t ↦ (x t, y t)) atTop (nhds (xStar, yStar)) := hx.prodMk_nhds hy
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hcont : Continuous (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ bimatrixPayoffDiff₁ A p.1 p.2 i) := by
      simp only [bimatrixPayoffDiff₁_apply, Matrix.mulVec, dotProduct]
      fun_prop
    have h0 : bimatrixPayoffDiff₁ A xStar yStar i = 0 := by
      rw [bimatrixPayoffDiff₁_apply, heq.2.2.2.2.1 i, sub_self]
    simpa only [Function.comp_def, h0] using (hcont.tendsto (xStar, yStar)).comp hxy
  · have hcont : Continuous (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ bimatrixPayoffDiff₂ B p.1 p.2 j) := by
      simp only [bimatrixPayoffDiff₂_apply, Matrix.mulVec, dotProduct]
      fun_prop
    have h0 : bimatrixPayoffDiff₂ B xStar yStar j = 0 := by
      rw [bimatrixPayoffDiff₂_apply, heq.2.2.2.2.2 j, sub_self]
    simpa only [Function.comp_def, h0] using (hcont.tendsto (xStar, yStar)).comp hxy

end FintypeQuad

/-- Global asymptotic convergence `(x(t), y(t)) → (x^*, y^*)` as `t → +∞` along any closed-loop
trajectory whenever all gains are bounded below by `α > 0` (Section 6, Proof 2). -/
theorem tendsto_equilibrium_of_closedLoop {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ}
    {k : ι₁ → ℝ} {c : ι₂ → ℝ} {α : ℝ} (hα : 0 < α)
    (hk : ∀ i, α ≤ k i) (hc : ∀ j, α ≤ c j)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hx : ∀ s ≥ 0, ∀ i, HasDerivAt (fun r ↦ x r i) (closedLoopVecField₁ xStar k (x s) i) s)
    (hy : ∀ s ≥ 0, ∀ j, HasDerivAt (fun r ↦ y r j) (closedLoopVecField₂ yStar c (y s) j) s) :
    Tendsto x atTop (nhds xStar) ∧ Tendsto y atTop (nhds yStar) := by
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  let V : ℝ → ℝ := fun t ↦ quadLyapunov xStar yStar (x t) (y t)
  have hV_tendsto : Tendsto V atTop (nhds 0) := by
    have hupper : Tendsto (fun t ↦ V 0 * Real.exp (-(2 * α) * t)) atTop (nhds 0) := by
      have hlin : Tendsto (fun t ↦ -(2 * α) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun t ↦ quadLyapunov_nonneg xStar yStar (x t) (y t)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact quadLyapunov_exp_decay_closedLoop hk hc hx hy ht
  rw [tendsto_pi_nhds, tendsto_pi_nhds]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hsq_tendsto : Tendsto (fun t ↦ (x t i - xStar i) ^ 2) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hV_tendsto.const_mul (2 : ℝ))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun t ↦ ?_)
      have hterm : (1 / 2 : ℝ) * (x t i - xStar i) ^ 2 ≤ V t := by
        dsimp [V]
        exact le_add_of_le_of_nonneg
          (Finset.single_le_sum (f := fun i' ↦ (1 / 2 : ℝ) * (x t i' - xStar i') ^ 2)
            (fun i' _ ↦ by positivity) (Finset.mem_univ i))
          (Finset.sum_nonneg fun j' _ ↦ by positivity)
      linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hsq_tendsto.sqrt)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  · have hsq_tendsto : Tendsto (fun t ↦ (y t j - yStar j) ^ 2) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hV_tendsto.const_mul (2 : ℝ))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun t ↦ ?_)
      have hterm : (1 / 2 : ℝ) * (y t j - yStar j) ^ 2 ≤ V t := by
        dsimp [V]
        exact le_add_of_nonneg_of_le
          (Finset.sum_nonneg fun i' _ ↦ by positivity)
          (Finset.single_le_sum (f := fun j' ↦ (1 / 2 : ℝ) * (y t j' - yStar j') ^ 2)
            (fun j' _ ↦ by positivity) (Finset.mem_univ j))
      linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hsq_tendsto.sqrt)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]

/-- End-to-end excess-payoff convergence to zero along any closed-loop feedback-linearized
trajectory with uniformly positive gains `k i ≥ α > 0, c j ≥ α > 0` around an interior
equilibrium `(xStar, yStar)`. -/
theorem tendsto_bimatrixPayoffDiff_zero_of_closedLoop_ode {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {A : Matrix ι₁ ι₂ ℝ} {B : Matrix ι₂ ι₁ ℝ}
    {xStar : ι₁ → ℝ} {yStar : ι₂ → ℝ} (heq : IsInteriorEquilibrium A B xStar yStar)
    {k : ι₁ → ℝ} {c : ι₂ → ℝ} {α : ℝ} (hα : 0 < α)
    (hk : ∀ i, α ≤ k i) (hc : ∀ j, α ≤ c j)
    {x : ℝ → ι₁ → ℝ} {y : ℝ → ι₂ → ℝ}
    (hx : ∀ s ≥ 0, ∀ i, HasDerivAt (fun r ↦ x r i) (closedLoopVecField₁ xStar k (x s) i) s)
    (hy : ∀ s ≥ 0, ∀ j, HasDerivAt (fun r ↦ y r j) (closedLoopVecField₂ yStar c (y s) j) s) :
    (∀ i : ι₁, Tendsto (fun t ↦ bimatrixPayoffDiff₁ A (x t) (y t) i) atTop (nhds 0)) ∧
      (∀ j : ι₂, Tendsto (fun t ↦ bimatrixPayoffDiff₂ B (x t) (y t) j) atTop (nhds 0)) :=
  have ⟨hx_lim, hy_lim⟩ := tendsto_equilibrium_of_closedLoop hα hk hc hx hy
  tendsto_bimatrixPayoffDiff_zero_of_closedLoop heq hx_lim hy_lim

end QuadStability

end

end Papers.arxiv_2508_12583
