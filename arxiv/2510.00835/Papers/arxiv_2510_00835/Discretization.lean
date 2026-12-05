module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, C. Yalçın Kaya,
   "Probability Density Estimation via Optimal Control", arXiv:2510.00835 (v1),
   https://arxiv.org/abs/2510.00835. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Papers.arxiv_2510_00835.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Discretization and Quadrature Error Analysis for Density Estimation

First-order reformulation of the optimality two-point boundary-value problem with interior jumps,
stage-wise adaptive mesh partitioning, Euler and trapezoidal discretizations, discrete
normalization multiplier identities, local truncation error bounds, and closed-form solution
witnesses, based on Section 5.1 (and normal reference prior in Section 1.1) of
Markus Hegland and C. Yalçın Kaya, *Probability Density Estimation via Optimal Control*
(`arXiv:2510.00835v1`, `densities.tex`).

## Main declarations

- **First-order ODE**: `rhsF`, `IsFirstOrderTPBVPSolution`,
  `gamma_eq_of_isFirstOrderTPBVPSolution`.
- **Adaptive grid**: `stageSteps`, `stageStepSize`, `stageStepSize_pos`, `stageStepSize_le`,
  `sum_stageStepSize_eq_stageDuration`, `DiscretizationGrid`, `DiscretizationGrid.stepSize`,
  `DiscretizationGrid.stepSize_pos`, `DiscretizationGrid.stepSize_le`,
  `DiscretizationGrid.sum_stepSize_eq_one`, `DiscretizationGrid.sampleIndexSet`,
  `DiscretizationGrid.card_sampleIndexSet`, `stageOffset`, `DiscretizationGrid.ofSampleGrid`.
- **Euler scheme & LTE**: `IsEulerSolution`, `eulerResidual`,
  `eulerResidual_eq_zero_iff_isEulerSolution`, `gamma_eq_of_isEulerSolution`, `tpbvpGridY3`,
  `abs_integral_sub_eulerRule_le`, `euler_localTruncationError_le`,
  `euler_dividedLocalTruncationError_le`.
- **Trapezoidal scheme & LTE**: `IsTrapezoidalSolution`, `trapezoidalResidual`,
  `trapezoidalResidual_eq_zero_iff_isTrapezoidalSolution`, `gamma_eq_of_isTrapezoidalSolution`,
  `abs_integral_sub_trapezoidalRule_le_of_within`, `trapezoidal_localTruncationError_le`,
  `trapezoidal_dividedLocalTruncationError_le`.
- **Witnesses**: `normalReference`, `midpointHalfGrid`, `isFirstOrderTPBVPSolution_zero`,
  `isEulerSolution_midpointHalf`, `isTrapezoidalSolution_midpointHalf`.

## Source correspondence

- `densities.tex` (Section 5.1, lines 464–548, plus the `3L + 4`
  system dimension at line 554; line 162): `\label{tpbvp1a}`–`\label{tpbvp3a}`,
  lines 478–509 (`\label{partition}`–`\label{stepsize}`), Euler `\label{Euler1}`–`\label{Euler2}`,
  trapezoidal `\label{trap1}`–`\label{trap2}`, and Section 1.1 normal log-prior (line 162).

## Formalization notes

Formalization notes on `densities.tex` (`arXiv:2510.00835v1`):
- Line 487 writes `t_i - h_{m_i-1}^i` for the final step size of stage `i` when `m_i > 1`; the
  intended positive remainder summing to `τ_i = t_i - t_{i-1}` is `τ_i - (m_i - 1) * h` (also
  covering `m_i = 1`), formalized in `stageStepSize`.
- Line 494 omits `t_{n,0}` in the final stage block of `π`, line 508 writes `k = 0, ..., L` for
  `h_k := s_{k+1} - s_k` (`k < L`), and lines 528, 545 write `i = 1, 2` instead of `i = 1, 2, 3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00835

open MeasureTheory Set
open scoped BigOperators Interval

/-! ### 1. First-Order ODE System -/

/-- Right-hand side `f(y₂, t) = β² (y₂ - w(t)) + γ exp(y₂)` of the third first-order ODE. -/
@[expose] def rhsF (β γ : ℝ) (w : ℝ → ℝ) (y₂ t : ℝ) : ℝ :=
  β ^ 2 * (y₂ - w t) + γ * Real.exp y₂

theorem rhsF_def (β γ : ℝ) (w : ℝ → ℝ) (y₂ t : ℝ) :
    rhsF β γ w y₂ t = β ^ 2 * (y₂ - w t) + γ * Real.exp y₂ := rfl

@[simp, grind =] theorem rhsF_beta_zero (γ : ℝ) (w : ℝ → ℝ) (y₂ t : ℝ) :
    rhsF 0 γ w y₂ t = γ * Real.exp y₂ := by simp [rhsF_def]

@[simp, grind =] theorem rhsF_gamma_zero (β : ℝ) (w : ℝ → ℝ) (y₂ t : ℝ) :
    rhsF β 0 w y₂ t = β ^ 2 * (y₂ - w t) := by simp [rhsF_def]

/-- Continuity of `t ↦ rhsF β γ w (y₂ t) t` on `s` when `y₂` and `w` are continuous on `s`. -/
theorem continuousOn_rhsF {β γ : ℝ} {w y₂ : ℝ → ℝ} {s : Set ℝ}
    (hy₂ : ContinuousOn y₂ s) (hw : ContinuousOn w s) :
    ContinuousOn (fun t ↦ rhsF β γ w (y₂ t) t) s := by
  have hfun : (fun t ↦ rhsF β γ w (y₂ t) t) =
      fun t ↦ β ^ 2 * (y₂ t - w t) + γ * Real.exp (y₂ t) := funext fun t ↦ rhsF_def β γ w (y₂ t) t
  rw [hfun]; exact ((hy₂.sub hw).const_mul (β ^ 2)).add
    ((Real.continuous_exp.comp_continuousOn hy₂).const_mul γ)

/-- Solution predicate for the first-order multi-stage TPBVP `(16a)–(16c)` with interior jumps
`y₃(t_j⁺) = y₃(t_j⁻) - 1 / α`. -/
@[expose] def IsFirstOrderTPBVPSolution {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (y₁ y₂ : ℝ → ℝ) (y₃Stage : Fin (n + 1) → ℝ → ℝ) (γ : ℝ) : Prop :=
  ContinuousOn y₁ (Set.Icc 0 1) ∧ ContinuousOn y₂ (Set.Icc 0 1) ∧
  (∀ i : Fin (n + 1), ContinuousOn (y₃Stage i) (Set.Icc (g.pts i.castSucc) (g.pts i.succ))) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y₁ (Real.exp (y₂ t)) (Set.Icc 0 1) t) ∧
  y₁ 0 = 0 ∧ y₁ 1 = 1 ∧
  (∀ i : Fin (n + 1), ∀ t ∈ Set.Icc (g.pts i.castSucc) (g.pts i.succ),
    HasDerivWithinAt y₂ (y₃Stage i t) (Set.Icc (g.pts i.castSucc) (g.pts i.succ)) t) ∧
  (∀ i : Fin (n + 1), ∀ t ∈ Set.Icc (g.pts i.castSucc) (g.pts i.succ),
    HasDerivWithinAt (y₃Stage i) (rhsF β γ w (y₂ t) t)
      (Set.Icc (g.pts i.castSucc) (g.pts i.succ)) t) ∧
  y₃Stage 0 0 = 0 ∧ y₃Stage (Fin.last n) 1 = 0 ∧
  ∀ j : Fin n, y₃Stage j.succ (g.samplePt j) = y₃Stage j.castSucc (g.samplePt j) - 1 / α

theorem isFirstOrderTPBVPSolution_def {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (y₁ y₂ : ℝ → ℝ) (y₃Stage : Fin (n + 1) → ℝ → ℝ) (γ : ℝ) :
    IsFirstOrderTPBVPSolution g α β w y₁ y₂ y₃Stage γ ↔
      ContinuousOn y₁ (Set.Icc 0 1) ∧ ContinuousOn y₂ (Set.Icc 0 1) ∧
      (∀ i : Fin (n + 1), ContinuousOn (y₃Stage i) (Set.Icc (g.pts i.castSucc) (g.pts i.succ))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y₁ (Real.exp (y₂ t)) (Set.Icc 0 1) t) ∧
      y₁ 0 = 0 ∧ y₁ 1 = 1 ∧
      (∀ i : Fin (n + 1), ∀ t ∈ Set.Icc (g.pts i.castSucc) (g.pts i.succ),
        HasDerivWithinAt y₂ (y₃Stage i t) (Set.Icc (g.pts i.castSucc) (g.pts i.succ)) t) ∧
      (∀ i : Fin (n + 1), ∀ t ∈ Set.Icc (g.pts i.castSucc) (g.pts i.succ),
        HasDerivWithinAt (y₃Stage i) (rhsF β γ w (y₂ t) t)
          (Set.Icc (g.pts i.castSucc) (g.pts i.succ)) t) ∧
      y₃Stage 0 0 = 0 ∧ y₃Stage (Fin.last n) 1 = 0 ∧
      ∀ j : Fin n, y₃Stage j.succ (g.samplePt j) = y₃Stage j.castSucc (g.samplePt j) - 1 / α :=
  Iff.rfl

private lemma stage_Icc_subset_unit {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1)) :
    Set.Icc (g.pts i.castSucc) (g.pts i.succ) ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc (g.pts_mem_Icc i.castSucc).1 (g.pts_mem_Icc i.succ).2

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hint : IntervalIntegrable f' volume a b) : ∫ x in a..b, f' x = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun x hx ↦ (hf x (Set.mem_Icc_of_Ioo hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) hint

/-- Exact formula for `γ` along any solution of `(16a)–(16c)`:
`γ = n / α - β² ∫₀¹ (y₂(t) - w(t)) dt`. -/
theorem gamma_eq_of_isFirstOrderTPBVPSolution {n : ℕ} {g : SampleGrid n} {α β γ : ℝ}
    {w y₁ y₂ : ℝ → ℝ} {y₃Stage : Fin (n + 1) → ℝ → ℝ}
    (hsol : IsFirstOrderTPBVPSolution g α β w y₁ y₂ y₃Stage γ)
    (hw : ContinuousOn w (Set.Icc 0 1)) :
    γ = (n : ℝ) / α - β ^ 2 * ∫ t in (0 : ℝ)..1, (y₂ t - w t) := by
  rcases hsol with ⟨hy₁_cont, hy₂_cont, hy₃_cont, hy₁_deriv, hy₁0, hy₁1, _, hy₃_deriv, hy₃0, hy₃1,
    hjump⟩
  have hint_exp : IntervalIntegrable (fun t ↦ Real.exp (y₂ t)) volume 0 1 :=
    (Real.continuous_exp.comp_continuousOn hy₂_cont).intervalIntegrable_of_Icc zero_le_one
  have hint_sub : IntervalIntegrable (fun t ↦ y₂ t - w t) volume 0 1 :=
    (hy₂_cont.sub hw).intervalIntegrable_of_Icc zero_le_one
  have hint_rhs : IntervalIntegrable (fun t ↦ rhsF β γ w (y₂ t) t) volume 0 1 :=
    (@continuousOn_rhsF β γ w y₂ _ hy₂_cont hw).intervalIntegrable_of_Icc zero_le_one
  have hint_exp_one : ∫ t in (0 : ℝ)..1, Real.exp (y₂ t) = 1 := by
    rw [integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hy₁_cont hy₁_deriv hint_exp,
      hy₁1, hy₁0, sub_zero]
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, rhsF β γ w (y₂ s) s
  have hsum_int :
      ∑ i : Fin (n + 1), ∫ t in g.pts i.castSucc..g.pts i.succ, rhsF β γ w (y₂ t) t =
        ∫ t in (0 : ℝ)..1, rhsF β γ w (y₂ t) t := by
    have hstage_eq : ∀ i : Fin (n + 1),
        (∫ t in g.pts i.castSucc..g.pts i.succ, rhsF β γ w (y₂ t) t) =
          F (g.pts i.succ) - F (g.pts i.castSucc) := fun i ↦ by
      have h1 : IntervalIntegrable (fun t ↦ rhsF β γ w (y₂ t) t) volume 0 (g.pts i.castSucc) :=
        hint_rhs.mono_set (by
          rw [Set.uIcc_of_le zero_le_one]
          exact Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr zero_le_one) (g.pts_mem_Icc i.castSucc))
      have h2 : IntervalIntegrable (fun t ↦ rhsF β γ w (y₂ t) t) volume
          (g.pts i.castSucc) (g.pts i.succ) :=
        hint_rhs.mono_set (by
          rw [Set.uIcc_of_le (g.strictMono i.castSucc_lt_succ).le, Set.uIcc_of_le zero_le_one]
          exact stage_Icc_subset_unit g i)
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    rw [Finset.sum_congr rfl (fun i _ ↦ hstage_eq i),
      Order.sum_sub_apply_of_endpoints F g.pts_zero_eq g.pts_last_eq]
    simp [F]
  have hsum_stage :
      ∑ i : Fin (n + 1), ∫ t in g.pts i.castSucc..g.pts i.succ, rhsF β γ w (y₂ t) t =
        ∑ i : Fin (n + 1), (y₃Stage i (g.pts i.succ) - y₃Stage i (g.pts i.castSucc)) :=
    Finset.sum_congr rfl fun i _ ↦ integral_eq_sub_of_hasDerivWithinAt_Icc
      (g.strictMono i.castSucc_lt_succ).le (hy₃_cont i) (hy₃_deriv i) (hint_rhs.mono_set (by
        rw [Set.uIcc_of_le (g.strictMono i.castSucc_lt_succ).le, Set.uIcc_of_le zero_le_one]
        exact stage_Icc_subset_unit g i))
  have hsum_rhs :
      ∑ i : Fin (n + 1), (y₃Stage i (g.pts i.succ) - y₃Stage i (g.pts i.castSucc)) =
        (n : ℝ) / α := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.succ_last n,
      g.pts_last_eq, hy₃1, Fin.castSucc_zero, g.pts_zero_eq, hy₃0, add_zero, zero_add,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin n, y₃Stage j.castSucc (g.pts j.castSucc.succ) -
        y₃Stage j.succ (g.pts j.succ.castSucc) = 1 / α := fun j ↦ by
      rw [← g.samplePt_eq_pts_castSucc_succ j, ← SampleGrid.samplePt_def g j, hjump j]; ring
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsplit : ∫ t in (0 : ℝ)..1, rhsF β γ w (y₂ t) t =
      β ^ 2 * (∫ t in (0 : ℝ)..1, (y₂ t - w t)) + γ * ∫ t in (0 : ℝ)..1, Real.exp (y₂ t) := by
    have hfun : (fun t ↦ rhsF β γ w (y₂ t) t) =
        fun t ↦ β ^ 2 * (y₂ t - w t) + γ * Real.exp (y₂ t) := funext fun t ↦ rhsF_def β γ w (y₂ t) t
    rw [hfun, intervalIntegral.integral_add (hint_sub.const_mul (β ^ 2)) (hint_exp.const_mul γ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have heq : ∫ t in (0 : ℝ)..1, rhsF β γ w (y₂ t) t = (n : ℝ) / α := by
    rw [← hsum_int, hsum_stage, hsum_rhs]
  rw [hsplit, hint_exp_one, mul_one] at heq; linarith

/-! ### 2. Stage-Wise Partitioning and Global Discretization Grid -/

/-- Number of subintervals `m_i = ⌈τ_i / h⌉` in stage `i` for nominal step size `h`. -/
@[expose] def stageSteps {n : ℕ} (g : SampleGrid n) (h : ℝ) (i : Fin (n + 1)) : ℕ :=
  Nat.ceil (g.stageDuration i / h)

theorem stageSteps_def {n : ℕ} (g : SampleGrid n) (h : ℝ) (i : Fin (n + 1)) :
    stageSteps g h i = Nat.ceil (g.stageDuration i / h) := rfl

/-- When `0 < h`, every stage has strictly positive step count `0 < m_i`. -/
theorem stageSteps_pos {n : ℕ} (g : SampleGrid n) {h : ℝ} (hh : 0 < h) (i : Fin (n + 1)) :
    0 < stageSteps g h i := by
  rw [stageSteps_def, Nat.ceil_pos]; exact div_pos (g.stageDuration_pos i) hh

/-- When `0 < h`, every stage step count `m_i` is nonzero. -/
theorem stageSteps_ne_zero {n : ℕ} (g : SampleGrid n) {h : ℝ} (hh : 0 < h) (i : Fin (n + 1)) :
    stageSteps g h i ≠ 0 := (stageSteps_pos g hh i).ne'

/-- Repaired stage-wise step size `h_j^i`: `h` for `j < m_i - 1` and `τ_i - (m_i - 1) * h` on
`j = m_i - 1`. -/
@[expose] def stageStepSize {n : ℕ} (g : SampleGrid n) (h : ℝ) (i : Fin (n + 1))
    (j : Fin (stageSteps g h i)) : ℝ :=
  if j.val + 1 < stageSteps g h i then h
  else g.stageDuration i - ((stageSteps g h i - 1 : ℕ) : ℝ) * h

theorem stageStepSize_def {n : ℕ} (g : SampleGrid n) (h : ℝ) (i : Fin (n + 1))
    (j : Fin (stageSteps g h i)) :
    stageStepSize g h i j = if j.val + 1 < stageSteps g h i then h
      else g.stageDuration i - ((stageSteps g h i - 1 : ℕ) : ℝ) * h := rfl

/-- When `0 < h`, every stage-wise step size is strictly positive. -/
theorem stageStepSize_pos {n : ℕ} (g : SampleGrid n) {h : ℝ} (hh : 0 < h) (i : Fin (n + 1))
    (j : Fin (stageSteps g h i)) : 0 < stageStepSize g h i j := by
  rw [stageStepSize_def]; split_ifs
  · exact hh
  · have hlt : stageSteps g h i - 1 < stageSteps g h i :=
      Nat.sub_lt (stageSteps_pos g hh i) Nat.one_pos
    rw [stageSteps_def, Nat.lt_ceil] at hlt; exact sub_pos.mpr ((lt_div_iff₀ hh).mp hlt)

/-- When `0 < h`, every stage-wise step size is at most `h`. -/
theorem stageStepSize_le {n : ℕ} (g : SampleGrid n) {h : ℝ} (hh : 0 < h) (i : Fin (n + 1))
    (j : Fin (stageSteps g h i)) : stageStepSize g h i j ≤ h := by
  rw [stageStepSize_def]; split_ifs
  · exact le_rfl
  · have hle : g.stageDuration i ≤ (stageSteps g h i : ℝ) * h := by
      rw [stageSteps_def]; exact (div_le_iff₀ hh).mp (Nat.le_ceil _)
    have hsucc : stageSteps g h i = (stageSteps g h i - 1) + 1 :=
      (Nat.sub_add_cancel (stageSteps_pos g hh i)).symm
    rw [hsucc, Nat.cast_add, Nat.cast_one] at hle; linarith

/-- The stage-wise step sizes in stage `i` sum to the stage duration `τ_i`. -/
theorem sum_stageStepSize_eq_stageDuration {n : ℕ} (g : SampleGrid n) {h : ℝ} (hh : 0 < h)
    (i : Fin (n + 1)) :
    ∑ j : Fin (stageSteps g h i), stageStepSize g h i j = g.stageDuration i := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (stageSteps_ne_zero g hh i)
  let f : Fin (k + 1) → ℝ := fun j ↦ stageStepSize g h i ⟨j.val, hk ▸ j.isLt⟩
  rw [Fintype.sum_equiv (finCongr hk) _ f (fun _ ↦ by simp [f]), Fin.sum_univ_castSucc]
  have hfront : ∀ j : Fin k, f j.castSucc = h := fun j ↦ by
    dsimp only [f]; rw [stageStepSize_def]; dsimp only
    split_ifs with hlt <;> [rfl; exact (hlt (by rw [hk, Fin.val_castSucc]; omega)).elim]
  have hlast : f (Fin.last k) = g.stageDuration i - (k : ℝ) * h := by
    dsimp only [f]; rw [stageStepSize_def]; dsimp only
    split_ifs with hlt
    · exfalso; rw [hk, Fin.val_last] at hlt; omega
    · rw [show stageSteps g h i - 1 = k by rw [hk]; omega]
  simp only [hfront, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A global discretization grid on `[0, 1]` refining `g : SampleGrid n` with step sizes `≤ h`. -/
structure DiscretizationGrid {n : ℕ} (g : SampleGrid n) (h : ℝ) where
  /-- Total number `L` of discretization subintervals on `[0, 1]`. -/
  numIntervals : ℕ
  /-- Strictly increasing global grid nodes `0 = s₀ < s₁ < ⋯ < s_L = 1`. -/
  nodes : Fin (numIntervals + 1) → ℝ
  /-- The nodes form a strict interval subdivision of `[0, 1]`. -/
  isStrictIntervalSubdivision : Order.IsStrictIntervalSubdivision nodes 0 1
  /-- Each mesh step `s_{k+1} - s_k` does not exceed the nominal step size `h`. -/
  nodes_sub_le : ∀ k : Fin numIntervals, nodes k.succ - nodes k.castSucc ≤ h
  /-- Indices `sampleIndex j` locating each interior sample point `t_{j+1}` in `nodes`. -/
  sampleIndex : Fin n → Fin numIntervals
  /-- Sample indices are strictly increasing. -/
  strictMono_sampleIndex : StrictMono sampleIndex
  /-- Each sample index matches the corresponding interior sample point of `g`. -/
  nodes_sampleIndex : ∀ j : Fin n, nodes (sampleIndex j).castSucc = g.samplePt j

namespace DiscretizationGrid

variable {n : ℕ} {g : SampleGrid n} {h : ℝ}

/-- Step size `h_k = s_{k+1} - s_k` on the `k`-th subinterval of a discretization grid. -/
@[expose] def stepSize (grid : DiscretizationGrid g h) (k : Fin grid.numIntervals) : ℝ :=
  grid.nodes k.succ - grid.nodes k.castSucc

theorem stepSize_def (grid : DiscretizationGrid g h) (k : Fin grid.numIntervals) :
    grid.stepSize k = grid.nodes k.succ - grid.nodes k.castSucc := rfl

/-- Grid nodes are strictly increasing. -/
theorem strictMono_nodes (grid : DiscretizationGrid g h) : StrictMono grid.nodes :=
  grid.isStrictIntervalSubdivision.strictMono

@[simp, grind =] theorem nodes_zero (grid : DiscretizationGrid g h) : grid.nodes 0 = 0 :=
  grid.isStrictIntervalSubdivision.isIntervalSubdivision.apply_zero

@[simp, grind =] theorem nodes_last (grid : DiscretizationGrid g h) :
    grid.nodes (Fin.last grid.numIntervals) = 1 :=
  grid.isStrictIntervalSubdivision.isIntervalSubdivision.apply_last

/-- Every node of a discretization grid lies in `[0, 1]`. -/
theorem nodes_mem_Icc (grid : DiscretizationGrid g h) (m : Fin (grid.numIntervals + 1)) :
    grid.nodes m ∈ Set.Icc (0 : ℝ) 1 :=
  grid.isStrictIntervalSubdivision.isIntervalSubdivision.mem_Icc m

/-- Every discretization grid on `[0, 1]` has at least one subinterval (`0 < L`). -/
theorem numIntervals_pos (grid : DiscretizationGrid g h) : 0 < grid.numIntervals :=
  grid.isStrictIntervalSubdivision.isIntervalSubdivision.pos_of_lt zero_lt_one

/-- Every step size `h_k` is strictly positive. -/
theorem stepSize_pos (grid : DiscretizationGrid g h) (k : Fin grid.numIntervals) :
    0 < grid.stepSize k := by
  rw [stepSize_def]; exact sub_pos.mpr (grid.isStrictIntervalSubdivision.apply_castSucc_lt_succ k)

/-- Every step size `h_k` is bounded above by the nominal step size `h`. -/
theorem stepSize_le (grid : DiscretizationGrid g h) (k : Fin grid.numIntervals) :
    grid.stepSize k ≤ h := grid.nodes_sub_le k

/-- The step sizes of a discretization grid sum to `1`. -/
@[simp, grind =] theorem sum_stepSize_eq_one (grid : DiscretizationGrid g h) :
    ∑ k : Fin grid.numIntervals, grid.stepSize k = 1 := by
  simpa only [stepSize_def, id_eq, sub_zero] using
    Order.sum_sub_apply_of_endpoints (id : ℝ → ℝ) grid.nodes_zero grid.nodes_last

/-- Every interior sample index is strictly positive (`0 < sampleIndex j`). -/
theorem sampleIndex_pos (grid : DiscretizationGrid g h) (j : Fin n) :
    0 < (grid.sampleIndex j).val := by
  have hlt : grid.nodes 0 < grid.nodes (grid.sampleIndex j).castSucc := by
    rw [grid.nodes_zero, grid.nodes_sampleIndex j]; exact (g.samplePt_mem_Ioo j).1
  simpa [Fin.lt_def] using grid.strictMono_nodes.lt_iff_lt.mp hlt

private lemma strictMono_fin_succ_offset {m M : ℕ} {f : Fin (m + 1) → Fin M} (hf : StrictMono f)
    (i : Fin (m + 1)) : i.val + (f 0).val ≤ (f i).val := by
  induction i using Fin.induction with
  | zero => simp
  | succ k ih =>
    have := Fin.lt_def.mp (hf k.castSucc_lt_succ)
    simp only [Fin.val_succ, Fin.val_castSucc] at *; omega

/-- Any discretization grid refining `SampleGrid n` has at least `n + 1` subintervals. -/
theorem add_one_le_numIntervals (grid : DiscretizationGrid g h) : n + 1 ≤ grid.numIntervals := by
  cases n with
  | zero => exact grid.numIntervals_pos
  | succ m =>
    have hpos := grid.sampleIndex_pos 0
    have hoff := strictMono_fin_succ_offset grid.strictMono_sampleIndex (Fin.last m)
    have hlt := (grid.sampleIndex (Fin.last m)).isLt
    rw [Fin.val_last] at hoff; omega

/-- The set `T` of subinterval indices whose left endpoint is an interior sample point `t_{j+1}`. -/
@[expose] def sampleIndexSet (grid : DiscretizationGrid g h) : Finset (Fin grid.numIntervals) :=
  Finset.univ.image grid.sampleIndex

theorem sampleIndexSet_def (grid : DiscretizationGrid g h) :
    grid.sampleIndexSet = Finset.univ.image grid.sampleIndex := rfl

@[simp, grind =] theorem mem_sampleIndexSet_iff (grid : DiscretizationGrid g h)
    (k : Fin grid.numIntervals) :
    k ∈ grid.sampleIndexSet ↔ ∃ j : Fin n, grid.sampleIndex j = k := by simp [sampleIndexSet_def]

theorem sampleIndex_mem_sampleIndexSet (grid : DiscretizationGrid g h) (j : Fin n) :
    grid.sampleIndex j ∈ grid.sampleIndexSet := (grid.mem_sampleIndexSet_iff _).mpr ⟨j, rfl⟩

/-- The sample index set `T` has exact cardinality `n`. -/
@[simp, grind =] theorem card_sampleIndexSet (grid : DiscretizationGrid g h) :
    grid.sampleIndexSet.card = n := by
  rw [sampleIndexSet_def, Finset.card_image_of_injective _ grid.strictMono_sampleIndex.injective,
    Finset.card_univ, Fintype.card_fin]

/-- Every fine cell `[s_k, s_{k+1}]` lies inside a single stage `[t_i, t_{i+1}]` of `g`. -/
theorem exists_stage_Icc_subset (grid : DiscretizationGrid g h) (k : Fin grid.numIntervals) :
    ∃ i : Fin (n + 1),
      Set.Icc (grid.nodes k.castSucc) (grid.nodes k.succ) ⊆
        Set.Icc (g.pts i.castSucc) (g.pts i.succ) := by
  refine TauCeti.exists_Icc_subset_Icc_castSucc_succ
    (g.pts_zero_eq ▸ (grid.nodes_mem_Icc k.castSucc).1)
    (grid.isStrictIntervalSubdivision.apply_castSucc_lt_succ k)
    (g.pts_last_eq ▸ (grid.nodes_mem_Icc k.succ).2) ?_
  intro r hr
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨q, rfl⟩
  · rw [g.pts_zero_eq] at hr; exact not_lt_of_ge (grid.nodes_mem_Icc k.castSucc).1 hr.1
  · rcases Fin.eq_castSucc_or_eq_last q with ⟨j, rfl⟩ | rfl
    · rw [← g.samplePt_eq_pts_castSucc_succ j, ← grid.nodes_sampleIndex j] at hr
      have h1 := Fin.lt_def.mp (grid.strictMono_nodes.lt_iff_lt.mp hr.1)
      have h2 := Fin.lt_def.mp (grid.strictMono_nodes.lt_iff_lt.mp hr.2)
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
    · rw [Fin.succ_last, g.pts_last_eq] at hr; exact not_lt_of_ge (grid.nodes_mem_Icc k.succ).2 hr.2

end DiscretizationGrid

/-- Cumulative number of fine intervals preceding stage `r` (`stageOffset 0 = 0`,
`stageOffset (j+1) = m₁ + ⋯ + m_{j+1}`). -/
@[expose] def stageOffset {n : ℕ} (g : SampleGrid n) (h : ℝ) (r : Fin (n + 2)) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc < r), stageSteps g h i

theorem stageOffset_def {n : ℕ} (g : SampleGrid n) (h : ℝ) (r : Fin (n + 2)) :
    stageOffset g h r =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc < r), stageSteps g h i := rfl

private lemma filter_castSucc_lt_zero {L : ℕ} :
    Finset.univ.filter (fun i : Fin L ↦ i.castSucc < 0) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun i _ ↦ by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_zero]; omega

private lemma filter_lt_succ_fin {L : ℕ} (k : Fin L) :
    Finset.univ.filter (fun r : Fin L ↦ r.castSucc < k.succ) =
      insert k (Finset.univ.filter (fun r : Fin L ↦ r.castSucc < k.castSucc)) ∧
    k ∉ Finset.univ.filter (fun r : Fin L ↦ r.castSucc < k.castSucc) :=
  ⟨by ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega,
   fun hm ↦ lt_irrefl _ (Finset.mem_filter.mp hm).2⟩

@[simp, grind =] theorem stageOffset_zero {n : ℕ} (g : SampleGrid n) (h : ℝ) :
    stageOffset g h 0 = 0 := by rw [stageOffset_def, filter_castSucc_lt_zero, Finset.sum_empty]

@[simp, grind =] theorem stageOffset_last {n : ℕ} (g : SampleGrid n) (h : ℝ) :
    stageOffset g h (Fin.last (n + 1)) = ∑ i : Fin (n + 1), stageSteps g h i := by
  rw [stageOffset_def, Finset.filter_eq_self.mpr fun i _ ↦ by
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; exact i.isLt]

/-- Recurrence `stageOffset g h (i + 1) = stageOffset g h i + stageSteps g h i`. -/
theorem stageOffset_succ {n : ℕ} (g : SampleGrid n) (h : ℝ) (i : Fin (n + 1)) :
    stageOffset g h i.succ = stageOffset g h i.castSucc + stageSteps g h i := by
  rw [stageOffset_def, stageOffset_def, (filter_lt_succ_fin i).1,
    Finset.sum_insert (filter_lt_succ_fin i).2, add_comm]

/-- Stage offsets are strictly increasing when `0 < h`. -/
theorem strictMono_stageOffset {n : ℕ} (g : SampleGrid n) {h : ℝ} (hh : 0 < h) :
    StrictMono (stageOffset g h) := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
  rw [stageOffset_succ]; exact Nat.lt_add_of_pos_right (stageSteps_pos g hh i)

private lemma sum_fin_castLE_eq_stageOffset {n : ℕ} (g : SampleGrid n) (h : ℝ) (i : Fin (n + 1)) :
    ∑ t : Fin i.val, stageSteps g h (Fin.castLE i.isLt.le t) = stageOffset g h i.castSucc := by
  rw [stageOffset_def]
  refine Finset.sum_bij (fun t _ ↦ Fin.castLE i.isLt.le t)
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr t.isLt⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq)) (fun k hk ↦ ?_)
    (fun _ _ ↦ rfl)
  have hlt : k.val < i.val := by
    have hk' := (Finset.mem_filter.mp hk).2
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc] at hk'; exact hk'
  exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma finSigmaFinEquiv_lt_stageOffset_iff {n : ℕ} (g : SampleGrid n) {h : ℝ} (hh : 0 < h)
    (r : Fin (n + 2)) (k : Fin (∑ i : Fin (n + 1), stageSteps g h i)) :
    k.val < stageOffset g h r ↔
      ((finSigmaFinEquiv (n := stageSteps g h)).symm k).1.castSucc < r := by
  set p := (finSigmaFinEquiv (n := stageSteps g h)).symm k
  have hk : k.val = stageOffset g h p.1.castSucc + p.2.val := by
    have h1 := finSigmaFinEquiv_apply p; rw [Equiv.apply_symm_apply] at h1
    rw [h1, sum_fin_castLE_eq_stageOffset]
  have hmono := (strictMono_stageOffset g hh).monotone
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra! hle
    have hle' := (hmono hle).trans (Nat.le_add_right _ p.2.val); omega
  · have hsucc : p.1.succ ≤ r := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ]; exact Fin.lt_def.mp hlt
    exact (hk ▸ stageOffset_succ g h p.1 ▸ Nat.add_lt_add_left p.2.isLt _).trans_le (hmono hsucc)

private lemma sum_filter_stageDuration_eq {n : ℕ} (g : SampleGrid n) (r : Fin (n + 2)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc < r), g.stageDuration i =
      g.pts r := by
  induction r using Fin.induction with
  | zero => rw [filter_castSucc_lt_zero, Finset.sum_empty, g.pts_zero_eq]
  | succ i ih =>
    rw [(filter_lt_succ_fin i).1, Finset.sum_insert (filter_lt_succ_fin i).2, ih,
      SampleGrid.stageDuration_def]; ring

private lemma ofSampleGridNodes_stageOffset {n : ℕ} (g : SampleGrid n) {h : ℝ} (hh : 0 < h)
    (r : Fin (n + 2)) (m : Fin ((∑ i : Fin (n + 1), stageSteps g h i) + 1))
    (hm : m.val = stageOffset g h r) :
    (∑ k ∈ Finset.univ.filter
        (fun k : Fin (∑ i : Fin (n + 1), stageSteps g h i) ↦ k.castSucc < m),
      let p := (finSigmaFinEquiv (n := stageSteps g h)).symm k
      stageStepSize g h p.1 p.2) = g.pts r := by
  have hfilt :
      (Finset.univ.filter
        (fun k : Fin (∑ i : Fin (n + 1), stageSteps g h i) ↦ k.castSucc < m)) =
        Finset.univ.filter (fun k : Fin (∑ i : Fin (n + 1), stageSteps g h i) ↦
          ((finSigmaFinEquiv (n := stageSteps g h)).symm k).1.castSucc < r) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc, hm]
    exact finSigmaFinEquiv_lt_stageOffset_iff g hh r k
  rw [hfilt, Finset.sum_filter]
  have heq := Fintype.sum_equiv (finSigmaFinEquiv (n := stageSteps g h)).symm
    (fun k ↦ if ((finSigmaFinEquiv (n := stageSteps g h)).symm k).1.castSucc < r then
      stageStepSize g h ((finSigmaFinEquiv (n := stageSteps g h)).symm k).1
        ((finSigmaFinEquiv (n := stageSteps g h)).symm k).2 else 0)
    (fun p ↦ if p.1.castSucc < r then stageStepSize g h p.1 p.2 else 0) (fun _ ↦ rfl)
  rw [heq, Fintype.sum_sigma]
  have hinner : ∀ i : Fin (n + 1),
      (∑ j : Fin (stageSteps g h i), if i.castSucc < r then stageStepSize g h i j else 0) =
        if i.castSucc < r then g.stageDuration i else 0 := fun i ↦ by
    split_ifs <;> [exact sum_stageStepSize_eq_stageDuration g hh i; simp]
  simp only [hinner, ← Finset.sum_filter]; exact sum_filter_stageDuration_eq g r

namespace DiscretizationGrid

/-- Canonical stage-wise adaptive discretization grid associated with `g` and `h > 0`. -/
def ofSampleGrid {n : ℕ} (g : SampleGrid n) {h : ℝ} (hh : 0 < h) :
    DiscretizationGrid g h where
  numIntervals := ∑ i : Fin (n + 1), stageSteps g h i
  nodes m :=
    ∑ k ∈ Finset.univ.filter
        (fun k : Fin (∑ i : Fin (n + 1), stageSteps g h i) ↦ k.castSucc < m),
      let p := (finSigmaFinEquiv (n := stageSteps g h)).symm k
      stageStepSize g h p.1 p.2
  isStrictIntervalSubdivision := by
    refine Order.isStrictIntervalSubdivision_iff.mpr ⟨Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_,
      (ofSampleGridNodes_stageOffset g hh 0 0 (by simp [stageOffset_zero])).trans g.pts_zero_eq,
      (ofSampleGridNodes_stageOffset g hh (Fin.last (n + 1)) _
        (by simp [stageOffset_last])).trans g.pts_last_eq⟩
    rw [(filter_lt_succ_fin k).1, Finset.sum_insert (filter_lt_succ_fin k).2]
    exact lt_add_of_pos_left _ (stageStepSize_pos g hh _ _)
  nodes_sub_le := fun k ↦ by
    rw [(filter_lt_succ_fin k).1, Finset.sum_insert (filter_lt_succ_fin k).2, add_sub_cancel_right]
    exact stageStepSize_le g hh _ _
  sampleIndex := fun j ↦ ⟨stageOffset g h j.succ.castSucc, by
    rw [← stageOffset_last]
    exact strictMono_stageOffset g hh (by
      rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega)⟩
  strictMono_sampleIndex := fun _ _ hj ↦ by
    rw [Fin.lt_def]; refine strictMono_stageOffset g hh ?_
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_succ, Fin.val_succ]
    exact Nat.succ_lt_succ (Fin.lt_def.mp hj)
  nodes_sampleIndex := fun j ↦
    (ofSampleGridNodes_stageOffset g hh j.succ.castSucc _ rfl).trans
      (SampleGrid.samplePt_def g j).symm

/-- Total interval count `L = ∑ i, stageSteps g h i` of the canonical grid. -/
theorem ofSampleGrid_numIntervals {n : ℕ} (g : SampleGrid n) {h : ℝ} (hh : 0 < h) :
    (DiscretizationGrid.ofSampleGrid g hh).numIntervals = ∑ i : Fin (n + 1), stageSteps g h i := by
  dsimp only [ofSampleGrid]

/-- Index value of the `j`-th interior sample point in the canonical grid. -/
theorem ofSampleGrid_sampleIndex_val {n : ℕ} (g : SampleGrid n) {h : ℝ} (hh : 0 < h) (j : Fin n) :
    ((DiscretizationGrid.ofSampleGrid g hh).sampleIndex j).val =
      stageOffset g h j.succ.castSucc := by
  dsimp only [ofSampleGrid]

end DiscretizationGrid

/-! ### 3. Exact Nodal Trace and Residual Utilities -/

/-- Exact grid-sampled values of `y₃` along `y₃Stage`: `y₃Stage 0 0` at `m = 0`, and at any
`m ≠ 0` the left-limit stage value `y₃Stage i (s_m)` on the unique stage `s_m ∈ (t_i, t_{i+1}]`. -/
@[expose] def tpbvpGridY3 {n : ℕ} (g : SampleGrid n) {h : ℝ} (grid : DiscretizationGrid g h)
    (y₃Stage : Fin (n + 1) → ℝ → ℝ) (m : Fin (grid.numIntervals + 1)) : ℝ :=
  if hm : m = 0 then y₃Stage 0 0
  else
    let hmem : grid.nodes m ∈ Set.Ioc (0 : ℝ) 1 := by
      have hlt := grid.strictMono_nodes (Fin.pos_of_ne_zero hm)
      rw [grid.nodes_zero] at hlt; exact ⟨hlt, (grid.nodes_mem_Icc m).2⟩
    let i := (g.isStrictIntervalSubdivision.isIntervalSubdivision.existsUnique_mem_Ioc hmem).choose
    y₃Stage i (grid.nodes m)

@[simp] theorem tpbvpGridY3_zero {n : ℕ} (g : SampleGrid n) {h : ℝ} (grid : DiscretizationGrid g h)
    (y₃Stage : Fin (n + 1) → ℝ → ℝ) : tpbvpGridY3 g grid y₃Stage 0 = y₃Stage 0 0 := by
  simp [tpbvpGridY3]

/-- On `(t_i, t_{i+1}]`, `tpbvpGridY3` evaluates `y₃Stage i` at `grid.nodes m`. -/
theorem tpbvpGridY3_of_mem_Ioc {n : ℕ} (g : SampleGrid n) {h : ℝ} (grid : DiscretizationGrid g h)
    (y₃Stage : Fin (n + 1) → ℝ → ℝ) {m : Fin (grid.numIntervals + 1)} (hm : m ≠ 0)
    {i : Fin (n + 1)} (hi : grid.nodes m ∈ Set.Ioc (g.pts i.castSucc) (g.pts i.succ)) :
    tpbvpGridY3 g grid y₃Stage m = y₃Stage i (grid.nodes m) := by
  rw [tpbvpGridY3]; split_ifs with h0
  · exact absurd h0 hm
  · have hmem : grid.nodes m ∈ Set.Ioc (0 : ℝ) 1 := by
      have hlt := grid.strictMono_nodes (Fin.pos_of_ne_zero hm)
      rw [grid.nodes_zero] at hlt; exact ⟨hlt, (grid.nodes_mem_Icc m).2⟩
    have hu := g.isStrictIntervalSubdivision.isIntervalSubdivision.existsUnique_mem_Ioc hmem
    rw [hu.choose_spec.2 i hi]

@[simp] theorem tpbvpGridY3_last {n : ℕ} (g : SampleGrid n) {h : ℝ} (grid : DiscretizationGrid g h)
    (y₃Stage : Fin (n + 1) → ℝ → ℝ) :
    tpbvpGridY3 g grid y₃Stage (Fin.last grid.numIntervals) = y₃Stage (Fin.last n) 1 := by
  have hm : Fin.last grid.numIntervals ≠ 0 := fun heq ↦
    grid.numIntervals_pos.ne' (by simpa [Fin.val_last, Fin.val_zero] using congrArg Fin.val heq)
  have hi : grid.nodes (Fin.last grid.numIntervals) ∈
      Set.Ioc (g.pts (Fin.last n).castSucc) (g.pts (Fin.last n).succ) := by
    rw [grid.nodes_last, Fin.succ_last, g.pts_last_eq]
    refine ⟨?_, le_rfl⟩
    rw [← g.pts_last_eq, ← Fin.succ_last n]; exact g.strictMono Fin.castSucc_lt_succ
  rw [tpbvpGridY3_of_mem_Ioc g grid y₃Stage hm hi, grid.nodes_last]

/-- At sample node `(grid.sampleIndex j).castSucc`, `tpbvpGridY3` gives the left-limit
`y₃Stage j.castSucc (g.samplePt j)`. -/
theorem tpbvpGridY3_sampleIndex {n : ℕ} (g : SampleGrid n) {h : ℝ} (grid : DiscretizationGrid g h)
    (y₃Stage : Fin (n + 1) → ℝ → ℝ) (j : Fin n) :
    tpbvpGridY3 g grid y₃Stage (grid.sampleIndex j).castSucc =
      y₃Stage j.castSucc (g.samplePt j) := by
  have hm : (grid.sampleIndex j).castSucc ≠ 0 := fun heq ↦
    (grid.sampleIndex_pos j).ne' (by simpa using congrArg Fin.val heq)
  have hi : grid.nodes (grid.sampleIndex j).castSucc ∈
      Set.Ioc (g.pts j.castSucc.castSucc) (g.pts j.castSucc.succ) := by
    rw [grid.nodes_sampleIndex j, g.samplePt_eq_pts_castSucc_succ j]
    exact ⟨g.strictMono Fin.castSucc_lt_succ, le_rfl⟩
  rw [tpbvpGridY3_of_mem_Ioc g grid y₃Stage hm hi, grid.nodes_sampleIndex j]

private lemma stage_eq_succ_of_sampleIndex {n : ℕ} {g : SampleGrid n} {h : ℝ}
    {grid : DiscretizationGrid g h} {j : Fin n} {i : Fin (n + 1)}
    (hsub : Set.Icc (grid.nodes (grid.sampleIndex j).castSucc)
        (grid.nodes (grid.sampleIndex j).succ) ⊆ Set.Icc (g.pts i.castSucc) (g.pts i.succ)) :
    i = j.succ := by
  have hlt := grid.isStrictIntervalSubdivision.apply_castSucc_lt_succ (grid.sampleIndex j)
  have h1 : g.pts i.castSucc ≤ g.pts j.succ.castSucc := by
    have := (hsub (Set.left_mem_Icc.mpr hlt.le)).1
    rwa [grid.nodes_sampleIndex j, SampleGrid.samplePt_def] at this
  have h2 : g.pts j.succ.castSucc < g.pts i.succ := by
    have hlt' := hlt
    rw [grid.nodes_sampleIndex j, SampleGrid.samplePt_def] at hlt'
    exact hlt'.trans_le (hsub (Set.right_mem_Icc.mpr hlt.le)).2
  have hle1 := Fin.le_iff_val_le_val.mp (g.strictMono.le_iff_le.mp h1)
  have hlt2 := Fin.lt_def.mp (g.strictMono.lt_iff_lt.mp h2)
  simp only [Fin.val_castSucc, Fin.val_succ] at hle1 hlt2
  rw [Fin.ext_iff, Fin.val_succ]; omega

private lemma tpbvpGridY3_succ_eq {n : ℕ} {g : SampleGrid n} {h : ℝ}
    {grid : DiscretizationGrid g h} (y₃Stage : Fin (n + 1) → ℝ → ℝ)
    {k : Fin grid.numIntervals} {i : Fin (n + 1)}
    (hsub : Set.Icc (grid.nodes k.castSucc) (grid.nodes k.succ) ⊆
      Set.Icc (g.pts i.castSucc) (g.pts i.succ)) :
    tpbvpGridY3 g grid y₃Stage k.succ = y₃Stage i (grid.nodes k.succ) := by
  have hlt_k := grid.isStrictIntervalSubdivision.apply_castSucc_lt_succ k
  exact tpbvpGridY3_of_mem_Ioc g grid y₃Stage (Fin.succ_ne_zero k)
    ⟨(hsub (Set.left_mem_Icc.mpr hlt_k.le)).1.trans_lt hlt_k,
      (hsub (Set.right_mem_Icc.mpr hlt_k.le)).2⟩

private lemma tpbvpGridY3_castSucc_step_eq {n : ℕ} {g : SampleGrid n} {α β γ : ℝ}
    {w y₁ y₂ : ℝ → ℝ} {y₃Stage : Fin (n + 1) → ℝ → ℝ}
    (hsol : IsFirstOrderTPBVPSolution g α β w y₁ y₂ y₃Stage γ)
    {h : ℝ} {grid : DiscretizationGrid g h} {k : Fin grid.numIntervals} {i : Fin (n + 1)}
    (hsub : Set.Icc (grid.nodes k.castSucc) (grid.nodes k.succ) ⊆
      Set.Icc (g.pts i.castSucc) (g.pts i.succ)) :
    (if k ∈ grid.sampleIndexSet then tpbvpGridY3 g grid y₃Stage k.castSucc - 1 / α
      else tpbvpGridY3 g grid y₃Stage k.castSucc) = y₃Stage i (grid.nodes k.castSucc) := by
  rcases hsol with ⟨_, _, _, _, _, _, _, _, _, _, hjump⟩
  split_ifs with hk
  · obtain ⟨j, rfl⟩ := (grid.mem_sampleIndexSet_iff k).mp hk
    have hi_eq := stage_eq_succ_of_sampleIndex hsub; subst hi_eq
    rw [tpbvpGridY3_sampleIndex g grid y₃Stage j, grid.nodes_sampleIndex j, hjump j]
  · by_cases hk0 : k.castSucc = 0
    · have hpts0 : g.pts i.castSucc ≤ g.pts (0 : Fin (n + 1)).castSucc := by
        rw [Fin.castSucc_zero, g.pts_zero_eq, ← grid.nodes_zero, ← hk0]
        exact (hsub (Set.left_mem_Icc.mpr
          (grid.isStrictIntervalSubdivision.apply_castSucc_lt_succ k).le)).1
      have hi0 : i = 0 := Fin.le_zero_iff.mp
        (Fin.castSucc_le_castSucc_iff.mp (g.strictMono.le_iff_le.mp hpts0))
      subst hi0; rw [hk0, grid.nodes_zero, tpbvpGridY3_zero]
    · have hmem := hsub (Set.left_mem_Icc.mpr
        (grid.isStrictIntervalSubdivision.apply_castSucc_lt_succ k).le)
      refine tpbvpGridY3_of_mem_Ioc g grid y₃Stage hk0 ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, hmem.2⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [Fin.castSucc_zero, g.pts_zero_eq, ← grid.nodes_zero] at heq
        exact hk0 (grid.strictMono_nodes.injective heq.symm)
      · rw [← SampleGrid.samplePt_def g j, ← grid.nodes_sampleIndex j] at heq
        exact hk ((grid.mem_sampleIndexSet_iff k).mpr
          ⟨j, Fin.ext (by simpa using congrArg Fin.val (grid.strictMono_nodes.injective heq))⟩)

private lemma tpbvp_step3_residual_eq {n : ℕ} {g : SampleGrid n} {α β γ : ℝ}
    {w y₁ y₂ : ℝ → ℝ} {y₃Stage : Fin (n + 1) → ℝ → ℝ}
    (hsol : IsFirstOrderTPBVPSolution g α β w y₁ y₂ y₃Stage γ)
    {h : ℝ} {grid : DiscretizationGrid g h} {k : Fin grid.numIntervals} {i : Fin (n + 1)}
    (hsub : Set.Icc (grid.nodes k.castSucc) (grid.nodes k.succ) ⊆
      Set.Icc (g.pts i.castSucc) (g.pts i.succ)) (q : ℝ) :
    tpbvpGridY3 g grid y₃Stage k.succ -
      (tpbvpGridY3 g grid y₃Stage k.castSucc +
        (if k ∈ grid.sampleIndexSet then -1 / α else 0) + q) =
      (y₃Stage i (grid.nodes k.succ) - y₃Stage i (grid.nodes k.castSucc)) - q := by
  have hc := tpbvpGridY3_castSucc_step_eq hsol hsub
  have hs := tpbvpGridY3_succ_eq y₃Stage hsub
  have hj : tpbvpGridY3 g grid y₃Stage k.castSucc +
      (if k ∈ grid.sampleIndexSet then -1 / α else 0) = y₃Stage i (grid.nodes k.castSucc) := by
    rw [← hc]; split_ifs <;> ring
  rw [hs, hj]; ring

private lemma tpbvp_stage_bounds {n : ℕ} {g : SampleGrid n} {α β γ : ℝ}
    {w y₁ y₂ : ℝ → ℝ} {y₃Stage : Fin (n + 1) → ℝ → ℝ}
    (hsol : IsFirstOrderTPBVPSolution g α β w y₁ y₂ y₃Stage γ)
    (hw : ContinuousOn w (Set.Icc 0 1)) :
    ∃ M₂ ≥ 0, ∃ Mw ≥ 0, ∃ M₃ ≥ 0,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |y₂ t| ≤ M₂ ∧ |w t| ≤ Mw) ∧
      (∀ i : Fin (n + 1), ∀ t ∈ Set.Icc (g.pts i.castSucc) (g.pts i.succ), |y₃Stage i t| ≤ M₃) := by
  rcases hsol with ⟨_, hy₂_cont, hy₃_cont, _, _, _, _, _, _, _, _⟩
  obtain ⟨t₂, _, ht₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hy₂_cont.abs
  obtain ⟨tw, _, htw⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hw.abs
  have hy₃_i : ∀ i : Fin (n + 1), ∃ Mi ≥ 0,
      ∀ t ∈ Set.Icc (g.pts i.castSucc) (g.pts i.succ), |y₃Stage i t| ≤ Mi := fun i ↦ by
    obtain ⟨ti, _, hti⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (g.strictMono i.castSucc_lt_succ).le) (hy₃_cont i).abs
    exact ⟨|y₃Stage i ti|, abs_nonneg _, fun t ht ↦ hti ht⟩
  refine ⟨|y₂ t₂|, abs_nonneg _, |w tw|, abs_nonneg _, ∑ i : Fin (n + 1), (hy₃_i i).choose,
    Finset.sum_nonneg (fun i _ ↦ (hy₃_i i).choose_spec.1), fun t ht ↦ ⟨ht₂ ht, htw ht⟩,
    fun i t ht ↦ ((hy₃_i i).choose_spec.2 t ht).trans
      (Finset.single_le_sum (fun j _ ↦ (hy₃_i j).choose_spec.1) (Finset.mem_univ i))⟩

private lemma tpbvp_step_integrals {n : ℕ} {g : SampleGrid n} {α β γ : ℝ}
    {w y₁ y₂ : ℝ → ℝ} {y₃Stage : Fin (n + 1) → ℝ → ℝ}
    (hsol : IsFirstOrderTPBVPSolution g α β w y₁ y₂ y₃Stage γ)
    (hw : ContinuousOn w (Set.Icc 0 1))
    {h : ℝ} {grid : DiscretizationGrid g h} {k : Fin grid.numIntervals} {i : Fin (n + 1)}
    (hsub : Set.Icc (grid.nodes k.castSucc) (grid.nodes k.succ) ⊆
      Set.Icc (g.pts i.castSucc) (g.pts i.succ)) :
    y₁ (grid.nodes k.succ) - y₁ (grid.nodes k.castSucc) =
      ∫ t in grid.nodes k.castSucc..grid.nodes k.succ, Real.exp (y₂ t) ∧
    y₂ (grid.nodes k.succ) - y₂ (grid.nodes k.castSucc) =
      ∫ t in grid.nodes k.castSucc..grid.nodes k.succ, y₃Stage i t ∧
    y₃Stage i (grid.nodes k.succ) - y₃Stage i (grid.nodes k.castSucc) =
      ∫ t in grid.nodes k.castSucc..grid.nodes k.succ, rhsF β γ w (y₂ t) t := by
  rcases hsol with ⟨hy₁_cont, hy₂_cont, hy₃_cont, hy₁_deriv, _, _, hy₂_deriv, hy₃_deriv, _, _, _⟩
  have hle_k := (grid.isStrictIntervalSubdivision.apply_castSucc_lt_succ k).le
  have hk_unit := hsub.trans (stage_Icc_subset_unit g i)
  refine ⟨(integral_eq_sub_of_hasDerivWithinAt_Icc hle_k (hy₁_cont.mono hk_unit)
      (fun t ht ↦ (hy₁_deriv t (hk_unit ht)).mono hk_unit)
      (((Real.continuous_exp.comp_continuousOn hy₂_cont).mono hk_unit).intervalIntegrable_of_Icc
        hle_k)).symm,
    (integral_eq_sub_of_hasDerivWithinAt_Icc hle_k (hy₂_cont.mono hk_unit)
      (fun t ht ↦ (hy₂_deriv i t (hsub ht)).mono hsub)
      (((hy₃_cont i).mono hsub).intervalIntegrable_of_Icc hle_k)).symm,
    (integral_eq_sub_of_hasDerivWithinAt_Icc hle_k ((hy₃_cont i).mono hsub)
      (fun t ht ↦ (hy₃_deriv i t (hsub ht)).mono hsub)
      (((@continuousOn_rhsF β γ w y₂ _ hy₂_cont hw).mono hk_unit).intervalIntegrable_of_Icc
        hle_k)).symm⟩

private lemma sum_jump_eq {n : ℕ} {g : SampleGrid n} {h : ℝ} (grid : DiscretizationGrid g h)
    (α : ℝ) :
    (∑ k : Fin grid.numIntervals, if k ∈ grid.sampleIndexSet then (-1 : ℝ) / α else 0) =
      -((n : ℝ) / α) := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, grid.card_sampleIndexSet, nsmul_eq_mul]; ring

private lemma rhsF_abs_le {β γ M₂ Mw E₂ : ℝ} {w y₂ : ℝ → ℝ} {t : ℝ}
    (hy₂ : |y₂ t| ≤ M₂) (hw : |w t| ≤ Mw) (he : Real.exp (y₂ t) ≤ E₂) :
    |rhsF β γ w (y₂ t) t| ≤ β ^ 2 * (M₂ + Mw) + |γ| * E₂ := by
  rw [rhsF_def]
  have h1 := abs_add_le (β ^ 2 * (y₂ t - w t)) (γ * Real.exp (y₂ t))
  rw [abs_mul, abs_of_nonneg (sq_nonneg β), abs_mul, abs_of_pos (Real.exp_pos _)] at h1
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add hy₂ hw)) (sq_nonneg β))
    (mul_le_mul_of_nonneg_left he (abs_nonneg γ)))

private lemma rhsF_hasDerivWithinAt_and_bound {β γ M₃ Mw1 E₂ : ℝ} {w w' y₂ y₃ : ℝ → ℝ}
    {s : Set ℝ} (hy₂ : ∀ t ∈ s, HasDerivWithinAt y₂ (y₃ t) s t)
    (hw : ∀ t ∈ s, HasDerivWithinAt w (w' t) s t)
    (hy₃ : ∀ t ∈ s, |y₃ t| ≤ M₃) (hw' : ∀ t ∈ s, |w' t| ≤ Mw1)
    (he : ∀ t ∈ s, Real.exp (y₂ t) ≤ E₂) :
    (∀ t ∈ s, HasDerivWithinAt (fun x ↦ rhsF β γ w (y₂ x) x)
      (β ^ 2 * (y₃ t - w' t) + γ * (Real.exp (y₂ t) * y₃ t)) s t) ∧
    (∀ t ∈ s, |β ^ 2 * (y₃ t - w' t) + γ * (Real.exp (y₂ t) * y₃ t)| ≤
      β ^ 2 * (M₃ + Mw1) + |γ| * E₂ * M₃) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hfun : (fun x ↦ rhsF β γ w (y₂ x) x) =
        fun x ↦ β ^ 2 * (y₂ x - w x) + γ * Real.exp (y₂ x) :=
      funext fun x ↦ rhsF_def β γ w (y₂ x) x
    rw [hfun]; exact (((hy₂ t ht).sub (hw t ht)).const_mul (β ^ 2)).add ((hy₂ t ht).exp.const_mul γ)
  · have h1 := abs_add_le (β ^ 2 * (y₃ t - w' t)) (γ * (Real.exp (y₂ t) * y₃ t))
    rw [abs_mul, abs_of_nonneg (sq_nonneg β), abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos (y₂ t))] at h1
    have hE₂ : 0 ≤ E₂ := le_trans (Real.exp_pos (y₂ t)).le (he t ht)
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hy₃ t ht) (hw' t ht))) (sq_nonneg β)) ?_)
    rw [mul_assoc |γ| E₂ M₃]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (he t ht) (hy₃ t ht) (abs_nonneg _) hE₂) (abs_nonneg γ)

/-- Block-vector assembly of the `3L + 4` scalar residual equations for discrete TPBVP schemes. -/
@[expose] def tpbvpResidual {L : ℕ} (p₁ p₂ p₃ : Fin L → ℝ) (b₀ b₁ b₂ b₃ : ℝ) :
    Fin (3 * L + 4) → ℝ := fun idx ↦
  if h1 : idx.val < L then p₁ ⟨idx.val, h1⟩
  else if h2 : idx.val < 2 * L then p₂ ⟨idx.val - L, by omega⟩
  else if h3 : idx.val < 3 * L then p₃ ⟨idx.val - 2 * L, by omega⟩
  else if idx.val = 3 * L then b₀ else if idx.val = 3 * L + 1 then b₁
  else if idx.val = 3 * L + 2 then b₂ else b₃

private lemma tpbvpResidual_apply {L : ℕ} (p₁ p₂ p₃ : Fin L → ℝ) (b₀ b₁ b₂ b₃ : ℝ) :
    let R := tpbvpResidual p₁ p₂ p₃ b₀ b₁ b₂ b₃
    (∀ k : Fin L, R ⟨k.val, by omega⟩ = p₁ k ∧ R ⟨L + k.val, by omega⟩ = p₂ k ∧
      R ⟨2 * L + k.val, by omega⟩ = p₃ k) ∧
    R ⟨3 * L, by omega⟩ = b₀ ∧ R ⟨3 * L + 1, by omega⟩ = b₁ ∧
    R ⟨3 * L + 2, by omega⟩ = b₂ ∧ R ⟨3 * L + 3, by omega⟩ = b₃ := by
  refine ⟨fun k ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [tpbvpResidual]; split_ifs <;>
      first | omega | rfl | exact congrArg _ (Fin.ext (by dsimp; omega)))

private lemma tpbvpResidual_eq_zero_iff {L : ℕ} (p₁ p₂ p₃ : Fin L → ℝ) (b₀ b₁ b₂ b₃ : ℝ) :
    tpbvpResidual p₁ p₂ p₃ b₀ b₁ b₂ b₃ = 0 ↔
      b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 ∧ ∀ k : Fin L, p₁ k = 0 ∧ p₂ k = 0 ∧ p₃ k = 0 := by
  obtain ⟨hk, hb0, hb1, hb2, hb3⟩ := tpbvpResidual_apply p₁ p₂ p₃ b₀ b₁ b₂ b₃
  rw [funext_iff]
  refine ⟨fun hz ↦ ⟨hb0 ▸ hz _, hb1 ▸ hz _, hb2 ▸ hz _, hb3 ▸ hz _,
      fun k ↦ ⟨(hk k).1 ▸ hz _, (hk k).2.1 ▸ hz _, (hk k).2.2 ▸ hz _⟩⟩,
    fun ⟨h0, h1, h2, h3, hks⟩ idx ↦ ?_⟩
  dsimp only [tpbvpResidual]
  split_ifs with ha hb hc
  · exact (hks ⟨idx.val, ha⟩).1
  · exact (hks ⟨idx.val - L, by omega⟩).2.1
  · exact (hks ⟨idx.val - 2 * L, by omega⟩).2.2
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma tpbvpResidual_divided_aux {L : ℕ} (p₁ p₂ p₃ : Fin L → ℝ) {b₀ b₁ b₂ b₃ : ℝ}
    (hb₀ : b₀ = 0) (hb₁ : b₁ = 0) (hb₂ : b₂ = 0) (hb₃ : b₃ = 0)
    {C : ℝ} (hC : 0 ≤ C) (pow : ℕ) {step : Fin L → ℝ} {h : ℝ}
    (hpos : ∀ k, 0 < step k) (hle : ∀ k, step k ≤ h)
    (hbound : ∀ k : Fin L, |p₁ k| ≤ C * step k ^ (pow + 1) ∧
      |p₂ k| ≤ C * step k ^ (pow + 1) ∧ |p₃ k| ≤ C * step k ^ (pow + 1)) :
    let R := tpbvpResidual p₁ p₂ p₃ b₀ b₁ b₂ b₃
    (∀ k : Fin L,
      |R ⟨k.val, by omega⟩| / step k ≤ C * step k ^ pow ∧
        |R ⟨k.val, by omega⟩| / step k ≤ C * h ^ pow ∧
      |R ⟨L + k.val, by omega⟩| / step k ≤ C * step k ^ pow ∧
        |R ⟨L + k.val, by omega⟩| / step k ≤ C * h ^ pow ∧
      |R ⟨2 * L + k.val, by omega⟩| / step k ≤ C * step k ^ pow ∧
        |R ⟨2 * L + k.val, by omega⟩| / step k ≤ C * h ^ pow) ∧
    R ⟨3 * L, by omega⟩ = 0 ∧ R ⟨3 * L + 1, by omega⟩ = 0 ∧
    R ⟨3 * L + 2, by omega⟩ = 0 ∧ R ⟨3 * L + 3, by omega⟩ = 0 := by
  obtain ⟨hk_eq, h0, h1, h2, h3⟩ := tpbvpResidual_apply p₁ p₂ p₃ b₀ b₁ b₂ b₃
  have hdiv : ∀ (k : Fin L) {r : ℝ}, |r| ≤ C * step k ^ (pow + 1) →
      |r| / step k ≤ C * step k ^ pow ∧ |r| / step k ≤ C * h ^ pow := fun k r hr ↦ by
    have ha : |r| / step k ≤ C * step k ^ pow := by
      rw [div_le_iff₀ (hpos k)]; simpa [pow_succ, mul_assoc] using hr
    exact ⟨ha, ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos k).le (hle k) pow) hC)⟩
  refine ⟨fun k ↦ ?_, h0.trans hb₀, h1.trans hb₁, h2.trans hb₂, h3.trans hb₃⟩
  rw [(hk_eq k).1, (hk_eq k).2.1, (hk_eq k).2.2]
  exact ⟨(hdiv k (hbound k).1).1, (hdiv k (hbound k).1).2, (hdiv k (hbound k).2.1).1,
    (hdiv k (hbound k).2.1).2, (hdiv k (hbound k).2.2).1, (hdiv k (hbound k).2.2).2⟩

private lemma gamma_eq_of_discrete {n : ℕ} {g : SampleGrid n} {h α β γ : ℝ}
    {grid : DiscretizationGrid g h} {y₁ y₃ : Fin (grid.numIntervals + 1) → ℝ}
    (D E : Fin grid.numIntervals → ℝ)
    (hy₁0 : y₁ 0 = 0) (hy₁1 : y₁ (Fin.last grid.numIntervals) = 1)
    (hy₃0 : y₃ 0 = 0) (hy₃1 : y₃ (Fin.last grid.numIntervals) = 0)
    (h1 : ∀ k, y₁ k.succ = y₁ k.castSucc + E k)
    (h3 : ∀ k, y₃ k.succ = y₃ k.castSucc +
      (if k ∈ grid.sampleIndexSet then -1 / α else 0) + (β ^ 2 * D k + γ * E k)) :
    γ = (n : ℝ) / α - β ^ 2 * ∑ k : Fin grid.numIntervals, D k := by
  have hE_eq : (∑ k : Fin grid.numIntervals, E k) =
      ∑ k : Fin grid.numIntervals, (y₁ k.succ - y₁ k.castSucc) :=
    Finset.sum_congr rfl fun k _ ↦ by linarith [h1 k]
  have hE : ∑ k : Fin grid.numIntervals, E k = 1 := by
    rw [hE_eq]
    simpa only [id_eq, sub_zero] using Order.sum_sub_apply_of_endpoints (id : ℝ → ℝ) hy₁0 hy₁1
  have hy₃_sum : ∑ k : Fin grid.numIntervals, (y₃ k.succ - y₃ k.castSucc) = 0 := by
    simpa only [id_eq, sub_self] using Order.sum_sub_apply_of_endpoints (id : ℝ → ℝ) hy₃0 hy₃1
  have hy₃_eq : (∑ k : Fin grid.numIntervals, (y₃ k.succ - y₃ k.castSucc)) =
      (∑ k : Fin grid.numIntervals, if k ∈ grid.sampleIndexSet then -1 / α else 0) +
        (β ^ 2 * ∑ k, D k + γ * ∑ k, E k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by linarith [h3 k]
  rw [hy₃_sum, sum_jump_eq grid α, hE, mul_one] at hy₃_eq; linarith

/-! ### 4. Euler Discretization and Local Truncation Error -/

/-- Euler discretization `(21a)–(21b)` of the first-order TPBVP on `grid`. -/
@[expose] def IsEulerSolution {n : ℕ} {g : SampleGrid n} {h : ℝ} (grid : DiscretizationGrid g h)
    (α β : ℝ) (w : ℝ → ℝ) (y₁ y₂ y₃ : Fin (grid.numIntervals + 1) → ℝ) (γ : ℝ) : Prop :=
  y₁ 0 = 0 ∧ y₁ (Fin.last grid.numIntervals) = 1 ∧
  y₃ 0 = 0 ∧ y₃ (Fin.last grid.numIntervals) = 0 ∧
  ∀ k : Fin grid.numIntervals,
    y₁ k.succ = y₁ k.castSucc + grid.stepSize k * Real.exp (y₂ k.castSucc) ∧
    y₂ k.succ = y₂ k.castSucc + grid.stepSize k *
      (if k ∈ grid.sampleIndexSet then y₃ k.castSucc - 1 / α else y₃ k.castSucc) ∧
    y₃ k.succ = y₃ k.castSucc + (if k ∈ grid.sampleIndexSet then -1 / α else 0) +
      grid.stepSize k * rhsF β γ w (y₂ k.castSucc) (grid.nodes k.castSucc)

theorem isEulerSolution_def {n : ℕ} {g : SampleGrid n} {h : ℝ} (grid : DiscretizationGrid g h)
    (α β : ℝ) (w : ℝ → ℝ) (y₁ y₂ y₃ : Fin (grid.numIntervals + 1) → ℝ) (γ : ℝ) :
    IsEulerSolution grid α β w y₁ y₂ y₃ γ ↔
      y₁ 0 = 0 ∧ y₁ (Fin.last grid.numIntervals) = 1 ∧
      y₃ 0 = 0 ∧ y₃ (Fin.last grid.numIntervals) = 0 ∧
      ∀ k : Fin grid.numIntervals,
        y₁ k.succ = y₁ k.castSucc + grid.stepSize k * Real.exp (y₂ k.castSucc) ∧
        y₂ k.succ = y₂ k.castSucc + grid.stepSize k *
          (if k ∈ grid.sampleIndexSet then y₃ k.castSucc - 1 / α else y₃ k.castSucc) ∧
        y₃ k.succ = y₃ k.castSucc + (if k ∈ grid.sampleIndexSet then -1 / α else 0) +
          grid.stepSize k * rhsF β γ w (y₂ k.castSucc) (grid.nodes k.castSucc) := Iff.rfl

/-- Residual vector in `ℝ^(3L + 4)` for the Euler discretization `(21a)–(21b)`. -/
@[expose] def eulerResidual {n : ℕ} {g : SampleGrid n} {h : ℝ} (grid : DiscretizationGrid g h)
    (α β : ℝ) (w : ℝ → ℝ) (y₁ y₂ y₃ : Fin (grid.numIntervals + 1) → ℝ) (γ : ℝ) :
    Fin (3 * grid.numIntervals + 4) → ℝ :=
  tpbvpResidual
    (fun k ↦ y₁ k.succ - (y₁ k.castSucc + grid.stepSize k * Real.exp (y₂ k.castSucc)))
    (fun k ↦ y₂ k.succ - (y₂ k.castSucc + grid.stepSize k *
      (if k ∈ grid.sampleIndexSet then y₃ k.castSucc - 1 / α else y₃ k.castSucc)))
    (fun k ↦ y₃ k.succ - (y₃ k.castSucc + (if k ∈ grid.sampleIndexSet then -1 / α else 0) +
      grid.stepSize k * rhsF β γ w (y₂ k.castSucc) (grid.nodes k.castSucc)))
    (y₁ 0) (y₁ (Fin.last grid.numIntervals) - 1) (y₃ 0) (y₃ (Fin.last grid.numIntervals))

/-- The Euler residual vanishes if and only if `(y₁, y₂, y₃, γ)` solves the Euler scheme. -/
theorem eulerResidual_eq_zero_iff_isEulerSolution {n : ℕ} {g : SampleGrid n} {h : ℝ}
    (grid : DiscretizationGrid g h) (α β : ℝ) (w : ℝ → ℝ)
    (y₁ y₂ y₃ : Fin (grid.numIntervals + 1) → ℝ) (γ : ℝ) :
    eulerResidual grid α β w y₁ y₂ y₃ γ = 0 ↔ IsEulerSolution grid α β w y₁ y₂ y₃ γ := by
  rw [eulerResidual, tpbvpResidual_eq_zero_iff, isEulerSolution_def]; simp [sub_eq_zero]

/-- Exact discrete parameter identity along any Euler solution:
`γ = n / α - β² ∑ k, h_k (y₂(s_k) - w(s_k))`. -/
theorem gamma_eq_of_isEulerSolution {n : ℕ} {g : SampleGrid n} {h : ℝ}
    {grid : DiscretizationGrid g h} {α β γ : ℝ} {w : ℝ → ℝ}
    {y₁ y₂ y₃ : Fin (grid.numIntervals + 1) → ℝ}
    (hsol : IsEulerSolution grid α β w y₁ y₂ y₃ γ) :
    γ = (n : ℝ) / α - β ^ 2 * ∑ k : Fin grid.numIntervals,
      grid.stepSize k * (y₂ k.castSucc - w (grid.nodes k.castSucc)) := by
  rcases hsol with ⟨hy₁0, hy₁1, hy₃0, hy₃1, hstep⟩
  exact gamma_eq_of_discrete _ _ hy₁0 hy₁1 hy₃0 hy₃1 (fun k ↦ (hstep k).1) fun k ↦ by
    have h3 := (hstep k).2.2; rw [rhsF_def] at h3; linarith

/-- Single-panel Euler quadrature error bound for any `C¹` function on `[a, b]`:
`|(∫ x in a..b, f x) - (b - a) * f a| ≤ M * (b - a) ^ 2 / 2`. -/
theorem abs_integral_sub_eulerRule_le {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hM : ∀ x ∈ Set.Icc a b, |f' x| ≤ M) :
    |(∫ x in a..b, f x) - (b - a) * f a| ≤ M * (b - a) ^ 2 / 2 := by
  have hf_cont : ContinuousOn f (Set.Icc a b) := fun x hx ↦ (hf x hx).continuousWithinAt
  have hsub : (∫ x in a..b, f x) - (b - a) * f a = ∫ x in a..b, (f x - f a) := by
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable_of_Icc hab)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  have hmvt : ∀ x ∈ Set.Icc a b, |f x - f a| ≤ M * (x - a) := fun x hx ↦ by
    have hnorm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hf
      (fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy) (Set.left_mem_Icc.mpr hab) hx
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] using hnorm
  have hbound : |∫ x in a..b, (f x - f a)| ≤ ∫ x in a..b, M * (x - a) :=
    (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (intervalIntegral.integral_mono_on hab
        (((hf_cont.sub continuousOn_const).abs).intervalIntegrable_of_Icc hab)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b) hmvt)
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ M * (t - a) ^ 2 / 2) (M * (x - a)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2) (2 * (x - a)) x :=
      (((hasDerivAt_id x).sub_const a).pow 2).congr_deriv (by simp only [id_eq]; ring)
    exact ((h1.const_mul M).div_const 2).congr_deriv (by ring)
  rw [hsub]
  refine hbound.trans_eq ((intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b)).trans
      (by ring))

/-- Uniform `O(h_k²)` single-step local truncation error bound for Euler along any
`IsFirstOrderTPBVPSolution` when `w` is `C¹` on `[0, 1]`, for both `k ∉ T` and `k ∈ T`. -/
theorem euler_localTruncationError_le {n : ℕ} {g : SampleGrid n} {α β γ : ℝ}
    {w w' y₁ y₂ : ℝ → ℝ} {y₃Stage : Fin (n + 1) → ℝ → ℝ}
    (hsol : IsFirstOrderTPBVPSolution g α β w y₁ y₂ y₃Stage γ)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w (w' t) (Set.Icc 0 1) t)
    (hw' : ContinuousOn w' (Set.Icc 0 1)) :
    ∃ C ≥ 0, ∀ {h : ℝ} (grid : DiscretizationGrid g h) (k : Fin grid.numIntervals),
      let h_k := grid.stepSize k; let s_k := grid.nodes k.castSucc
      let y₃k := tpbvpGridY3 g grid y₃Stage k.castSucc
      let y₃k1 := tpbvpGridY3 g grid y₃Stage k.succ
      let y₃Plus := if k ∈ grid.sampleIndexSet then y₃k - 1 / α else y₃k
      |y₁ (grid.nodes k.succ) - (y₁ s_k + h_k * Real.exp (y₂ s_k))| ≤ C * h_k ^ 2 ∧
      |y₂ (grid.nodes k.succ) - (y₂ s_k + h_k * y₃Plus)| ≤ C * h_k ^ 2 ∧
      |y₃k1 - (y₃k + (if k ∈ grid.sampleIndexSet then -1 / α else 0) +
        h_k * rhsF β γ w (y₂ s_k) s_k)| ≤ C * h_k ^ 2 := by
  have hw_cont : ContinuousOn w (Set.Icc 0 1) := fun t ht ↦ (hw t ht).continuousWithinAt
  obtain ⟨M₂, _, Mw, _, M₃, hM₃_nn, hy₂w_bound, hM₃⟩ := tpbvp_stage_bounds hsol hw_cont
  obtain ⟨tw1, _, htw1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hw'.abs
  let Mw1 : ℝ := |w' tw1|; let E₂ : ℝ := Real.exp M₂
  let M_rhs : ℝ := β ^ 2 * (M₂ + Mw) + |γ| * E₂
  let B : ℝ := max (max (E₂ * M₃) M_rhs) (β ^ 2 * (M₃ + Mw1) + |γ| * E₂ * M₃)
  refine ⟨B / 2, div_nonneg (le_trans (mul_nonneg (Real.exp_pos M₂).le hM₃_nn)
    (le_trans (le_max_left _ _) (le_max_left _ _))) zero_le_two, fun {h} grid k ↦ ?_⟩
  rcases hsol with ⟨hy₁_cont, hy₂_cont, hy₃_cont, hy₁_deriv, hy₁0, hy₁1, hy₂_deriv, hy₃_deriv,
    hy₃0, hy₃1, hjump⟩
  have hsol_pack : IsFirstOrderTPBVPSolution g α β w y₁ y₂ y₃Stage γ :=
    ⟨hy₁_cont, hy₂_cont, hy₃_cont, hy₁_deriv, hy₁0, hy₁1, hy₂_deriv, hy₃_deriv, hy₃0, hy₃1, hjump⟩
  obtain ⟨i, hsub⟩ := grid.exists_stage_Icc_subset k
  have hle_k := (grid.isStrictIntervalSubdivision.apply_castSucc_lt_succ k).le
  have hk_unit := hsub.trans (stage_Icc_subset_unit g i)
  obtain ⟨hy1_eq, hy2_eq, hy3_eq⟩ := tpbvp_step_integrals hsol_pack hw_cont hsub
  have hy3_cast := tpbvpGridY3_castSucc_step_eq hsol_pack hsub
  have h_exp : ∀ t ∈ Set.Icc (grid.nodes k.castSucc) (grid.nodes k.succ),
      Real.exp (y₂ t) ≤ E₂ := fun t ht ↦
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hy₂w_bound t (hk_unit ht)).1)
  obtain ⟨h_g3, h_g3_b⟩ := rhsF_hasDerivWithinAt_and_bound (β := β) (γ := γ)
    (fun t ht ↦ (hy₂_deriv i t (hsub ht)).mono hsub) (fun t ht ↦ (hw t (hk_unit ht)).mono hk_unit)
    (fun t ht ↦ hM₃ i t (hsub ht)) (fun t ht ↦ htw1 (hk_unit ht)) h_exp
  have hB_half : B * grid.stepSize k ^ 2 / 2 = B / 2 * grid.stepSize k ^ 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hstep1 := abs_integral_sub_eulerRule_le (M := B) hle_k
      (fun t ht ↦ ((hy₂_deriv i t (hsub ht)).mono hsub).exp) (fun t ht ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (h_exp t ht) (hM₃ i t (hsub ht)) (abs_nonneg _)
          (Real.exp_pos _).le).trans (le_trans (le_max_left _ _) (le_max_left _ _)))
    rw [← hy1_eq, ← grid.stepSize_def k] at hstep1
    simpa [sub_sub_eq_add_sub, sub_add_eq_sub_sub] using hstep1.trans_eq hB_half
  · have hstep2 := abs_integral_sub_eulerRule_le (M := B) hle_k
      (fun t ht ↦ (hy₃_deriv i t (hsub ht)).mono hsub) (fun t ht ↦
        (rhsF_abs_le (hy₂w_bound t (hk_unit ht)).1 (hy₂w_bound t (hk_unit ht)).2
          (h_exp t ht)).trans (le_trans (le_max_right _ _) (le_max_left _ _)))
    rw [← hy2_eq, ← grid.stepSize_def k, ← hy3_cast] at hstep2
    simpa [sub_sub_eq_add_sub, sub_add_eq_sub_sub] using hstep2.trans_eq hB_half
  · have hstep3 := abs_integral_sub_eulerRule_le (M := B) hle_k h_g3
      (fun t ht ↦ (h_g3_b t ht).trans (le_max_right _ _))
    rw [← hy3_eq, ← grid.stepSize_def k, ← tpbvp_step3_residual_eq hsol_pack hsub] at hstep3
    exact hstep3.trans_eq hB_half

/-- Divided first-order Euler LTE bound `|res| / h_k ≤ C * h_k ≤ C * h` and exact boundary
vanishing of `eulerResidual`. -/
theorem euler_dividedLocalTruncationError_le {n : ℕ} {g : SampleGrid n} {α β γ : ℝ}
    {w w' y₁ y₂ : ℝ → ℝ} {y₃Stage : Fin (n + 1) → ℝ → ℝ}
    (hsol : IsFirstOrderTPBVPSolution g α β w y₁ y₂ y₃Stage γ)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w (w' t) (Set.Icc 0 1) t)
    (hw' : ContinuousOn w' (Set.Icc 0 1)) :
    ∃ C ≥ 0, ∀ {h : ℝ} (grid : DiscretizationGrid g h),
      let y₁Grid := fun m ↦ y₁ (grid.nodes m); let y₂Grid := fun m ↦ y₂ (grid.nodes m)
      let R := eulerResidual grid α β w y₁Grid y₂Grid (tpbvpGridY3 g grid y₃Stage) γ
      (∀ k : Fin grid.numIntervals,
        let h_k := grid.stepSize k
        |R ⟨k.val, by omega⟩| / h_k ≤ C * h_k ∧ |R ⟨k.val, by omega⟩| / h_k ≤ C * h ∧
        |R ⟨grid.numIntervals + k.val, by omega⟩| / h_k ≤ C * h_k ∧
          |R ⟨grid.numIntervals + k.val, by omega⟩| / h_k ≤ C * h ∧
        |R ⟨2 * grid.numIntervals + k.val, by omega⟩| / h_k ≤ C * h_k ∧
          |R ⟨2 * grid.numIntervals + k.val, by omega⟩| / h_k ≤ C * h) ∧
      R ⟨3 * grid.numIntervals, by omega⟩ = 0 ∧ R ⟨3 * grid.numIntervals + 1, by omega⟩ = 0 ∧
      R ⟨3 * grid.numIntervals + 2, by omega⟩ = 0 ∧
      R ⟨3 * grid.numIntervals + 3, by omega⟩ = 0 := by
  obtain ⟨C, hC, hbound⟩ := euler_localTruncationError_le hsol hw hw'
  rcases hsol with ⟨_, _, _, _, hy₁0, hy₁1, _, _, hy₃0, hy₃1, _⟩
  refine ⟨C, hC, fun {h} grid ↦ ?_⟩
  simpa only [pow_one, eulerResidual] using tpbvpResidual_divided_aux _ _ _
    (by simp [grid.nodes_zero, hy₁0]) (by simp [grid.nodes_last, hy₁1])
    (by simp [tpbvpGridY3_zero, hy₃0]) (by simp [tpbvpGridY3_last, hy₃1])
    hC 1 grid.stepSize_pos grid.stepSize_le (fun k ↦ hbound grid k)

/-! ### 5. Trapezoidal Discretization and Local Truncation Error -/

/-- Trapezoidal discretization `(22a)–(22b)` of the first-order TPBVP on `grid`. -/
@[expose] def IsTrapezoidalSolution {n : ℕ} {g : SampleGrid n} {h : ℝ}
    (grid : DiscretizationGrid g h) (α β : ℝ) (w : ℝ → ℝ)
    (y₁ y₂ y₃ : Fin (grid.numIntervals + 1) → ℝ) (γ : ℝ) : Prop :=
  y₁ 0 = 0 ∧ y₁ (Fin.last grid.numIntervals) = 1 ∧
  y₃ 0 = 0 ∧ y₃ (Fin.last grid.numIntervals) = 0 ∧
  ∀ k : Fin grid.numIntervals,
    y₁ k.succ = y₁ k.castSucc +
      (grid.stepSize k / 2) * (Real.exp (y₂ k.castSucc) + Real.exp (y₂ k.succ)) ∧
    y₂ k.succ = y₂ k.castSucc + (grid.stepSize k / 2) *
      ((if k ∈ grid.sampleIndexSet then y₃ k.castSucc - 1 / α else y₃ k.castSucc) + y₃ k.succ) ∧
    y₃ k.succ = y₃ k.castSucc + (if k ∈ grid.sampleIndexSet then -1 / α else 0) +
      (grid.stepSize k / 2) *
        (rhsF β γ w (y₂ k.castSucc) (grid.nodes k.castSucc) +
          rhsF β γ w (y₂ k.succ) (grid.nodes k.succ))

theorem isTrapezoidalSolution_def {n : ℕ} {g : SampleGrid n} {h : ℝ}
    (grid : DiscretizationGrid g h) (α β : ℝ) (w : ℝ → ℝ)
    (y₁ y₂ y₃ : Fin (grid.numIntervals + 1) → ℝ) (γ : ℝ) :
    IsTrapezoidalSolution grid α β w y₁ y₂ y₃ γ ↔
      y₁ 0 = 0 ∧ y₁ (Fin.last grid.numIntervals) = 1 ∧
      y₃ 0 = 0 ∧ y₃ (Fin.last grid.numIntervals) = 0 ∧
      ∀ k : Fin grid.numIntervals,
        y₁ k.succ = y₁ k.castSucc +
          (grid.stepSize k / 2) * (Real.exp (y₂ k.castSucc) + Real.exp (y₂ k.succ)) ∧
        y₂ k.succ = y₂ k.castSucc + (grid.stepSize k / 2) *
          ((if k ∈ grid.sampleIndexSet then y₃ k.castSucc - 1 / α else y₃ k.castSucc) +
            y₃ k.succ) ∧
        y₃ k.succ = y₃ k.castSucc + (if k ∈ grid.sampleIndexSet then -1 / α else 0) +
          (grid.stepSize k / 2) *
            (rhsF β γ w (y₂ k.castSucc) (grid.nodes k.castSucc) +
              rhsF β γ w (y₂ k.succ) (grid.nodes k.succ)) := Iff.rfl

/-- Residual vector in `ℝ^(3L + 4)` for the trapezoidal discretization `(22a)–(22b)`. -/
@[expose] def trapezoidalResidual {n : ℕ} {g : SampleGrid n} {h : ℝ}
    (grid : DiscretizationGrid g h) (α β : ℝ) (w : ℝ → ℝ)
    (y₁ y₂ y₃ : Fin (grid.numIntervals + 1) → ℝ) (γ : ℝ) :
    Fin (3 * grid.numIntervals + 4) → ℝ :=
  tpbvpResidual
    (fun k ↦ y₁ k.succ - (y₁ k.castSucc +
      (grid.stepSize k / 2) * (Real.exp (y₂ k.castSucc) + Real.exp (y₂ k.succ))))
    (fun k ↦ y₂ k.succ - (y₂ k.castSucc + (grid.stepSize k / 2) *
      ((if k ∈ grid.sampleIndexSet then y₃ k.castSucc - 1 / α else y₃ k.castSucc) + y₃ k.succ)))
    (fun k ↦ y₃ k.succ - (y₃ k.castSucc + (if k ∈ grid.sampleIndexSet then -1 / α else 0) +
      (grid.stepSize k / 2) * (rhsF β γ w (y₂ k.castSucc) (grid.nodes k.castSucc) +
        rhsF β γ w (y₂ k.succ) (grid.nodes k.succ))))
    (y₁ 0) (y₁ (Fin.last grid.numIntervals) - 1) (y₃ 0) (y₃ (Fin.last grid.numIntervals))

/-- The trapezoidal residual vanishes if and only if `(y₁, y₂, y₃, γ)` solves the trapezoidal
scheme. -/
theorem trapezoidalResidual_eq_zero_iff_isTrapezoidalSolution {n : ℕ} {g : SampleGrid n} {h : ℝ}
    (grid : DiscretizationGrid g h) (α β : ℝ) (w : ℝ → ℝ)
    (y₁ y₂ y₃ : Fin (grid.numIntervals + 1) → ℝ) (γ : ℝ) :
    trapezoidalResidual grid α β w y₁ y₂ y₃ γ = 0 ↔
      IsTrapezoidalSolution grid α β w y₁ y₂ y₃ γ := by
  rw [trapezoidalResidual, tpbvpResidual_eq_zero_iff, isTrapezoidalSolution_def]
  simp [sub_eq_zero]

/-- Exact discrete parameter identity along any trapezoidal solution:
`γ = n / α - β² ∑ k, (h_k / 2) ((y₂(s_k) - w(s_k)) + (y₂(s_{k+1}) - w(s_{k+1})))`. -/
theorem gamma_eq_of_isTrapezoidalSolution {n : ℕ} {g : SampleGrid n} {h : ℝ}
    {grid : DiscretizationGrid g h} {α β γ : ℝ} {w : ℝ → ℝ}
    {y₁ y₂ y₃ : Fin (grid.numIntervals + 1) → ℝ}
    (hsol : IsTrapezoidalSolution grid α β w y₁ y₂ y₃ γ) :
    γ = (n : ℝ) / α - β ^ 2 * ∑ k : Fin grid.numIntervals, (grid.stepSize k / 2) *
      ((y₂ k.castSucc - w (grid.nodes k.castSucc)) +
        (y₂ k.succ - w (grid.nodes k.succ))) := by
  rcases hsol with ⟨hy₁0, hy₁1, hy₃0, hy₃1, hstep⟩
  exact gamma_eq_of_discrete _ _ hy₁0 hy₁1 hy₃0 hy₃1 (fun k ↦ (hstep k).1) fun k ↦ by
    have h3 := (hstep k).2.2; rw [rhsF_def, rhsF_def] at h3; linarith

/-- Single-panel trapezoidal error bound `|(∫ x in a..b, f x) - trapezoidalRule f a b| ≤`
`M (b - a)³ / 12` under `HasDerivWithinAt` on `Set.Icc a b`, derived via
`intervalIntegral.abs_integral_sub_trapezoidalRule_le`. -/
theorem abs_integral_sub_trapezoidalRule_le_of_within {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f' (f'' x) (Set.Icc a b) x)
    (hf'' : IntervalIntegrable f'' volume a b)
    (hM : ∀ x ∈ Set.Icc a b, |f'' x| ≤ M) :
    |(∫ x in a..b, f x) - intervalIntegral.trapezoidalRule f a b| ≤ M * (b - a) ^ 3 / 12 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hf_cont : ContinuousOn f (Set.Icc a b) := fun x hx ↦ (hf x hx).continuousWithinAt
    have hf_int : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable_of_Icc hab
    let δ : ℝ := (b - a) / 2
    have hmem : Set.Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hlt))
    let u : ℝ → ℝ := fun ε ↦ a + ε; let v : ℝ → ℝ := fun ε ↦ b - ε
    have hbound : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        |(∫ x in u ε..v ε, f x) - intervalIntegral.trapezoidalRule f (u ε) (v ε)| ≤
          M * (v ε - u ε) ^ 3 / 12 := Filter.Eventually.mono hmem fun ε hε ↦ by
      have huv : u ε ≤ v ε := by dsimp [u, v, δ] at *; linarith [hε.1, hε.2]
      have hsub_Ioo : Set.Icc (u ε) (v ε) ⊆ Set.Ioo a b := fun x hx ↦
        ⟨by dsimp [u] at hx; linarith [hε.1, hx.1], by dsimp [v] at hx; linarith [hε.1, hx.2]⟩
      have hsub_Icc := hsub_Ioo.trans Set.Ioo_subset_Icc_self
      exact intervalIntegral.abs_integral_sub_trapezoidalRule_le huv
        (fun x hx ↦ (hf x (hsub_Icc hx)).hasDerivAt (Icc_mem_nhds (hsub_Ioo hx).1 (hsub_Ioo hx).2))
        (fun x hx ↦ (hf' x (hsub_Icc hx)).hasDerivAt (Icc_mem_nhds (hsub_Ioo hx).1 (hsub_Ioo hx).2))
        (hf''.mono_set (by rw [Set.uIcc_of_le huv, Set.uIcc_of_le hab]; exact hsub_Icc))
        (fun x hx ↦ hM x (hsub_Icc hx))
    have hu_mem : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), u ε ∈ Set.Icc a b :=
      Filter.Eventually.mono hmem fun ε hε ↦ by
        dsimp [u, δ] at *; constructor <;> linarith [hε.1, hε.2]
    have hv_mem : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), v ε ∈ Set.Icc a b :=
      Filter.Eventually.mono hmem fun ε hε ↦ by
        dsimp [v, δ] at *; constructor <;> linarith [hε.1, hε.2]
    have hadd : Continuous (fun ε : ℝ ↦ a + ε) := by fun_prop
    have hsub : Continuous (fun ε : ℝ ↦ b - ε) := by fun_prop
    have hu_lim : Filter.Tendsto u (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin a (Set.Icc a b)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(by simpa using (hadd.continuousAt (x := (0 : ℝ))).tendsto :
        Filter.Tendsto u (nhds (0 : ℝ)) (nhds a)).mono_left nhdsWithin_le_nhds, hu_mem⟩
    have hv_lim : Filter.Tendsto v (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin b (Set.Icc a b)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(by simpa using (hsub.continuousAt (x := (0 : ℝ))).tendsto :
        Filter.Tendsto v (nhds (0 : ℝ)) (nhds b)).mono_left nhdsWithin_le_nhds, hv_mem⟩
    have hF_cont : ContinuousOn (fun t ↦ ∫ x in a..t, f x) (Set.Icc a b) := by
      simpa [Set.uIcc_of_le hab] using
        intervalIntegral.continuousOn_primitive_interval' hf_int Set.left_mem_uIcc
    have h_int_lim : Filter.Tendsto (fun ε ↦ ∫ x in u ε..v ε, f x)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (∫ x in a..b, f x)) := by
      have h_eq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (∫ x in u ε..v ε, f x) = (∫ x in a..v ε, f x) - ∫ x in a..u ε, f x :=
        (hu_mem.and hv_mem).mono fun ε hε ↦ by
          have h1 : IntervalIntegrable f volume a (u ε) :=
            hf_int.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hab ▸ hε.1))
          have h2 : IntervalIntegrable f volume (u ε) (v ε) :=
            hf_int.mono_set (by rw [Set.uIcc_of_le hab]; exact Set.uIcc_subset_Icc hε.1 hε.2)
          linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      refine Filter.Tendsto.congr' (h_eq.mono fun _ h ↦ h.symm) ?_
      simpa [intervalIntegral.integral_same, sub_zero] using
        ((hF_cont b (Set.right_mem_Icc.mpr hab)).tendsto.comp hv_lim).sub
          ((hF_cont a (Set.left_mem_Icc.mpr hab)).tendsto.comp hu_lim)
    have hvu_lim : Filter.Tendsto (fun ε ↦ v ε - u ε)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (b - a)) :=
      (hv_lim.mono_right nhdsWithin_le_nhds).sub (hu_lim.mono_right nhdsWithin_le_nhds)
    have h_trap_lim : Filter.Tendsto (fun ε ↦ intervalIntegral.trapezoidalRule f (u ε) (v ε))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (intervalIntegral.trapezoidalRule f a b)) := by
      have hrule : (fun ε ↦ intervalIntegral.trapezoidalRule f (u ε) (v ε)) =
          fun ε ↦ (v ε - u ε) / 2 * (f (u ε) + f (v ε)) :=
        funext fun ε ↦ intervalIntegral.trapezoidalRule_def f (u ε) (v ε)
      rw [hrule, intervalIntegral.trapezoidalRule_def]
      exact (hvu_lim.div_const 2).mul
        (((hf_cont a (Set.left_mem_Icc.mpr hab)).tendsto.comp hu_lim).add
          ((hf_cont b (Set.right_mem_Icc.mpr hab)).tendsto.comp hv_lim))
    exact le_of_tendsto_of_tendsto (h_int_lim.sub h_trap_lim).abs
      (((hvu_lim.pow 3).const_mul M).div_const 12) hbound

/-- Uniform `O(h_k³)` single-step local truncation error bound for trapezoidal along any
`IsFirstOrderTPBVPSolution` when `w` is `C²` on `[0, 1]`, for both `k ∉ T` and `k ∈ T`. -/
theorem trapezoidal_localTruncationError_le {n : ℕ} {g : SampleGrid n} {α β γ : ℝ}
    {w w' w'' y₁ y₂ : ℝ → ℝ} {y₃Stage : Fin (n + 1) → ℝ → ℝ}
    (hsol : IsFirstOrderTPBVPSolution g α β w y₁ y₂ y₃Stage γ)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w (w' t) (Set.Icc 0 1) t)
    (hw' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w' (w'' t) (Set.Icc 0 1) t)
    (hw'' : ContinuousOn w'' (Set.Icc 0 1)) :
    ∃ C ≥ 0, ∀ {h : ℝ} (grid : DiscretizationGrid g h) (k : Fin grid.numIntervals),
      let h_k := grid.stepSize k; let s_k := grid.nodes k.castSucc; let s_k1 := grid.nodes k.succ
      let y₃k := tpbvpGridY3 g grid y₃Stage k.castSucc
      let y₃k1 := tpbvpGridY3 g grid y₃Stage k.succ
      let y₃Plus := if k ∈ grid.sampleIndexSet then y₃k - 1 / α else y₃k
      |y₁ s_k1 - (y₁ s_k + (h_k / 2) * (Real.exp (y₂ s_k) + Real.exp (y₂ s_k1)))| ≤
        C * h_k ^ 3 ∧
      |y₂ s_k1 - (y₂ s_k + (h_k / 2) * (y₃Plus + y₃k1))| ≤ C * h_k ^ 3 ∧
      |y₃k1 - (y₃k + (if k ∈ grid.sampleIndexSet then -1 / α else 0) +
        (h_k / 2) * (rhsF β γ w (y₂ s_k) s_k + rhsF β γ w (y₂ s_k1) s_k1))| ≤ C * h_k ^ 3 := by
  have hw_cont : ContinuousOn w (Set.Icc 0 1) := fun t ht ↦ (hw t ht).continuousWithinAt
  have hw'_cont : ContinuousOn w' (Set.Icc 0 1) := fun t ht ↦ (hw' t ht).continuousWithinAt
  obtain ⟨M₂, hM₂_nn, Mw, hMw_nn, M₃, _, hy₂w_bound, hM₃⟩ := tpbvp_stage_bounds hsol hw_cont
  obtain ⟨tw1, _, htw1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hw'_cont.abs
  obtain ⟨tw2, _, htw2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hw''.abs
  let Mw1 : ℝ := |w' tw1|; let Mw2 : ℝ := |w'' tw2|; let E₂ : ℝ := Real.exp M₂
  let M_rhs : ℝ := β ^ 2 * (M₂ + Mw) + |γ| * E₂
  let B₁ : ℝ := E₂ * M₃ ^ 2 + E₂ * M_rhs; let B₂ : ℝ := β ^ 2 * (M₃ + Mw1) + |γ| * E₂ * M₃
  let B₃ : ℝ := β ^ 2 * (M_rhs + Mw2) + |γ| * B₁; let B : ℝ := max (max B₁ B₂) B₃
  have hB_nn : 0 ≤ B := le_trans (add_nonneg (mul_nonneg (Real.exp_pos M₂).le (sq_nonneg M₃))
    (mul_nonneg (Real.exp_pos M₂).le (add_nonneg (mul_nonneg (sq_nonneg β)
      (add_nonneg hM₂_nn hMw_nn)) (mul_nonneg (abs_nonneg γ) (Real.exp_pos M₂).le))))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨B / 12, div_nonneg hB_nn (by norm_num), fun {h} grid k ↦ ?_⟩
  rcases hsol with ⟨hy₁_cont, hy₂_cont, hy₃_cont, hy₁_deriv, hy₁0, hy₁1, hy₂_deriv, hy₃_deriv,
    hy₃0, hy₃1, hjump⟩
  have hsol_pack : IsFirstOrderTPBVPSolution g α β w y₁ y₂ y₃Stage γ :=
    ⟨hy₁_cont, hy₂_cont, hy₃_cont, hy₁_deriv, hy₁0, hy₁1, hy₂_deriv, hy₃_deriv, hy₃0, hy₃1, hjump⟩
  obtain ⟨i, hsub⟩ := grid.exists_stage_Icc_subset k
  have hle_k := (grid.isStrictIntervalSubdivision.apply_castSucc_lt_succ k).le
  have hk_unit := hsub.trans (stage_Icc_subset_unit g i)
  obtain ⟨hy1_eq, hy2_eq, hy3_eq⟩ := tpbvp_step_integrals hsol_pack hw_cont hsub
  have hy3_cast := tpbvpGridY3_castSucc_step_eq hsol_pack hsub
  have hy3_succ := tpbvpGridY3_succ_eq y₃Stage hsub
  let sIcc := Set.Icc (grid.nodes k.castSucc) (grid.nodes k.succ)
  have h_exp : ∀ t ∈ sIcc, Real.exp (y₂ t) ≤ E₂ := fun t ht ↦
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hy₂w_bound t (hk_unit ht)).1)
  have h_rhs : ∀ t ∈ sIcc, |rhsF β γ w (y₂ t) t| ≤ M_rhs := fun t ht ↦
    rhsF_abs_le (hy₂w_bound t (hk_unit ht)).1 (hy₂w_bound t (hk_unit ht)).2 (h_exp t ht)
  let g₁' : ℝ → ℝ := fun t ↦ Real.exp (y₂ t) * y₃Stage i t
  let g₁'' : ℝ → ℝ := fun t ↦
    Real.exp (y₂ t) * y₃Stage i t * y₃Stage i t + Real.exp (y₂ t) * rhsF β γ w (y₂ t) t
  let g₂'' : ℝ → ℝ := fun t ↦ β ^ 2 * (y₃Stage i t - w' t) + γ * (Real.exp (y₂ t) * y₃Stage i t)
  let g₃'' : ℝ → ℝ := fun t ↦ β ^ 2 * (rhsF β γ w (y₂ t) t - w'' t) + γ * g₁'' t
  have hy₂_d : ∀ t ∈ sIcc, HasDerivWithinAt y₂ (y₃Stage i t) sIcc t :=
    fun t ht ↦ (hy₂_deriv i t (hsub ht)).mono hsub
  have hy₃_d : ∀ t ∈ sIcc, HasDerivWithinAt (y₃Stage i) (rhsF β γ w (y₂ t) t) sIcc t :=
    fun t ht ↦ (hy₃_deriv i t (hsub ht)).mono hsub
  have hg₁_d : ∀ t ∈ sIcc, HasDerivWithinAt (fun s ↦ Real.exp (y₂ s)) (g₁' t) sIcc t :=
    fun t ht ↦ (hy₂_d t ht).exp
  have hg₁'_d : ∀ t ∈ sIcc, HasDerivWithinAt g₁' (g₁'' t) sIcc t :=
    fun t ht ↦ (hg₁_d t ht).mul (hy₃_d t ht)
  obtain ⟨hg₂'_d, hg₂''_b⟩ := rhsF_hasDerivWithinAt_and_bound hy₂_d
    (fun t ht ↦ (hw t (hk_unit ht)).mono hk_unit) (fun t ht ↦ hM₃ i t (hsub ht))
    (fun t ht ↦ htw1 (hk_unit ht)) h_exp
  have hg₃'_d : ∀ t ∈ sIcc, HasDerivWithinAt g₂'' (g₃'' t) sIcc t := fun t ht ↦
    (((hy₃_d t ht).sub ((hw' t (hk_unit ht)).mono hk_unit)).const_mul (β ^ 2)).add
      ((hg₁'_d t ht).const_mul γ)
  have hy₂_c := hy₂_cont.mono hk_unit; have hy₃_c := (hy₃_cont i).mono hsub
  have hrhs_c : ContinuousOn (fun t ↦ rhsF β γ w (y₂ t) t) sIcc :=
    (@continuousOn_rhsF β γ w y₂ _ hy₂_cont hw_cont).mono hk_unit
  have hg₁''_c : ContinuousOn g₁'' sIcc :=
    (((Real.continuous_exp.comp_continuousOn hy₂_c).mul hy₃_c).mul hy₃_c).add
      ((Real.continuous_exp.comp_continuousOn hy₂_c).mul hrhs_c)
  have hg₂''_c : ContinuousOn g₂'' sIcc :=
    ((hy₃_c.sub (hw'_cont.mono hk_unit)).const_mul (β ^ 2)).add
      (((Real.continuous_exp.comp_continuousOn hy₂_c).mul hy₃_c).const_mul γ)
  have hg₃''_c : ContinuousOn g₃'' sIcc :=
    ((hrhs_c.sub (hw''.mono hk_unit)).const_mul (β ^ 2)).add (hg₁''_c.const_mul γ)
  have hg₁''_b : ∀ t ∈ sIcc, |g₁'' t| ≤ B₁ := fun t ht ↦ by
    have h1 : |g₁'' t| ≤ Real.exp (y₂ t) * |y₃Stage i t| ^ 2 +
        Real.exp (y₂ t) * |rhsF β γ w (y₂ t) t| := by
      simpa [g₁'', sq, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos (y₂ t))] using
        abs_add_le (Real.exp (y₂ t) * y₃Stage i t * y₃Stage i t)
          (Real.exp (y₂ t) * rhsF β γ w (y₂ t) t)
    exact h1.trans (add_le_add
      (mul_le_mul (h_exp t ht) (pow_le_pow_left₀ (abs_nonneg _) (hM₃ i t (hsub ht)) 2)
        (sq_nonneg _) (Real.exp_pos _).le)
      (mul_le_mul (h_exp t ht) (h_rhs t ht) (abs_nonneg _) (Real.exp_pos _).le))
  have hg₃''_b : ∀ t ∈ sIcc, |g₃'' t| ≤ B₃ := fun t ht ↦ by
    have h1 := abs_add_le (β ^ 2 * (rhsF β γ w (y₂ t) t - w'' t)) (γ * g₁'' t)
    rw [abs_mul, abs_of_nonneg (sq_nonneg β), abs_mul] at h1
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (h_rhs t ht) (htw2 (hk_unit ht)))) (sq_nonneg β))
      (mul_le_mul_of_nonneg_left (hg₁''_b t ht) (abs_nonneg γ)))
  have hB_div : B * grid.stepSize k ^ 3 / 12 = B / 12 * grid.stepSize k ^ 3 := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hstep1 := abs_integral_sub_trapezoidalRule_le_of_within (M := B) hle_k hg₁_d hg₁'_d
      (hg₁''_c.intervalIntegrable_of_Icc hle_k)
      (fun t ht ↦ (hg₁''_b t ht).trans (le_trans (le_max_left _ _) (le_max_left _ _)))
    rw [← hy1_eq, intervalIntegral.trapezoidalRule_def, ← grid.stepSize_def k] at hstep1
    simpa [sub_sub_eq_add_sub, sub_add_eq_sub_sub] using hstep1.trans_eq hB_div
  · have hstep2 := abs_integral_sub_trapezoidalRule_le_of_within (M := B) hle_k hy₃_d hg₂'_d
      (hg₂''_c.intervalIntegrable_of_Icc hle_k)
      (fun t ht ↦ (hg₂''_b t ht).trans (le_trans (le_max_right _ _) (le_max_left _ _)))
    rw [← hy2_eq, intervalIntegral.trapezoidalRule_def, ← grid.stepSize_def k,
      ← hy3_cast, ← hy3_succ] at hstep2
    simpa [sub_sub_eq_add_sub, sub_add_eq_sub_sub] using hstep2.trans_eq hB_div
  · have hstep3 := abs_integral_sub_trapezoidalRule_le_of_within (M := B) hle_k hg₂'_d hg₃'_d
      (hg₃''_c.intervalIntegrable_of_Icc hle_k) (fun t ht ↦ (hg₃''_b t ht).trans (le_max_right _ _))
    rw [← hy3_eq, intervalIntegral.trapezoidalRule_def, ← grid.stepSize_def k,
      ← tpbvp_step3_residual_eq hsol_pack hsub] at hstep3
    exact hstep3.trans_eq hB_div

/-- Divided second-order trapezoidal LTE bound `|res| / h_k ≤ C * h_k² ≤ C * h²` and exact
boundary vanishing of `trapezoidalResidual`. -/
theorem trapezoidal_dividedLocalTruncationError_le {n : ℕ} {g : SampleGrid n} {α β γ : ℝ}
    {w w' w'' y₁ y₂ : ℝ → ℝ} {y₃Stage : Fin (n + 1) → ℝ → ℝ}
    (hsol : IsFirstOrderTPBVPSolution g α β w y₁ y₂ y₃Stage γ)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w (w' t) (Set.Icc 0 1) t)
    (hw' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w' (w'' t) (Set.Icc 0 1) t)
    (hw'' : ContinuousOn w'' (Set.Icc 0 1)) :
    ∃ C ≥ 0, ∀ {h : ℝ} (grid : DiscretizationGrid g h),
      let y₁Grid := fun m ↦ y₁ (grid.nodes m); let y₂Grid := fun m ↦ y₂ (grid.nodes m)
      let R := trapezoidalResidual grid α β w y₁Grid y₂Grid (tpbvpGridY3 g grid y₃Stage) γ
      (∀ k : Fin grid.numIntervals,
        let h_k := grid.stepSize k
        |R ⟨k.val, by omega⟩| / h_k ≤ C * h_k ^ 2 ∧ |R ⟨k.val, by omega⟩| / h_k ≤ C * h ^ 2 ∧
        |R ⟨grid.numIntervals + k.val, by omega⟩| / h_k ≤ C * h_k ^ 2 ∧
          |R ⟨grid.numIntervals + k.val, by omega⟩| / h_k ≤ C * h ^ 2 ∧
        |R ⟨2 * grid.numIntervals + k.val, by omega⟩| / h_k ≤ C * h_k ^ 2 ∧
          |R ⟨2 * grid.numIntervals + k.val, by omega⟩| / h_k ≤ C * h ^ 2) ∧
      R ⟨3 * grid.numIntervals, by omega⟩ = 0 ∧ R ⟨3 * grid.numIntervals + 1, by omega⟩ = 0 ∧
      R ⟨3 * grid.numIntervals + 2, by omega⟩ = 0 ∧
      R ⟨3 * grid.numIntervals + 3, by omega⟩ = 0 := by
  obtain ⟨C, hC, hbound⟩ := trapezoidal_localTruncationError_le hsol hw hw' hw''
  rcases hsol with ⟨_, _, _, _, hy₁0, hy₁1, _, _, hy₃0, hy₃1, _⟩
  refine ⟨C, hC, fun {h} grid ↦ ?_⟩
  simpa only [trapezoidalResidual] using tpbvpResidual_divided_aux _ _ _
    (by simp [grid.nodes_zero, hy₁0]) (by simp [grid.nodes_last, hy₁1])
    (by simp [tpbvpGridY3_zero, hy₃0]) (by simp [tpbvpGridY3_last, hy₃1])
    hC 2 grid.stepSize_pos grid.stepSize_le (fun k ↦ hbound grid k)

/-! ### 6. Concrete Closed-Form Non-Vacuity Witnesses -/

/-- Normal reference log-prior `w(t) = -(t - μ)² / (2 σ²)` from Section 1.1. -/
@[expose] def normalReference (μ σ t : ℝ) : ℝ := -(t - μ) ^ 2 / (2 * σ ^ 2)

theorem normalReference_def (μ σ t : ℝ) :
    normalReference μ σ t = -(t - μ) ^ 2 / (2 * σ ^ 2) := rfl

/-- Continuity of `normalReference μ σ`. -/
theorem continuous_normalReference (μ σ : ℝ) : Continuous (normalReference μ σ) := by
  have hfun : normalReference μ σ = fun t ↦ -(t - μ) ^ 2 / (2 * σ ^ 2) :=
    funext (normalReference_def μ σ)
  rw [hfun]; fun_prop

/-- First derivative of `normalReference μ σ`. -/
theorem hasDerivAt_normalReference (μ σ t : ℝ) :
    HasDerivAt (normalReference μ σ) (-(t - μ) / σ ^ 2) t := by
  have hfun : normalReference μ σ = fun s ↦ -(s - μ) ^ 2 / (2 * σ ^ 2) :=
    funext (normalReference_def μ σ)
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ -((s - μ) ^ 2)) (-(2 * (t - μ))) t :=
    ((((hasDerivAt_id t).sub_const μ).pow 2).neg).congr_deriv (by simp only [id_eq]; ring)
  exact (h1.div_const (2 * σ ^ 2)).congr_deriv (by
    rw [neg_div, neg_div, mul_div_mul_left _ _ two_ne_zero])

/-- Second derivative of `normalReference μ σ`. -/
theorem hasDerivAt_normalReference_deriv (μ σ t : ℝ) :
    HasDerivAt (fun s ↦ -(s - μ) / σ ^ 2) (-1 / σ ^ 2) t :=
  ((((hasDerivAt_id t).sub_const μ).neg).div_const (σ ^ 2)).congr_deriv (by ring)

/-- Non-vacuity witness for `IsFirstOrderTPBVPSolution` (`n = 0`, `α = 1`, `β = 0`, `w = 0`,
`y₁ = id`, `y₂ = 0`, `y₃ = 0`, `γ = 0`). -/
theorem isFirstOrderTPBVPSolution_zero :
    IsFirstOrderTPBVPSolution (SampleGrid.uniform 0) 1 0 0 id 0 (fun _ _ ↦ 0) 0 := by
  rw [isFirstOrderTPBVPSolution_def]
  refine ⟨continuousOn_id, continuousOn_const, fun _ ↦ continuousOn_const, ?_, rfl, rfl,
    ?_, ?_, rfl, rfl, fun j ↦ j.elim0⟩
  · intro t _; simpa using (hasDerivAt_id t).hasDerivWithinAt
  · intro _ t _; exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · intro _ t _; change HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (rhsF 0 0 0 0 t) _ t
    simpa [rhsF_def] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt

/-- Canonical 2-interval discretization grid on `SampleGrid.midpointOne` with `h = 1 / 2`. -/
@[expose] def midpointHalfGrid : DiscretizationGrid SampleGrid.midpointOne ((1 : ℝ) / 2) :=
  DiscretizationGrid.ofSampleGrid SampleGrid.midpointOne (by norm_num : (0 : ℝ) < 1 / 2)

private lemma stageSteps_midpointHalf (i : Fin 2) :
    stageSteps SampleGrid.midpointOne ((1 : ℝ) / 2) i = 1 := by
  rw [stageSteps_def, SampleGrid.stageDuration_def, SampleGrid.midpointOne_pts,
    SampleGrid.midpointOne_pts]
  fin_cases i <;> norm_num

/-- `midpointHalfGrid` has `L = 2` subintervals. -/
theorem midpointHalfGrid_numIntervals : midpointHalfGrid.numIntervals = 2 := by
  rw [midpointHalfGrid, DiscretizationGrid.ofSampleGrid_numIntervals]
  simp only [stageSteps_midpointHalf, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Node vector length `L + 1 = 3` for `midpointHalfGrid`. -/
theorem midpointHalfGrid_numIntervals_add_one : midpointHalfGrid.numIntervals + 1 = 3 := by
  rw [midpointHalfGrid_numIntervals]

/-- The unique interior sample index of `midpointHalfGrid` is `1`. -/
theorem midpointHalfGrid_sampleIndex :
    midpointHalfGrid.sampleIndex 0 = ⟨1, by rw [midpointHalfGrid_numIntervals]; decide⟩ := by
  apply Fin.ext
  change ((DiscretizationGrid.ofSampleGrid SampleGrid.midpointOne
      (by norm_num : (0 : ℝ) < 1 / 2)).sampleIndex 0).val = 1
  rw [DiscretizationGrid.ofSampleGrid_sampleIndex_val, stageOffset_def]
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ i.castSucc < (0 : Fin 1).succ.castSucc) =
      {0} := by ext i; fin_cases i <;> simp [Fin.lt_def]
  rw [hfilt, Finset.sum_singleton]; exact stageSteps_midpointHalf 0

/-- The sample index set of `midpointHalfGrid` is `{1}`. -/
theorem midpointHalfGrid_sampleIndexSet :
    midpointHalfGrid.sampleIndexSet = {⟨1, by rw [midpointHalfGrid_numIntervals]; decide⟩} := by
  rw [DiscretizationGrid.sampleIndexSet_def]; ext k; simp [midpointHalfGrid_sampleIndex]

/-- Both intervals of `midpointHalfGrid` have step size `1 / 2`. -/
theorem midpointHalfGrid_stepSize (k : Fin midpointHalfGrid.numIntervals) :
    midpointHalfGrid.stepSize k = 1 / 2 := by
  rw [DiscretizationGrid.stepSize_def]
  have hk_lt : k.val < 2 := by rw [← midpointHalfGrid_numIntervals]; exact k.isLt
  have h1 : midpointHalfGrid.nodes ⟨1, by rw [midpointHalfGrid_numIntervals]; decide⟩ = 1 / 2 := by
    have hcast : (⟨1, by rw [midpointHalfGrid_numIntervals]; decide⟩ :
        Fin (midpointHalfGrid.numIntervals + 1)) = (midpointHalfGrid.sampleIndex 0).castSucc :=
      Fin.ext (by simp [midpointHalfGrid_sampleIndex])
    rw [hcast, midpointHalfGrid.nodes_sampleIndex 0, SampleGrid.midpointOne_samplePt]
  have h2 : midpointHalfGrid.nodes ⟨2, by rw [midpointHalfGrid_numIntervals]; decide⟩ = 1 := by
    have hlast : (⟨2, by rw [midpointHalfGrid_numIntervals]; decide⟩ :
        Fin (midpointHalfGrid.numIntervals + 1)) = Fin.last midpointHalfGrid.numIntervals :=
      Fin.ext (by simp [midpointHalfGrid_numIntervals])
    rw [hlast, midpointHalfGrid.nodes_last]
  interval_cases hk : k.val
  · rw [show k.castSucc = 0 from Fin.ext (by simp [hk]),
      show k.succ = ⟨1, by rw [midpointHalfGrid_numIntervals]; decide⟩ from Fin.ext (by simp [hk]),
      midpointHalfGrid.nodes_zero, h1]; norm_num
  · rw [show k.castSucc = ⟨1, by rw [midpointHalfGrid_numIntervals]; decide⟩ from
        Fin.ext (by simp [hk]),
      show k.succ = ⟨2, by rw [midpointHalfGrid_numIntervals]; decide⟩ from Fin.ext (by simp [hk]),
      h1, h2]; norm_num

private lemma midpointHalfGrid_cases (k : Fin midpointHalfGrid.numIntervals) :
    (k ∉ midpointHalfGrid.sampleIndexSet ∧
      k.castSucc.cast midpointHalfGrid_numIntervals_add_one = (0 : Fin 3) ∧
      k.succ.cast midpointHalfGrid_numIntervals_add_one = (1 : Fin 3)) ∨
    (k ∈ midpointHalfGrid.sampleIndexSet ∧
      k.castSucc.cast midpointHalfGrid_numIntervals_add_one = (1 : Fin 3) ∧
      k.succ.cast midpointHalfGrid_numIntervals_add_one = (2 : Fin 3)) := by
  have hk_lt : k.val < 2 := by rw [← midpointHalfGrid_numIntervals]; exact k.isLt
  interval_cases hk : k.val
  · left; refine ⟨?_, Fin.ext (by simp [hk]), Fin.ext (by simp [hk])⟩
    rw [midpointHalfGrid_sampleIndexSet, Finset.mem_singleton, Fin.ext_iff]; simp [hk]
  · right; refine ⟨?_, Fin.ext (by simp [hk]), Fin.ext (by simp [hk])⟩
    rw [midpointHalfGrid_sampleIndexSet, Finset.mem_singleton, Fin.ext_iff]; simp [hk]

/-- Exact closed-form Euler solution witness on `midpointHalfGrid` (`L = 2`, `α = 1`, `β = 0`,
`w = 0`, `y₁ = ![0, 1/2, 1]`, `y₂ = ![0, 0, -1/4]`, `y₃ = ![0, 1/2, 0]`, `γ = 1`). -/
theorem isEulerSolution_midpointHalf :
    IsEulerSolution midpointHalfGrid 1 0 0
      (![0, (1 : ℝ) / 2, 1] ∘ Fin.cast midpointHalfGrid_numIntervals_add_one)
      (![0, 0, -((1 : ℝ) / 4)] ∘ Fin.cast midpointHalfGrid_numIntervals_add_one)
      (![0, (1 : ℝ) / 2, 0] ∘ Fin.cast midpointHalfGrid_numIntervals_add_one) 1 := by
  rw [isEulerSolution_def]
  have hlast : (Fin.last midpointHalfGrid.numIntervals).cast midpointHalfGrid_numIntervals_add_one =
      (2 : Fin 3) := Fin.ext (by simp)
  refine ⟨by simp, by simp [hlast], by simp, by simp [hlast], fun k ↦ ?_⟩
  rcases midpointHalfGrid_cases k with ⟨hk, hkc, hks⟩ | ⟨hk, hkc, hks⟩ <;>
    (simp only [midpointHalfGrid_stepSize k, hk, ↓reduceIte, Function.comp_apply, hkc, hks,
      rhsF_beta_zero]; norm_num)

/-- Exact closed-form trapezoidal solution witness on `midpointHalfGrid` (`L = 2`, `α = 1`,
`β = 0`, `w = 0`, `c = log (2 / (1 + exp (1/8)))`, `y₁ = ![0, 1/2, 1]`, `y₂ = ![c, c + 1/8, c]`,
`y₃ = ![0, 1/2, 0]`, `γ = 1`). -/
theorem isTrapezoidalSolution_midpointHalf :
    let c : ℝ := Real.log (2 / (1 + Real.exp ((1 : ℝ) / 8)))
    IsTrapezoidalSolution midpointHalfGrid 1 0 0
      (![0, (1 : ℝ) / 2, 1] ∘ Fin.cast midpointHalfGrid_numIntervals_add_one)
      (![c, c + (1 : ℝ) / 8, c] ∘ Fin.cast midpointHalfGrid_numIntervals_add_one)
      (![0, (1 : ℝ) / 2, 0] ∘ Fin.cast midpointHalfGrid_numIntervals_add_one) 1 := by
  intro c; rw [isTrapezoidalSolution_def]
  have hpos : 0 < 1 + Real.exp ((1 : ℝ) / 8) := by positivity
  have hexp_sum : Real.exp c + Real.exp (c + (1 : ℝ) / 8) = 2 := by
    rw [Real.exp_add, Real.exp_log (div_pos two_pos hpos)]; field_simp [hpos.ne']
  have hexp_sum' : Real.exp (c + (1 : ℝ) / 8) + Real.exp c = 2 := by rw [add_comm, hexp_sum]
  have hlast : (Fin.last midpointHalfGrid.numIntervals).cast midpointHalfGrid_numIntervals_add_one =
      (2 : Fin 3) := Fin.ext (by simp)
  refine ⟨by simp, by simp [hlast], by simp, by simp [hlast], fun k ↦ ?_⟩
  rcases midpointHalfGrid_cases k with ⟨hk, hkc, hks⟩ | ⟨hk, hkc, hks⟩ <;>
    (simp only [midpointHalfGrid_stepSize k, hk, ↓reduceIte, Function.comp_apply, hkc, hks,
      rhsF_beta_zero]; norm_num [hexp_sum, hexp_sum'])

end Papers.arxiv_2510_00835
