module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiujiang Jin, Aryan Mokhtari,
   "Affine-Invariant Global Non-Asymptotic Convergence Analysis of BFGS under Self-Concordance",
   arXiv:2507.00361v2, https://arxiv.org/abs/2507.00361. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00361.Defs
public import Papers.arxiv_2507_00361.LinearConvergence
public import Papers.arxiv_2507_00361.SuperlinearConvergence
public import Papers.arxiv_2507_00361.LineSearchComplexity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Iteration Complexity Bounds and Non-Quadratic Joint Non-Vacuity

Formalizes Section 5 (Iteration Complexity) and Appendix D of
`arXiv:2507.00361v2`, together with a genuinely non-quadratic two-dimensional joint non-vacuity
witness on `EuclideanSpace ℝ (Fin 2)`:

1. **Superlinear threshold equation (`main.tex:1135-1150`)**:
   existence and uniqueness of the solution `T_* > Ω` to `T_* log(T_* / Ω) = log(1 / ε)`
   (`exists_unique_superlinear_threshold`), matching both intermediate inequalities
   `T_* ≥ (Ω + √(Ω² + 4 Ω log(1 / ε))) / 2` and
   `T_* ≤ log(1 / ε) / log(1 / 2 + √(1 / 4 + log(1 / ε) / Ω))`, and the monotone sufficiency
   bound `(Ω / t) ^ t ≤ ε` for all `t ≥ T₃(Ω, ε)` (`div_pow_le_of_superlinearComplexityBound_le`).
2. **Global iteration complexity bounds `T₁`, `T₂`, `T₃`, and `min {T₁, T₂, T₃}`**:
   explicit non-asymptotic bounds derived from Theorems 3.1, 3.2, and 4.1 in both relative
   (`(f(x_t) - f(x_*)) / (f(x_0) - f(x_*)) ≤ ε`) and absolute (`f(x_t) - f(x_*) ≤ ε`) accuracy
   forms, plus scaled-identity specializations `B₀ = a • 1` (`a > 0`) expressed in terms of `Δ₁`
   and `Δ₂`.
3. **Non-quadratic two-dimensional joint non-vacuity witness**:
   `logCoshQuad2D x = log(exp(x₀) + exp(-x₀)) + (1/2)(x₀² + x₁²)` on `EuclideanSpace ℝ (Fin 2)`
   with non-constant Hessian (`∇²f(0) ≠ ∇²f(1, 1)`), non-identity `B₀ = diag(3, 1/2)`, and
   executable Armijo–Wolfe log-bisection BFGS trajectory `bfgsLogBisectionTraj`, simultaneously
   inhabiting all standing hypotheses of Theorems 3.1, 3.2, 4.1, Proposition E.1, repaired
   Proposition 5.1, and the iteration complexity bounds.

## Main declarations

* `Papers.arxiv_2507_00361.superlinearOmega`,
  `Papers.arxiv_2507_00361.superlinearComplexityBound`,
  `Papers.arxiv_2507_00361.iterComplexityT1`, `Papers.arxiv_2507_00361.iterComplexityT2`,
  `Papers.arxiv_2507_00361.iterComplexityT3`, `Papers.arxiv_2507_00361.iterComplexityMin`.
* `Papers.arxiv_2507_00361.exists_unique_superlinear_threshold`,
  `Papers.arxiv_2507_00361.div_pow_le_of_superlinearComplexityBound_le`.
* `Papers.arxiv_2507_00361.iteration_complexity_T1`,
  `Papers.arxiv_2507_00361.iteration_complexity_T2`,
  `Papers.arxiv_2507_00361.iteration_complexity_T3`,
  `Papers.arxiv_2507_00361.iteration_complexity_min`,
  `Papers.arxiv_2507_00361.iteration_complexity_min_abs`.
* `Papers.arxiv_2507_00361.coro_iteration_complexity_T1`,
  `Papers.arxiv_2507_00361.coro_iteration_complexity_T2`,
  `Papers.arxiv_2507_00361.coro_iteration_complexity_T3`,
  `Papers.arxiv_2507_00361.coro_iteration_complexity_min`.
* `Papers.arxiv_2507_00361.logCoshQuad2D`,
  `Papers.arxiv_2507_00361.nonQuadratic_joint_nonvacuity_2D`.

## Source correspondence

Read against `main.tex` (`arXiv:2507.00361v2`):

* Section 5 (`\label{sec:complexity}`, lines 403–423) and Appendix D
  (`\label{proof_of_complexity}`, equations `\label{complexity_1}`, lines 1117–1155):
  `exists_unique_superlinear_threshold`,
  `iteration_complexity_T1`, `iteration_complexity_T2`, `iteration_complexity_T3`,
  `iteration_complexity_min`, `iteration_complexity_min_abs`, and `coro_iteration_complexity_*`.

## Formalization notes

None in this module.
-/

public section

open Filter InnerProductSpace Set
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2507_00361

/-! ### 1. Superlinear Threshold Inversion (Appendix D, `main.tex:1135-1150`) -/

section SuperlinearThreshold

/-- Explicit superlinear iteration complexity formula from Appendix D:
`log(1 / ε) / log(1 / 2 + √(1 / 4 + log(1 / ε) / Ω))`. -/
noncomputable def superlinearComplexityBound (Ω ε : ℝ) : ℝ :=
  Real.log (1 / ε) / Real.log (1 / 2 + Real.sqrt (1 / 4 + Real.log (1 / ε) / Ω))

theorem superlinearComplexityBound_def (Ω ε : ℝ) :
    superlinearComplexityBound Ω ε =
      Real.log (1 / ε) / Real.log (1 / 2 + Real.sqrt (1 / 4 + Real.log (1 / ε) / Ω)) := by rfl

private lemma one_lt_half_add_sqrt_quarter_add {u : ℝ} (hu : 0 < u) :
    1 < 1 / 2 + Real.sqrt (1 / 4 + u) := by
  have hsq : (1 / 2 : ℝ) < Real.sqrt (1 / 4 + u) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  linarith

private lemma strictMonoOn_mul_log_div {Ω : ℝ} (hΩ : 0 < Ω) :
    StrictMonoOn (fun T : ℝ ↦ T * Real.log (T / Ω)) (Set.Ici Ω) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := hΩ.trans_le ha
  have hb_pos : 0 < b := ha_pos.trans hab
  have ha_div : 1 ≤ a / Ω := (one_le_div hΩ).mpr ha
  have hlog_nn : 0 ≤ Real.log (a / Ω) := Real.log_nonneg ha_div
  have hlog_lt : Real.log (a / Ω) < Real.log (b / Ω) :=
    Real.log_lt_log (div_pos ha_pos hΩ) (div_lt_div_of_pos_right hab hΩ)
  calc a * Real.log (a / Ω)
      ≤ b * Real.log (a / Ω) := mul_le_mul_of_nonneg_right hab.le hlog_nn
    _ < b * Real.log (b / Ω) := mul_lt_mul_of_pos_left hlog_lt hb_pos

private lemma threshold_bounds_of_eq {Ω ε T : ℝ} (hΩ : 0 < Ω) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hT : Ω < T) (heq : T * Real.log (T / Ω) = Real.log (1 / ε)) :
    (Ω + Real.sqrt (Ω ^ 2 + 4 * Ω * Real.log (1 / ε))) / 2 ≤ T ∧
      T ≤ superlinearComplexityBound Ω ε := by
  have hL : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε0 hε1)
  have hT_pos : 0 < T := hΩ.trans hT
  have hlog_le : Real.log (T / Ω) ≤ T / Ω - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hT_pos hΩ)
  have hquad : Real.log (1 / ε) ≤ T * (T / Ω - 1) := by
    rw [← heq]; exact mul_le_mul_of_nonneg_left hlog_le hT_pos.le
  have hdisc_nn : 0 ≤ Ω ^ 2 + 4 * Ω * Real.log (1 / ε) := by positivity
  have hsq : Ω ^ 2 + 4 * Ω * Real.log (1 / ε) ≤ (2 * T - Ω) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 4 * Ω)
    have hrew : 4 * Ω * (T * (T / Ω - 1)) = (2 * T - Ω) ^ 2 - Ω ^ 2 := by
      field_simp [hΩ.ne']; ring
    linarith
  have hsqrt_le : Real.sqrt (Ω ^ 2 + 4 * Ω * Real.log (1 / ε)) ≤ 2 * T - Ω := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * T - Ω)]
    exact Real.sqrt_le_sqrt hsq
  have hlower : (Ω + Real.sqrt (Ω ^ 2 + 4 * Ω * Real.log (1 / ε))) / 2 ≤ T := by linarith
  have hratio : 1 / 2 + Real.sqrt (1 / 4 + Real.log (1 / ε) / Ω) ≤ T / Ω := by
    have hsqrt_div : Real.sqrt (1 / 4 + Real.log (1 / ε) / Ω) =
        Real.sqrt (Ω ^ 2 + 4 * Ω * Real.log (1 / ε)) / (2 * Ω) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Ω), ← Real.sqrt_div hdisc_nn]
      congr 1; field_simp [hΩ.ne']; ring
    rw [hsqrt_div]
    calc 1 / 2 + Real.sqrt (Ω ^ 2 + 4 * Ω * Real.log (1 / ε)) / (2 * Ω)
        = (Ω + Real.sqrt (Ω ^ 2 + 4 * Ω * Real.log (1 / ε))) / 2 / Ω := by
            field_simp [hΩ.ne']
      _ ≤ T / Ω := div_le_div_of_nonneg_right hlower hΩ.le
  have hu_pos : 0 < Real.log (1 / ε) / Ω := div_pos hL hΩ
  have h1_lt : 1 < 1 / 2 + Real.sqrt (1 / 4 + Real.log (1 / ε) / Ω) :=
    one_lt_half_add_sqrt_quarter_add hu_pos
  have hlog_pos : 0 < Real.log (1 / 2 + Real.sqrt (1 / 4 + Real.log (1 / ε) / Ω)) :=
    Real.log_pos h1_lt
  have hlog_ge : Real.log (1 / 2 + Real.sqrt (1 / 4 + Real.log (1 / ε) / Ω)) ≤
      Real.log (T / Ω) :=
    Real.log_le_log (by linarith) hratio
  have hupper : T ≤ superlinearComplexityBound Ω ε := by
    rw [superlinearComplexityBound_def, le_div_iff₀ hlog_pos]
    calc T * Real.log (1 / 2 + Real.sqrt (1 / 4 + Real.log (1 / ε) / Ω))
        ≤ T * Real.log (T / Ω) := mul_le_mul_of_nonneg_left hlog_ge hT_pos.le
      _ = Real.log (1 / ε) := heq
  exact ⟨hlower, hupper⟩

/-- **Appendix D threshold derivation (`main.tex:1135-1150`)**: for any `Ω > 0` and `0 < ε < 1`,
there exists a unique `T_* > Ω` solving `T_* log(T_* / Ω) = log(1 / ε)` (equivalently
`(Ω / T_*) ^ T_* = ε`), and it satisfies
`(Ω + √(Ω² + 4 Ω log(1 / ε))) / 2 ≤ T_* ≤ superlinearComplexityBound Ω ε`. -/
theorem exists_unique_superlinear_threshold {Ω ε : ℝ} (hΩ : 0 < Ω) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃! T : ℝ, Ω < T ∧ T * Real.log (T / Ω) = Real.log (1 / ε) ∧
      (Ω + Real.sqrt (Ω ^ 2 + 4 * Ω * Real.log (1 / ε))) / 2 ≤ T ∧
      T ≤ superlinearComplexityBound Ω ε := by
  have hL : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε0 hε1)
  let φ : ℝ → ℝ := fun T ↦ T * Real.log (T / Ω)
  have hφ_cont : ContinuousOn φ (Set.Ici Ω) := by
    refine continuousOn_id.mul (ContinuousOn.log (continuousOn_id.div_const Ω) ?_)
    intro T hT; exact (div_pos (hΩ.trans_le hT) hΩ).ne'
  let R : ℝ := max (Real.exp 1 * Ω) (Real.log (1 / ε) + Ω)
  have hΩ_le_R : Ω ≤ R := (by linarith : Ω ≤ Real.log (1 / ε) + Ω).trans (le_max_right _ _)
  have hφ_Ω : φ Ω = 0 := by simp [φ, div_self hΩ.ne']
  have hφ_R : Real.log (1 / ε) ≤ φ R := by
    have hR_ge1 : Real.exp 1 * Ω ≤ R := le_max_left _ _
    have hR_ge2 : Real.log (1 / ε) ≤ R := by
      have hmax := le_max_right (Real.exp 1 * Ω) (Real.log (1 / ε) + Ω)
      linarith
    have hlog_ge1 : 1 ≤ Real.log (R / Ω) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hΩ).mpr hR_ge1)
    dsimp only [φ]
    nlinarith [hL]
  have hmem : Real.log (1 / ε) ∈ Set.Icc (φ Ω) (φ R) := ⟨by linarith, hφ_R⟩
  obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc hΩ_le_R
    (hφ_cont.mono (Set.Icc_subset_Ici_self)) hmem
  have hΩ_lt_T : Ω < T := by
    rcases eq_or_lt_of_le hT_mem.1 with rfl | hlt
    · rw [hφ_Ω] at hT_eq; linarith
    · exact hlt
  have hbnd := threshold_bounds_of_eq hΩ hε0 hε1 hΩ_lt_T hT_eq
  refine ⟨T, ⟨hΩ_lt_T, hT_eq, hbnd.1, hbnd.2⟩, fun T' hT' ↦ ?_⟩
  exact (strictMonoOn_mul_log_div hΩ).injOn hT'.1.le hΩ_lt_T.le (hT'.2.1.trans hT_eq.symm)

/-- For any `Ω > 0`, `0 < ε < 1`, and `t : ℕ` with `superlinearComplexityBound Ω ε ≤ t`,
we have `(Ω / t) ^ t ≤ ε`. -/
theorem div_pow_le_of_superlinearComplexityBound_le {Ω ε : ℝ} (hΩ : 0 < Ω) (hε0 : 0 < ε)
    (hε1 : ε < 1) {t : ℕ} (ht : superlinearComplexityBound Ω ε ≤ t) :
    (Ω / (t : ℝ)) ^ t ≤ ε := by
  obtain ⟨T, ⟨hΩ_lt_T, hT_eq, _, hT_le⟩, _⟩ := exists_unique_superlinear_threshold hΩ hε0 hε1
  have hT_le_t : T ≤ (t : ℝ) := hT_le.trans ht
  have hΩ_lt_t : Ω < (t : ℝ) := hΩ_lt_T.trans_le hT_le_t
  have ht_pos : (0 : ℝ) < t := hΩ.trans hΩ_lt_t
  have hmono : Real.log (1 / ε) ≤ (t : ℝ) * Real.log ((t : ℝ) / Ω) := by
    rw [← hT_eq]
    exact (strictMonoOn_mul_log_div hΩ).monotoneOn hΩ_lt_T.le hΩ_lt_t.le hT_le_t
  have hlog_neg : Real.log ((Ω / (t : ℝ)) ^ t) ≤ Real.log ε := by
    rw [Real.log_pow, Real.log_div hΩ.ne' ht_pos.ne']
    have h1 : Real.log ((t : ℝ) / Ω) = Real.log t - Real.log Ω :=
      Real.log_div ht_pos.ne' hΩ.ne'
    have h2 : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    rw [h1, h2] at hmono
    linarith
  exact (Real.log_le_log_iff (pow_pos (div_pos hΩ ht_pos) t) hε0).mp hlog_neg

end SuperlinearThreshold

/-! ### 2. Global Iteration Complexity Bounds (Section 5 and Appendix D) -/

section IterationComplexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Effective superlinear numerator `Ω` from Theorem 4.1:
`δ₆ t₀ + δ₇ Ψ(B̃₀) + δ₈ D₀ (Ψ(B̄₀) + 3(1 + D₀)² / (α (1 - β)))`. -/
noncomputable def superlinearOmega (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) : ℝ :=
  delta6 α β * t0Threshold f M α β x_star x0 B0 +
    delta7 α β * potentialPsi (tildeB0 f x_star B0) +
    delta8 α β * scaledGap f M x_star x0 *
      (potentialPsi (barB0 f M x_star x0 B0) +
        3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β)))

theorem superlinearOmega_def (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) :
    superlinearOmega f M α β x_star x0 B0 =
      delta6 α β * t0Threshold f M α β x_star x0 B0 +
        delta7 α β * potentialPsi (tildeB0 f x_star B0) +
        delta8 α β * scaledGap f M x_star x0 *
          (potentialPsi (barB0 f M x_star x0 B0) +
            3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β))) := by rfl

/-- First global linear iteration complexity bound `T₁`. -/
noncomputable def iterComplexityT1 (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) (ε : ℝ) : ℝ :=
  max (potentialPsi (barB0 f M x_star x0 B0))
    (3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β)) * Real.log (1 / ε))

theorem iterComplexityT1_def (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) (ε : ℝ) :
    iterComplexityT1 f M α β x_star x0 B0 ε =
      max (potentialPsi (barB0 f M x_star x0 B0))
        (3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β)) * Real.log (1 / ε)) := by rfl

/-- Second global linear iteration complexity bound `T₂`. -/
noncomputable def iterComplexityT2 (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) (ε : ℝ) : ℝ :=
  max (potentialPsi (tildeB0 f x_star B0) +
      3 * scaledGap f M x_star x0 *
        (potentialPsi (barB0 f M x_star x0 B0) +
          3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β))))
    (3 / (2 * α * (1 - β)) * Real.log (1 / ε))

theorem iterComplexityT2_def (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) (ε : ℝ) :
    iterComplexityT2 f M α β x_star x0 B0 ε =
      max (potentialPsi (tildeB0 f x_star B0) +
          3 * scaledGap f M x_star x0 *
            (potentialPsi (barB0 f M x_star x0 B0) +
              3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β))))
        (3 / (2 * α * (1 - β)) * Real.log (1 / ε)) := by rfl

/-- Third (superlinear) iteration complexity bound `T₃`. -/
noncomputable def iterComplexityT3 (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) (ε : ℝ) : ℝ :=
  superlinearComplexityBound (superlinearOmega f M α β x_star x0 B0) ε

theorem iterComplexityT3_def (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) (ε : ℝ) :
    iterComplexityT3 f M α β x_star x0 B0 ε =
      superlinearComplexityBound (superlinearOmega f M α β x_star x0 B0) ε := by rfl

/-- Overall iteration complexity `T = min {T₁, T₂, T₃}` (Section 5, `main.tex:414`). -/
noncomputable def iterComplexityMin (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) (ε : ℝ) : ℝ :=
  min (iterComplexityT1 f M α β x_star x0 B0 ε)
    (min (iterComplexityT2 f M α β x_star x0 B0 ε)
      (iterComplexityT3 f M α β x_star x0 B0 ε))

theorem iterComplexityMin_def (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (B0 : Matrix ι ι ℝ) (ε : ℝ) :
    iterComplexityMin f M α β x_star x0 B0 ε =
      min (iterComplexityT1 f M α β x_star x0 B0 ε)
        (min (iterComplexityT2 f M α β x_star x0 B0 ε)
          (iterComplexityT3 f M α β x_star x0 B0 ε)) := by rfl

private lemma one_sub_pow_le_of_log_le {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hε0 : 0 < ε) {t : ℕ} (ht : r⁻¹ * Real.log (1 / ε) ≤ t) :
    (1 - r) ^ t ≤ ε := by
  have h1 : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
  have h2 : (1 - r) ^ t ≤ Real.exp (-(t : ℝ) * r) := by
    calc (1 - r) ^ t ≤ (Real.exp (-r)) ^ t := pow_le_pow_left₀ (by linarith) h1 t
      _ = Real.exp (-(t : ℝ) * r) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.log (1 / ε) ≤ (t : ℝ) * r := by
    have hmul := mul_le_mul_of_nonneg_left ht hr0.le
    rw [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul] at hmul
    linarith
  have h4 : -(t : ℝ) * r ≤ Real.log ε := by
    rw [one_div, Real.log_inv] at h3; linarith
  exact h2.trans ((Real.exp_le_exp.mpr h4).trans_eq (Real.exp_log hε0))

/-- **Section 5 / Appendix D**: if `t ≥ T₁(ε)`, then
`(f(x_t) - f(x_*)) / (f(x_0) - f(x_*)) ≤ ε`. -/
theorem iteration_complexity_T1 {f : EuclideanSpace ℝ ι → ℝ} {M α β ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    (hε : 0 < ε) {t : ℕ} (ht : iterComplexityT1 f M α β x_star (x 0) (B 0) ε ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤ ε := by
  rw [iterComplexityT1_def, max_le_iff] at ht
  have hrate := first_linear_rate_simplified hf hx_star htraj hα.le hβ hβ1 hB0 ht.1
  set D0 : ℝ := scaledGap f M x_star (x 0)
  have hD0 : 0 ≤ D0 := scaledGap_nonneg f M x_star (x 0)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  set r : ℝ := α * (1 - β) / (3 * (1 + D0) ^ 2)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hr_inv : r⁻¹ = 3 * (1 + D0) ^ 2 / (α * (1 - β)) := by
    dsimp [r]; rw [inv_div]
  exact hrate.trans (one_sub_pow_le_of_log_le hr0 hr1 hε (by rw [hr_inv]; exact ht.2))

/-- **Section 5 / Appendix D**: if `t ≥ T₂(ε)`, then
`(f(x_t) - f(x_*)) / (f(x_0) - f(x_*)) ≤ ε`. -/
theorem iteration_complexity_T2 {f : EuclideanSpace ℝ ι → ℝ} {M α β ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    (hε : 0 < ε) {t : ℕ} (ht : iterComplexityT2 f M α β x_star (x 0) (B 0) ε ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤ ε := by
  rw [iterComplexityT2_def, max_le_iff] at ht
  have hrate := second_linear_rate hf hx_star htraj hα hβ hβ1 hα2 hB0 ht.1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  set r : ℝ := 2 * α * (1 - β) / 3
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    dsimp [r]; nlinarith
  have hr_inv : r⁻¹ = 3 / (2 * α * (1 - β)) := by dsimp [r]; rw [inv_div]
  exact hrate.trans (one_sub_pow_le_of_log_le hr0 hr1 hε (by rw [hr_inv]; exact ht.2))

private lemma superlinearOmega_nonneg {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star x0 : EuclideanSpace ℝ ι} {B0 : Matrix ι ι ℝ} (hB0 : B0.PosDef)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) :
    0 ≤ superlinearOmega f M α β x_star x0 B0 := by
  have hβ0 : 0 < β := hα.trans hβ
  have h6 := delta6_pos hα hα2 hβ0 hβ1
  have h7 := delta7_pos hα hα2 hβ0 hβ1
  have h8 := delta8_pos hα hα2 hβ0 hβ1
  have ht0 := t0Threshold_nonneg hf α β x_star x0 hB0
  have hD0 := scaledGap_nonneg f M x_star x0
  have hψt := potentialPsi_nonneg (posDef_tildeB0 hf x_star hB0)
  have hψb := potentialPsi_nonneg (posDef_barB0 hf x_star x0 hB0)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  rw [superlinearOmega_def]
  positivity

/-- **Section 5 / Appendix D**: for `0 < ε < 1` and `t ≥ T₃(ε)`
(with `1 ≤ t` when `Ω = 0`), `(f(x_t) - f(x_*)) / (f(x_0) - f(x_*)) ≤ ε`. -/
theorem iteration_complexity_T3 {f : EuclideanSpace ℝ ι → ℝ} {M α β ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hunit : IsUnitStepFirst f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    (hε0 : 0 < ε) (hε1 : ε < 1) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : iterComplexityT3 f M α β x_star (x 0) (B 0) ε ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤ ε := by
  have hrate := superlinear_rate hf hx_star htraj hunit hα hβ hβ1 hα2 hB0 t
  set Ω : ℝ := superlinearOmega f M α β x_star (x 0) (B 0)
  have hΩ_nn : 0 ≤ Ω := superlinearOmega_nonneg hf hB0 hα hβ hβ1 hα2
  have hrate' : (f (x t) - f x_star) / (f (x 0) - f x_star) ≤ (Ω / (t : ℝ)) ^ t := by
    simpa only [Ω, superlinearOmega_def] using hrate
  rcases eq_or_lt_of_le hΩ_nn with hΩ0 | hΩ_pos
  · rw [← hΩ0, zero_div, zero_pow (by omega : t ≠ 0)] at hrate'
    exact hrate'.trans hε0.le
  · rw [iterComplexityT3_def] at ht
    exact hrate'.trans (div_pow_le_of_superlinearComplexityBound_le hΩ_pos hε0 hε1 ht)

/-- **Section 5 (`T = min {T₁, T₂, T₃}`)**: for `0 < ε < 1` and `1 ≤ t`, if `t ≥ min {T₁, T₂, T₃}`
then `(f(x_t) - f(x_*)) / (f(x_0) - f(x_*)) ≤ ε`. -/
theorem iteration_complexity_min {f : EuclideanSpace ℝ ι → ℝ} {M α β ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hunit : IsUnitStepFirst f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    (hε0 : 0 < ε) (hε1 : ε < 1) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : iterComplexityMin f M α β x_star (x 0) (B 0) ε ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤ ε := by
  rw [iterComplexityMin_def, min_le_iff, min_le_iff] at ht
  rcases ht with h1 | h2 | h3
  · exact iteration_complexity_T1 hf hx_star htraj hα hβ hβ1 hB0 hε0 h1
  · exact iteration_complexity_T2 hf hx_star htraj hα hβ hβ1 hα2 hB0 hε0 h2
  · exact iteration_complexity_T3 hf hx_star htraj hunit hα hβ hβ1 hα2 hB0 hε0 hε1 ht1 h3

/-- **Section 5 (absolute accuracy form, `main.tex:404`)**: for `0 < ε < f(x_0) - f(x_*)` and
`1 ≤ t`, if `iterComplexityMin f M α β x_star (x 0) (B 0) (ε / (f(x_0) - f(x_*))) ≤ t` then
`f(x_t) - f(x_*) ≤ ε`. -/
theorem iteration_complexity_min_abs {f : EuclideanSpace ℝ ι → ℝ} {M α β ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hunit : IsUnitStepFirst f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (hB0 : (B 0).PosDef)
    (hε0 : 0 < ε) (hε_lt : ε < f (x 0) - f x_star) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : iterComplexityMin f M α β x_star (x 0) (B 0) (ε / (f (x 0) - f x_star)) ≤ t) :
    f (x t) - f x_star ≤ ε := by
  have hC0_pos : 0 < f (x 0) - f x_star := hε0.trans hε_lt
  have hrel := iteration_complexity_min hf hx_star htraj hunit hα hβ hβ1 hα2 hB0
    (div_pos hε0 hC0_pos) ((div_lt_one hC0_pos).mpr hε_lt) ht1 ht
  exact ((div_le_iff₀ hC0_pos).mp hrel).trans_eq (div_mul_cancel₀ ε hC0_pos.ne')

/-! ### 3. Scaled-Identity Specializations (`B₀ = a • 1`, `main.tex:416-422, 1155`) -/

/-- Scaled-identity superlinear numerator `Ω(a I)` with `Δ₁` and `Δ₂`. -/
noncomputable def superlinearOmegaInit (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (a : ℝ) : ℝ :=
  delta6 α β * t0Threshold f M α β x_star x0 (a • (1 : Matrix ι ι ℝ)) +
    delta7 α β * delta2Init f x_star a +
    delta8 α β * scaledGap f M x_star x0 *
      (delta1Init f M x_star x0 a +
        3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β)))

theorem superlinearOmegaInit_def (f : EuclideanSpace ℝ ι → ℝ) (M α β : ℝ)
    (x_star x0 : EuclideanSpace ℝ ι) (a : ℝ) :
    superlinearOmegaInit f M α β x_star x0 a =
      delta6 α β * t0Threshold f M α β x_star x0 (a • (1 : Matrix ι ι ℝ)) +
        delta7 α β * delta2Init f x_star a +
        delta8 α β * scaledGap f M x_star x0 *
          (delta1Init f M x_star x0 a +
            3 * (1 + scaledGap f M x_star x0) ^ 2 / (α * (1 - β))) := by rfl

theorem superlinearOmega_smul_one {f : EuclideanSpace ℝ ι → ℝ} (M α β : ℝ)
    {x_star : EuclideanSpace ℝ ι} (hH : (Optimization.hessianMat f x_star).PosDef)
    (x0 : EuclideanSpace ℝ ι) (a : ℝ) :
    superlinearOmega f M α β x_star x0 (a • (1 : Matrix ι ι ℝ)) =
      superlinearOmegaInit f M α β x_star x0 a := by
  have hψ := potentialPsi_tildeB0_and_barB0_smul_one (M := M) (x0 := x0) hH a
  rw [superlinearOmega_def, superlinearOmegaInit_def, hψ.1, hψ.2]

/-- Scaled-identity specialization of `T₁` (`main.tex:419`). -/
theorem coro_iteration_complexity_T1 {f : EuclideanSpace ℝ ι → ℝ} {M α β a ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (ha : 0 < a)
    (hB0 : B 0 = a • (1 : Matrix ι ι ℝ)) (hε : 0 < ε) {t : ℕ}
    (ht : max (delta1Init f M x_star (x 0) a)
      (3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β)) * Real.log (1 / ε)) ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤ ε := by
  have hB0_pos : (B 0).PosDef := by rw [hB0]; exact Matrix.PosDef.one.smul ha
  have hψ := (potentialPsi_tildeB0_and_barB0_smul_one (M := M) (x0 := x 0)
    (hf.posDef_hessianMat x_star) a).2
  exact iteration_complexity_T1 hf hx_star htraj hα hβ hβ1 hB0_pos hε
    (by rwa [iterComplexityT1_def, hB0, hψ])

/-- Scaled-identity specialization of `T₂` (`main.tex:419`). -/
theorem coro_iteration_complexity_T2 {f : EuclideanSpace ℝ ι → ℝ} {M α β a ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (ha : 0 < a)
    (hB0 : B 0 = a • (1 : Matrix ι ι ℝ)) (hε : 0 < ε) {t : ℕ}
    (ht : max (delta2Init f x_star a +
        3 * scaledGap f M x_star (x 0) *
          (delta1Init f M x_star (x 0) a +
            3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β))))
      (3 / (2 * α * (1 - β)) * Real.log (1 / ε)) ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤ ε := by
  have hB0_pos : (B 0).PosDef := by rw [hB0]; exact Matrix.PosDef.one.smul ha
  have hψ := potentialPsi_tildeB0_and_barB0_smul_one (M := M) (x0 := x 0)
    (hf.posDef_hessianMat x_star) a
  exact iteration_complexity_T2 hf hx_star htraj hα hβ hβ1 hα2 hB0_pos hε
    (by rwa [iterComplexityT2_def, hB0, hψ.1, hψ.2])

/-- Scaled-identity specialization of `T₃` (`main.tex:419`). -/
theorem coro_iteration_complexity_T3 {f : EuclideanSpace ℝ ι → ℝ} {M α β a ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hunit : IsUnitStepFirst f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (ha : 0 < a)
    (hB0 : B 0 = a • (1 : Matrix ι ι ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : superlinearComplexityBound (superlinearOmegaInit f M α β x_star (x 0) a) ε ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤ ε := by
  have hB0_pos : (B 0).PosDef := by rw [hB0]; exact Matrix.PosDef.one.smul ha
  have hΩ := superlinearOmega_smul_one M α β (hf.posDef_hessianMat x_star) (x 0) a
  exact iteration_complexity_T3 hf hx_star htraj hunit hα hβ hβ1 hα2 hB0_pos hε0 hε1 ht1
    (by rwa [iterComplexityT3_def, hB0, hΩ])

/-- Scaled-identity specialization of `T = min {T₁, T₂, T₃}` (`main.tex:419`). -/
theorem coro_iteration_complexity_min {f : EuclideanSpace ℝ ι → ℝ} {M α β a ε : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hunit : IsUnitStepFirst f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2) (ha : 0 < a)
    (hB0 : B 0 = a • (1 : Matrix ι ι ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1) {t : ℕ} (ht1 : 1 ≤ t)
    (ht : min (max (delta1Init f M x_star (x 0) a)
          (3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β)) * Real.log (1 / ε)))
        (min (max (delta2Init f x_star a +
              3 * scaledGap f M x_star (x 0) *
                (delta1Init f M x_star (x 0) a +
                  3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β))))
            (3 / (2 * α * (1 - β)) * Real.log (1 / ε)))
          (superlinearComplexityBound (superlinearOmegaInit f M α β x_star (x 0) a) ε)) ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤ ε := by
  rw [min_le_iff, min_le_iff] at ht
  rcases ht with h1 | h2 | h3
  · exact coro_iteration_complexity_T1 hf hx_star htraj hα hβ hβ1 ha hB0 hε0 h1
  · exact coro_iteration_complexity_T2 hf hx_star htraj hα hβ hβ1 hα2 ha hB0 hε0 h2
  · exact coro_iteration_complexity_T3 hf hx_star htraj hunit hα hβ hβ1 hα2 ha hB0 hε0 hε1 ht1 h3

end IterationComplexity

/-! ### 4. Non-Quadratic Two-Dimensional Joint Non-Vacuity Witness -/

section NonQuadraticWitness

/-- Genuinely non-quadratic smooth strictly convex strongly self-concordant objective on `ℝ²`:
`f(x₀, x₁) = log(exp(x₀) + exp(-x₀)) + (1/2) (x₀² + x₁²)`. -/
noncomputable def logCoshQuad2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (Real.exp (x.ofLp 0) + Real.exp (-(x.ofLp 0))) +
    (1 / 2 : ℝ) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)

theorem logCoshQuad2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    logCoshQuad2D x =
      Real.log (Real.exp (x.ofLp 0) + Real.exp (-(x.ofLp 0))) +
        (1 / 2 : ℝ) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by rfl

private noncomputable def lc1D (u : ℝ) : ℝ :=
  Real.log (Real.exp u + Real.exp (-u)) + (1 / 2 : ℝ) * u ^ 2

private noncomputable def lc1D' (u : ℝ) : ℝ :=
  (Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u)) + u

private noncomputable def lc1D'' (u : ℝ) : ℝ :=
  4 / (Real.exp u + Real.exp (-u)) ^ 2 + 1

private lemma exp_add_exp_neg_ge_two (u : ℝ) : 2 ≤ Real.exp u + Real.exp (-u) := by
  have h1 : 0 < Real.exp u := Real.exp_pos u
  have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [sq_nonneg (Real.exp u - 1), h2]

private lemma hasDerivAt_exp_add_neg (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp t + Real.exp (-t)) (Real.exp u - Real.exp (-u)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t) (Real.exp u) u := Real.hasDerivAt_exp u
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
    have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    simpa only [Function.comp_def, mul_neg, mul_one] using h
  exact (h1.add h2).congr_deriv (sub_eq_add_neg _ _).symm

private lemma hasDerivAt_exp_sub_neg (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp t - Real.exp (-t)) (Real.exp u + Real.exp (-u)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t) (Real.exp u) u := Real.hasDerivAt_exp u
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
    have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    simpa only [Function.comp_def, mul_neg, mul_one] using h
  exact (h1.sub h2).congr_deriv (sub_neg_eq_add _ _)

private lemma hasDerivAt_lc1D (u : ℝ) : HasDerivAt lc1D (lc1D' u) u := by
  have hpos : 0 < Real.exp u + Real.exp (-u) := by linarith [exp_add_exp_neg_ge_two u]
  have hlog : HasDerivAt (fun t ↦ Real.log (Real.exp t + Real.exp (-t)))
      ((Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u))) u :=
    (hasDerivAt_exp_add_neg u).log hpos.ne'
  have hquad : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * t ^ 2) u u := by
    refine ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
  exact hlog.add hquad

private lemma hasDerivAt_lc1D' (u : ℝ) : HasDerivAt lc1D' (lc1D'' u) u := by
  have hpos : 0 < Real.exp u + Real.exp (-u) := by linarith [exp_add_exp_neg_ge_two u]
  have hq := ((hasDerivAt_exp_sub_neg u).div (hasDerivAt_exp_add_neg u) hpos.ne').add
    (hasDerivAt_id u)
  have hprod : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine hq.congr_deriv ?_
  dsimp only [lc1D'']
  field_simp [hpos.ne']
  nlinarith [hprod]

private lemma hasDerivAt_lc1D'' (u : ℝ) :
    HasDerivAt lc1D''
      (-8 * (Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u)) ^ 3) u := by
  have hpos : 0 < Real.exp u + Real.exp (-u) := by linarith [exp_add_exp_neg_ge_two u]
  have hsq : HasDerivAt (fun t ↦ (Real.exp t + Real.exp (-t)) ^ 2)
      (2 * (Real.exp u + Real.exp (-u)) * (Real.exp u - Real.exp (-u))) u := by
    have h := (hasDerivAt_pow 2 (Real.exp u + Real.exp (-u))).comp u (hasDerivAt_exp_add_neg u)
    refine (by simpa only [Function.comp_def] using h :
      HasDerivAt (fun t ↦ (Real.exp t + Real.exp (-t)) ^ 2) _ u).congr_deriv ?_
    ring
  have hq := ((hasDerivAt_const u (4 : ℝ)).div hsq (pow_pos hpos 2).ne').add
    (hasDerivAt_const u (1 : ℝ))
  refine hq.congr_deriv ?_
  field_simp [hpos.ne']; ring

private lemma abs_lc1D''_sub_le (u v : ℝ) : |lc1D'' u - lc1D'' v| ≤ 2 * |u - v| := by
  have hlip : ∀ w : ℝ, ‖-8 * (Real.exp w - Real.exp (-w)) /
      (Real.exp w + Real.exp (-w)) ^ 3‖ ≤ (2 : ℝ) := fun w ↦ by
    have hge : 2 ≤ Real.exp w + Real.exp (-w) := exp_add_exp_neg_ge_two w
    have hpos : 0 < Real.exp w + Real.exp (-w) := by linarith
    have habs_diff : |Real.exp w - Real.exp (-w)| ≤ Real.exp w + Real.exp (-w) := by
      rw [abs_le]
      exact ⟨by linarith [Real.exp_pos w, Real.exp_pos (-w)],
        by linarith [Real.exp_pos w, Real.exp_pos (-w)]⟩
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_pow, abs_of_pos hpos, div_le_iff₀ (pow_pos hpos 3)]
    have hsq_ge : 4 ≤ (Real.exp w + Real.exp (-w)) ^ 2 := by nlinarith
    have h1 : 8 * |Real.exp w - Real.exp (-w)| ≤ 8 * (Real.exp w + Real.exp (-w)) :=
      mul_le_mul_of_nonneg_left habs_diff (by norm_num)
    have h2 : 8 * (Real.exp w + Real.exp (-w)) ≤ 2 * (Real.exp w + Real.exp (-w)) ^ 3 := by
      nlinarith
    linarith
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := lc1D'')
    (fun w _ ↦ (hasDerivAt_lc1D'' w).hasDerivWithinAt) (fun w _ ↦ hlip w) convex_univ
    (mem_univ v) (mem_univ u)
  simpa only [Real.norm_eq_abs] using hnorm

private lemma hasFDerivAt_logCoshQuad2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt logCoshQuad2D
      (lc1D' (x.ofLp 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (x.ofLp 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ lc1D (y.ofLp 0))
      (lc1D' (x.ofLp 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      x := by
    simpa only [Function.comp_def] using (hasDerivAt_lc1D (x.ofLp 0)).comp_hasFDerivAt x hp0
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * y.ofLp 1 ^ 2)
      ((x.ofLp 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hq : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (x.ofLp 1) (x.ofLp 1) := by
      refine ((hasDerivAt_pow 2 (x.ofLp 1)).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
    simpa only [Function.comp_def] using hq.comp_hasFDerivAt x hp1
  have heq : logCoshQuad2D = fun y ↦ lc1D (y.ofLp 0) + (1 / 2 : ℝ) * y.ofLp 1 ^ 2 := by
    ext y; simp only [logCoshQuad2D_def, lc1D]; ring
  rw [heq]; exact h0.add h1

private lemma fderiv_logCoshQuad2D (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ logCoshQuad2D x =
      lc1D' (x.ofLp 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (x.ofLp 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  (hasFDerivAt_logCoshQuad2D x).fderiv

private lemma hasFDerivAt_fderiv_logCoshQuad2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fderiv ℝ logCoshQuad2D)
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (lc1D'' (x.ofLp 0) •
            (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h0' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ lc1D' (y.ofLp 0))
      (lc1D'' (x.ofLp 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      x := by
    simpa only [Function.comp_def] using (hasDerivAt_lc1D' (x.ofLp 0)).comp_hasFDerivAt x hp0
  have hterm0 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        lc1D' (y.ofLp 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      ((lc1D'' (x.ofLp 0) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    h0'.smul_const (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hterm1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (y.ofLp 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    hp1.smul_const (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have heq : fderiv ℝ logCoshQuad2D = fun y ↦
      lc1D' (y.ofLp 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (y.ofLp 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    ext y v
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L v) (fderiv_logCoshQuad2D y)
  rw [heq]
  convert hterm0.add hterm1 using 1
  ext u v; simp [ContinuousLinearMap.smulRight_apply]; ring

private lemma hessianMat_logCoshQuad2D (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMat logCoshQuad2D x = Matrix.diagonal ![lc1D'' (x.ofLp 0), 1] := by
  ext i j
  rw [Optimization.hessianMat_apply, (hasFDerivAt_fderiv_logCoshQuad2D x).fderiv]
  fin_cases i <;> fin_cases j <;> simp [ContinuousLinearMap.smulRight_apply]

private lemma isStrictlyConvexStronglySelfConcordant_logCoshQuad2D :
    IsStrictlyConvexStronglySelfConcordant logCoshQuad2D 2 := by
  have hdiff1 : Differentiable ℝ logCoshQuad2D :=
    fun x ↦ (hasFDerivAt_logCoshQuad2D x).differentiableAt
  have hdiff2 : Differentiable ℝ (fderiv ℝ logCoshQuad2D) :=
    fun x ↦ (hasFDerivAt_fderiv_logCoshQuad2D x).differentiableAt
  have hstrict : StrictConvexOn ℝ Set.univ logCoshQuad2D := by
    have hlc_strict : StrictConvexOn ℝ Set.univ lc1D := by
      refine strictConvexOn_of_deriv2_pos convex_univ
        (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_lc1D u).continuousAt).continuousOn ?_
      intro u _
      have hd1 : deriv lc1D = lc1D' := funext fun t ↦ (hasDerivAt_lc1D t).deriv
      change 0 < deriv (deriv lc1D) u
      rw [hd1, (hasDerivAt_lc1D' u).deriv]
      dsimp only [lc1D'']; positivity
    have hq_strict : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) := by
      refine ⟨convex_univ, fun u _ v _ hne a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hdiff : (a * ((1 / 2 : ℝ) * u ^ 2) + b * ((1 / 2 : ℝ) * v ^ 2)) -
          (1 / 2 : ℝ) * (a * u + b * v) ^ 2 = (1 / 2 : ℝ) * (a * b) * (u - v) ^ 2 := by
        have h1 : a * (1 - a) = a * b := by nlinarith
        have h2 : b * (1 - b) = a * b := by nlinarith
        nlinarith
      have hpos : 0 < (1 / 2 : ℝ) * (a * b) * (u - v) ^ 2 :=
        mul_pos (mul_pos (by norm_num) (mul_pos ha hb)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith
    refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
    have heq : ∀ z : EuclideanSpace ℝ (Fin 2),
        logCoshQuad2D z = lc1D (z.ofLp 0) + (1 / 2 : ℝ) * z.ofLp 1 ^ 2 := fun z ↦ by
      simp only [logCoshQuad2D_def, lc1D]; ring
    rw [heq, heq, heq]
    have h0_le : lc1D (a * x.ofLp 0 + b * y.ofLp 0) ≤ a * lc1D (x.ofLp 0) + b * lc1D (y.ofLp 0) :=
      hlc_strict.convexOn.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
    have h1_le : (1 / 2 : ℝ) * (a * x.ofLp 1 + b * y.ofLp 1) ^ 2 ≤
        a * ((1 / 2 : ℝ) * x.ofLp 1 ^ 2) + b * ((1 / 2 : ℝ) * y.ofLp 1 ^ 2) :=
      hq_strict.convexOn.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
    have hcoord : x.ofLp 0 ≠ y.ofLp 0 ∨ x.ofLp 1 ≠ y.ofLp 1 := by
      by_contra h; push Not at h
      exact hne <| by
        ext i; fin_cases i
        · exact h.1
        · exact h.2
    rcases hcoord with h0 | h1
    · have h0_lt := hlc_strict.2 (mem_univ _) (mem_univ _) h0 ha hb hab
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
      linarith
    · have h1_lt := hq_strict.2 (mem_univ _) (mem_univ _) h1 ha hb hab
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
      linarith
  rw [isStrictlyConvexStronglySelfConcordant_iff]
  refine ⟨hdiff1, hdiff2, hstrict, by norm_num, fun x y z ↦ ?_⟩
  rw [Matrix.le_iff]
  have hHx := hessianMat_logCoshQuad2D x
  have hHy := hessianMat_logCoshQuad2D y
  have hHz := hessianMat_logCoshQuad2D z
  have hlc_ge1 : ∀ u : ℝ, 1 ≤ lc1D'' u := fun u ↦ by
    dsimp only [lc1D'']; linarith [show 0 < 4 / (Real.exp u + Real.exp (-u)) ^ 2 by positivity]
  have hquad_z : (x - y).ofLp 0 ^ 2 ≤
      (x - y).ofLp ⬝ᵥ Optimization.hessianMat logCoshQuad2D z *ᵥ (x - y).ofLp := by
    rw [hHz, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    nlinarith [hlc_ge1 (z.ofLp 0), sq_nonneg ((x - y).ofLp 0), sq_nonneg ((x - y).ofLp 1)]
  have hnorm_ge : |x.ofLp 0 - y.ofLp 0| ≤
      Optimization.hessianLocalNorm logCoshQuad2D z (x - y) := by
    rw [Optimization.hessianLocalNorm_def, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by simpa [PiLp.sub_apply] using hquad_z)
  have hdiff_le : lc1D'' (x.ofLp 0) - lc1D'' (y.ofLp 0) ≤
      2 * Optimization.hessianLocalNorm logCoshQuad2D z (x - y) * lc1D'' (y.ofLp 0) := by
    have h1 := (le_abs_self _).trans (abs_lc1D''_sub_le (x.ofLp 0) (y.ofLp 0))
    have h2 : 2 * |x.ofLp 0 - y.ofLp 0| ≤
        2 * Optimization.hessianLocalNorm logCoshQuad2D z (x - y) :=
      mul_le_mul_of_nonneg_left hnorm_ge (by norm_num)
    have h3 : 2 * Optimization.hessianLocalNorm logCoshQuad2D z (x - y) ≤
        2 * Optimization.hessianLocalNorm logCoshQuad2D z (x - y) * lc1D'' (y.ofLp 0) :=
      le_mul_of_one_le_right (mul_nonneg (by norm_num)
        (Optimization.hessianLocalNorm_nonneg _ _ _)) (hlc_ge1 (y.ofLp 0))
    linarith
  rw [hHx, hHy]
  have hdiag : (2 * Optimization.hessianLocalNorm logCoshQuad2D z (x - y)) •
        Matrix.diagonal ![lc1D'' (y.ofLp 0), 1] -
        (Matrix.diagonal ![lc1D'' (x.ofLp 0), 1] - Matrix.diagonal ![lc1D'' (y.ofLp 0), 1]) =
      Matrix.diagonal ![2 * Optimization.hessianLocalNorm logCoshQuad2D z (x - y) *
          lc1D'' (y.ofLp 0) - (lc1D'' (x.ofLp 0) - lc1D'' (y.ofLp 0)),
        2 * Optimization.hessianLocalNorm logCoshQuad2D z (x - y)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i
    · dsimp; linarith
    · dsimp; exact mul_nonneg (by norm_num) (Optimization.hessianLocalNorm_nonneg _ _ _)

private lemma isMinOn_logCoshQuad2D_zero :
    IsMinOn logCoshQuad2D Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro y _
  change logCoshQuad2D 0 ≤ logCoshQuad2D y
  rw [logCoshQuad2D_def, logCoshQuad2D_def]
  have h0 : Real.log (Real.exp (0 : ℝ) + Real.exp (-0)) + (1 / 2 : ℝ) * (0 ^ 2 + 0 ^ 2) =
      Real.log 2 := by norm_num
  have hlog : Real.log 2 ≤ Real.log (Real.exp (y.ofLp 0) + Real.exp (-(y.ofLp 0))) :=
    Real.log_le_log (by norm_num) (exp_add_exp_neg_ge_two (y.ofLp 0))
  simp only [WithLp.ofLp_zero, Pi.zero_apply]
  linarith [h0, hlog, sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]

/-- **Joint non-vacuity witness on a genuinely non-quadratic 2D strongly self-concordant
objective**: `logCoshQuad2D` on `EuclideanSpace ℝ (Fin 2)` with `M = 2`, non-constant Hessian
`∇²f(0) ≠ ∇²f(x₀)`, non-identity `B₀ = diag(3, 1/2)`, `α = 1/4`, `β = 1/2`, and its executable
Armijo–Wolfe log-bisection BFGS trajectory `bfgsLogBisectionTraj`, jointly inhabiting every
standing hypothesis of Theorems 3.1, 3.2, 4.1, Proposition E.1, repaired Proposition 5.1, and
the Section 5 iteration complexity theorems. -/
theorem nonQuadratic_joint_nonvacuity_2D :
    let f := logCoshQuad2D
    let x_star : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1 / 2]
    let traj := bfgsLogBisectionTraj f (1 / 4) (1 / 2) x₀ B₀
    IsStrictlyConvexStronglySelfConcordant f 2 ∧
      IsMinOn f Set.univ x_star ∧
      x₀ ≠ x_star ∧
      0 < f x₀ - f x_star ∧
      Optimization.hessianMat f x_star ≠ Optimization.hessianMat f x₀ ∧
      B₀.PosDef ∧
      B₀ ≠ 1 ∧
      B₀ ≠ Optimization.hessianMat f x_star ∧
      IsArmijoWolfeBFGS f (1 / 4) (1 / 2) traj.1 traj.2.1 traj.2.2 ∧
      IsUnitStepFirst f (1 / 4) (1 / 2) traj.1 traj.2.1 traj.2.2 := by
  intro f x_star x₀ B₀ traj
  have hf := isStrictlyConvexStronglySelfConcordant_logCoshQuad2D
  have hmin := isMinOn_logCoshQuad2D_zero
  have hx0_ne : x₀ ≠ x_star := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [x₀, x_star] at this
  have hB0_pos : B₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hH_ne : Optimization.hessianMat f x_star ≠ Optimization.hessianMat f x₀ := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    rw [hessianMat_logCoshQuad2D, hessianMat_logCoshQuad2D] at h00
    simp only [x_star, x₀, WithLp.ofLp_zero, Pi.zero_apply, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, lc1D''] at h00
    have hexp_gt : (2 : ℝ) < Real.exp 1 + Real.exp (-1) := by
      have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [sq_pos_of_pos (sub_pos.mpr h1), hprod]
    have h4lt : 4 / (Real.exp 1 + Real.exp (-1)) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    have h0val : (4 : ℝ) / (Real.exp 0 + Real.exp (-0)) ^ 2 + 1 = 2 := by norm_num
    linarith
  have hB0_ne1 : B₀ ≠ 1 := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [B₀] at this
  have hB0_neH : B₀ ≠ Optimization.hessianMat f x_star := fun h ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    rw [hessianMat_logCoshQuad2D] at this
    simp [B₀, x_star, lc1D''] at this
    norm_num at this
  have htraj_aw : IsArmijoWolfeBFGS f (1 / 4) (1 / 2) traj.1 traj.2.1 traj.2.2 := by
    dsimp only [traj]; rw [bfgsLogBisectionTraj_def]
    exact isArmijoWolfeBFGS_bfgsLogBisectionTraj (α := 1 / 4) (β := 1 / 2) hf hmin hB0_pos
      (by norm_num) (by norm_num) (by norm_num)
  have htraj_unit : IsUnitStepFirst f (1 / 4) (1 / 2) traj.1 traj.2.1 traj.2.2 := by
    dsimp only [traj]; rw [bfgsLogBisectionTraj_def]
    exact isUnitStepFirst_bfgsLogBisectionTraj f (1 / 4) (1 / 2) x₀ B₀
  exact ⟨hf, hmin, hx0_ne, sub_pos_of_isMinOn_of_ne hf.strictConvexOn hmin hx0_ne,
    hH_ne, hB0_pos, hB0_ne1, hB0_neH, htraj_aw, htraj_unit⟩

end NonQuadraticWitness

end Papers.arxiv_2507_00361
