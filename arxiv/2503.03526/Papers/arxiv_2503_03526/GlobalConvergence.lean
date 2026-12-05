module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Varner, Vivak Patel, "A Novel
   First-order Method with Event-driven Objective Evaluations", arXiv:2503.03526 (v1),
   https://arxiv.org/abs/2503.03526v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2503_03526.Algorithm

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# First-Order Global Convergence Analysis

Global convergence theory for the event-driven first-order method under standard Lean axioms.
We construct the outer-loop compact trapping balls, establish sufficient scaling acceptance and
eventual iterate acceptance away from stationary points, prove objective monotonicity and strict
initial decrease, derive the uniform adjustment-parameter lower bound for bounded iterate
trajectories, and prove the three-case Zoutendijk-type global convergence trichotomy together
with the companion weighted gradient-norm summability bound.

## Main declarations

- **Compact trapping balls**:
  `Papers.arxiv_2503_03526.triggerBall`,
  `Papers.arxiv_2503_03526.gradSupOnBall`,
  `Papers.arxiv_2503_03526.outerCompactRadius`,
  `Papers.arxiv_2503_03526.outerCompactSet`,
  `Papers.arxiv_2503_03526.result_compact_sets`.
- **Sufficient scaling and iterate acceptance**:
  `Papers.arxiv_2503_03526.result_sufficient_scaling`,
  `Papers.arxiv_2503_03526.le_deltaSeq_of_thetaSeq_succ_eq`,
  `Papers.arxiv_2503_03526.result_accept_new_iterates`,
  `Papers.arxiv_2503_03526.coro_decrease_objective`.
- **Uniform scaling lower bound for bounded iterates**:
  `Papers.arxiv_2503_03526.le_deltaSeq_of_outerCompactSet_subset`,
  `Papers.arxiv_2503_03526.result_adjustment_parameter_lower_bound`.
- **Global convergence trichotomy and telescoping helpers**:
  `Papers.arxiv_2503_03526.stationary_or_all_acceptedSubseq_lt_top`,
  `Papers.arxiv_2503_03526.objective_acceptedSubseq_succ_lt`,
  `Papers.arxiv_2503_03526.sum_norm_grad_sq_le_of_delta_lower`,
  `Papers.arxiv_2503_03526.summable_deltaSeq_mul_norm_grad_sq`,
  `Papers.arxiv_2503_03526.result_zoutendjik`.

## Source correspondence

Read against `sections/theory.tex` (`arXiv:2503.03526v1`):

- `\label{eqn-compactset-outerloop}`, `\label{result-compact-sets}`:
  `triggerBall`, `gradSupOnBall`, `outerCompactRadius`, `outerCompactSet`, `result_compact_sets`.
- `\label{result-sufficient-scaling}`:
  `result_sufficient_scaling`, `le_deltaSeq_of_thetaSeq_succ_eq`.
- `\label{result-accept-new-iterates}`:
  `result_accept_new_iterates`, `result_accept_new_iterates_of_lt_top`.
- `\label{coro-decrease-objective}`: `coro_decrease_objective`.
- `\label{eqn-guaranteed-reduction}`, `\label{result-zoutendjik}`:
  `objective_acceptedSubseq_succ_lt`, `sum_norm_grad_sq_le_of_delta_lower`,
  `summable_deltaSeq_mul_norm_grad_sq`, `result_zoutendjik`.
- `\label{result-adjustment-parameter-lower-bound}`:
  `le_deltaSeq_of_outerCompactSet_subset`, `result_adjustment_parameter_lower_bound`.

## Formalization Notes

None.
-/

public section

open Filter Set Metric
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology NNReal

namespace Papers.arxiv_2503_03526

/-! ### 1. Compact trapping balls (`eqn-compactset-outerloop`, `result-compact-sets`) -/

section CompactTrappingBalls

section Definitions

variable {E : Type*} [NormedAddCommGroup E]

/-- Closed ball of radius `10` centered at `θ`, matching the inner-loop radius trigger. -/
def triggerBall (θ : E) : Set E := Metric.closedBall θ 10

theorem triggerBall_def : triggerBall = fun (θ : E) ↦ Metric.closedBall θ 10 := by
  funext θ; delta triggerBall; rfl

@[simp]
theorem triggerBall_apply (θ : E) : triggerBall θ = Metric.closedBall θ 10 := by
  delta triggerBall; rfl

theorem mem_triggerBall_iff {θ ψ : E} : ψ ∈ triggerBall θ ↔ ‖ψ - θ‖ ≤ 10 := by
  rw [triggerBall_apply, Metric.mem_closedBall, dist_eq_norm]

/-- Every center `θ` belongs to its own `triggerBall θ`. -/
theorem self_mem_triggerBall (θ : E) : θ ∈ triggerBall θ := by
  simp

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Supremum of `‖∇ F ψ‖` over `ψ ∈ triggerBall θ`. -/
noncomputable def gradSupOnBall (F : E → ℝ) (θ : E) : ℝ :=
  sSup ((fun ψ ↦ ‖∇ F ψ‖) '' triggerBall θ)

theorem gradSupOnBall_def (F : E → ℝ) :
    gradSupOnBall F = fun θ ↦ sSup ((fun ψ ↦ ‖∇ F ψ‖) '' triggerBall θ) := by
  funext θ; delta gradSupOnBall; rfl

@[simp]
theorem gradSupOnBall_apply (F : E → ℝ) (θ : E) :
    gradSupOnBall F θ = sSup ((fun ψ ↦ ‖∇ F ψ‖) '' triggerBall θ) := by
  delta gradSupOnBall; rfl

/-- Radius `10 + δ * alphaUpper * gradSupOnBall F θ` of the outer-loop trapping ball. -/
noncomputable def outerCompactRadius (F : E → ℝ) (θ : E) (δ : ℝ) : ℝ :=
  10 + δ * alphaUpper * gradSupOnBall F θ

theorem outerCompactRadius_def (F : E → ℝ) :
    outerCompactRadius F = fun θ δ ↦ 10 + δ * alphaUpper * gradSupOnBall F θ := by
  funext θ δ; delta outerCompactRadius; rfl

@[simp]
theorem outerCompactRadius_apply (F : E → ℝ) (θ : E) (δ : ℝ) :
    outerCompactRadius F θ δ = 10 + δ * alphaUpper * gradSupOnBall F θ := by
  delta outerCompactRadius; rfl

/-- Outer-loop closed ball `C_k` centered at `θ_k` with radius `outerCompactRadius F θ_k δ_k`. -/
noncomputable def outerCompactSet (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) (k : ℕ) : Set E :=
  Metric.closedBall (thetaSeq F θ₀ δ₀ ρ δBar ε k)
    (outerCompactRadius F (thetaSeq F θ₀ δ₀ ρ δBar ε k) (deltaSeq F θ₀ δ₀ ρ δBar ε k))

theorem outerCompactSet_def (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) :
    outerCompactSet F θ₀ δ₀ ρ δBar ε = fun k ↦
      Metric.closedBall (thetaSeq F θ₀ δ₀ ρ δBar ε k)
        (outerCompactRadius F (thetaSeq F θ₀ δ₀ ρ δBar ε k) (deltaSeq F θ₀ δ₀ ρ δBar ε k)) := by
  funext k; delta outerCompactSet; rfl

@[simp]
theorem outerCompactSet_apply (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) (k : ℕ) :
    outerCompactSet F θ₀ δ₀ ρ δBar ε k =
      Metric.closedBall (thetaSeq F θ₀ δ₀ ρ δBar ε k)
        (outerCompactRadius F (thetaSeq F θ₀ δ₀ ρ δBar ε k) (deltaSeq F θ₀ δ₀ ρ δBar ε k)) := by
  delta outerCompactSet; rfl

/-- The supremum of gradient norms over the trigger ball is nonnegative. -/
theorem gradSupOnBall_nonneg (F : E → ℝ) (θ : E) : 0 ≤ gradSupOnBall F θ := by
  rw [gradSupOnBall_apply]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨ψ, _, rfl⟩
  exact norm_nonneg _

/-- For `0 ≤ δ`, the outer trapping radius is at least `10`. -/
theorem ten_le_outerCompactRadius (F : E → ℝ) (θ : E) {δ : ℝ} (hδ : 0 ≤ δ) :
    10 ≤ outerCompactRadius F θ δ := by
  rw [outerCompactRadius_apply]
  have hprod : 0 ≤ δ * alphaUpper * gradSupOnBall F θ :=
    mul_nonneg (mul_nonneg hδ alphaUpper_pos.le) (gradSupOnBall_nonneg F θ)
  linarith

/-- For `0 ≤ δ`, the outer trapping radius is nonnegative. -/
theorem outerCompactRadius_nonneg (F : E → ℝ) (θ : E) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ outerCompactRadius F θ δ :=
  (by norm_num : (0 : ℝ) ≤ 10).trans (ten_le_outerCompactRadius F θ hδ)

/-- Every outer trapping set `outerCompactSet` is convex. -/
theorem convex_outerCompactSet (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) (k : ℕ) :
    Convex ℝ (outerCompactSet F θ₀ δ₀ ρ δBar ε k) := by
  rw [outerCompactSet_apply]
  exact convex_closedBall _ _

end Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Under local Lipschitz smoothness, `‖∇ F ·‖` is bounded above on `triggerBall θ`. -/
theorem bddAbove_norm_grad_triggerBall {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ : E) :
    BddAbove ((fun ψ ↦ ‖∇ F ψ‖) '' triggerBall θ) := by
  rw [triggerBall_apply]
  exact ((isCompact_closedBall θ 10).image hf.continuous_gradient.norm).bddAbove

/-- Every point in `triggerBall θ` has gradient norm bounded by `gradSupOnBall F θ`. -/
theorem le_gradSupOnBall {F : E → ℝ} (hf : IsLocallyLipSmooth F) {θ ψ : E}
    (hψ : ψ ∈ triggerBall θ) :
    ‖∇ F ψ‖ ≤ gradSupOnBall F θ := by
  rw [gradSupOnBall_apply]
  exact le_csSup (bddAbove_norm_grad_triggerBall hf θ) ⟨ψ, hψ, rfl⟩

/-- Compactness, iterate containment, and rejected-step nesting of `outerCompactSet` for general
stopping tolerance `0 ≤ ε`. -/
theorem outerCompactSet_properties_of_nonneg {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar ε : ℝ} (hρ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar)
    (hε : 0 ≤ ε) (k : ℕ) :
    IsCompact (outerCompactSet F θ₀ δ₀ ρ δBar ε k) ∧
      thetaSeq F θ₀ δ₀ ρ δBar ε k ∈ outerCompactSet F θ₀ δ₀ ρ δBar ε k ∧
      (∀ i ≤ exitIndexSeq F θ₀ δ₀ ρ δBar ε k,
        innerPsiSeq F θ₀ δ₀ ρ δBar ε k i ∈ outerCompactSet F θ₀ δ₀ ρ δBar ε k) ∧
      (thetaSeq F θ₀ δ₀ ρ δBar ε k = thetaSeq F θ₀ δ₀ ρ δBar ε (k + 1) →
        outerCompactSet F θ₀ δ₀ ρ δBar ε (k + 1) ⊆ outerCompactSet F θ₀ δ₀ ρ δBar ε k) := by
  have hδ_pos := (deltaSeq_bounds F θ₀ hδBar hδ₀_pos hδ₀_le (ρ := ρ) (ε := ε) k).1
  have hr_nonneg := outerCompactRadius_nonneg F (thetaSeq F θ₀ δ₀ ρ δBar ε k) hδ_pos.le
  have hten_le := ten_le_outerCompactRadius F (thetaSeq F θ₀ δ₀ ρ δBar ε k) hδ_pos.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [outerCompactSet_apply]
    exact isCompact_closedBall _ _
  · rw [outerCompactSet_apply]
    exact Metric.mem_closedBall_self hr_nonneg
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [innerPsiSeq_zero, outerCompactSet_apply]
      exact Metric.mem_closedBall_self hr_nonneg
    · rcases lt_or_eq_of_le hi with hlt | heq
      · rw [outerCompactSet_apply, Metric.mem_closedBall, dist_eq_norm]
        exact (norm_innerPsiSeq_sub_thetaSeq_le F θ₀ δ₀ ρ δBar ε hlt).trans hten_le
      · set jPrev := i - 1
        have hjPrev_lt : jPrev < exitIndexSeq F θ₀ δ₀ ρ δBar ε k := by omega
        have hjPrev_succ : jPrev + 1 = i := by omega
        have hjPrev_ball :
            innerPsiSeq F θ₀ δ₀ ρ δBar ε k jPrev ∈
              triggerBall (thetaSeq F θ₀ δ₀ ρ δBar ε k) := by
          rw [mem_triggerBall_iff]
          exact norm_innerPsiSeq_sub_thetaSeq_le F θ₀ δ₀ ρ δBar ε hjPrev_lt
        have hgrad_le := le_gradSupOnBall hf hjPrev_ball
        have hα_pos := innerAlphaSeq_pos F θ₀ δ₀ ρ δBar ε k jPrev
        have hα_hi := (innerAlphaSeq_bounds F θ₀ δ₀ ρ δBar ε k jPrev).2
        rw [← hjPrev_succ, innerPsiSeq_succ, outerCompactSet_apply, Metric.mem_closedBall,
          dist_eq_norm]
        have hsub_eq :
            innerPsiSeq F θ₀ δ₀ ρ δBar ε k jPrev -
                (deltaSeq F θ₀ δ₀ ρ δBar ε k * innerAlphaSeq F θ₀ δ₀ ρ δBar ε k jPrev) •
                  ∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar ε k jPrev) -
              thetaSeq F θ₀ δ₀ ρ δBar ε k =
            (innerPsiSeq F θ₀ δ₀ ρ δBar ε k jPrev - thetaSeq F θ₀ δ₀ ρ δBar ε k) -
              (deltaSeq F θ₀ δ₀ ρ δBar ε k * innerAlphaSeq F θ₀ δ₀ ρ δBar ε k jPrev) •
                ∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar ε k jPrev) := by abel
        rw [hsub_eq]
        have hstep_norm :
            ‖(deltaSeq F θ₀ δ₀ ρ δBar ε k * innerAlphaSeq F θ₀ δ₀ ρ δBar ε k jPrev) •
                ∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar ε k jPrev)‖ ≤
              deltaSeq F θ₀ δ₀ ρ δBar ε k * alphaUpper *
                gradSupOnBall F (thetaSeq F θ₀ δ₀ ρ δBar ε k) := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hδ_pos.le hα_pos.le)]
          have h1 :
              deltaSeq F θ₀ δ₀ ρ δBar ε k * innerAlphaSeq F θ₀ δ₀ ρ δBar ε k jPrev ≤
                deltaSeq F θ₀ δ₀ ρ δBar ε k * alphaUpper :=
            mul_le_mul_of_nonneg_left hα_hi hδ_pos.le
          exact mul_le_mul h1 hgrad_le (norm_nonneg _)
            (mul_nonneg hδ_pos.le alphaUpper_pos.le)
        calc
          ‖(innerPsiSeq F θ₀ δ₀ ρ δBar ε k jPrev - thetaSeq F θ₀ δ₀ ρ δBar ε k) -
              (deltaSeq F θ₀ δ₀ ρ δBar ε k * innerAlphaSeq F θ₀ δ₀ ρ δBar ε k jPrev) •
                ∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar ε k jPrev)‖
            ≤ ‖innerPsiSeq F θ₀ δ₀ ρ δBar ε k jPrev - thetaSeq F θ₀ δ₀ ρ δBar ε k‖ +
                ‖(deltaSeq F θ₀ δ₀ ρ δBar ε k * innerAlphaSeq F θ₀ δ₀ ρ δBar ε k jPrev) •
                  ∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar ε k jPrev)‖ := norm_sub_le _ _
          _ ≤ 10 + deltaSeq F θ₀ δ₀ ρ δBar ε k * alphaUpper *
                gradSupOnBall F (thetaSeq F θ₀ δ₀ ρ δBar ε k) :=
            add_le_add (mem_triggerBall_iff.mp hjPrev_ball) hstep_norm
          _ = outerCompactRadius F (thetaSeq F θ₀ δ₀ ρ δBar ε k)
                (deltaSeq F θ₀ δ₀ ρ δBar ε k) := by rw [outerCompactRadius_apply]
  · intro heq
    rcases le_or_gt ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖ ε with hstop | hact
    · have hout := outerSeq_eq_of_norm_grad_le F θ₀ δ₀ ρ δBar ε hstop (k + 1) (Nat.le_succ k)
      have hδ_eq : deltaSeq F θ₀ δ₀ ρ δBar ε (k + 1) = deltaSeq F θ₀ δ₀ ρ δBar ε k := by
        rw [deltaSeq_apply, hout, ← deltaSeq_apply]
      rw [outerCompactSet_apply, outerCompactSet_apply, ← heq, hδ_eq]
    · have hδ_half :=
        thetaSeq_succ_eq_deltaSeq F θ₀ hρ hδBar hδ₀_pos hδ₀_le hε heq.symm hact
      rw [outerCompactSet_apply, outerCompactSet_apply, ← heq]
      refine Metric.closedBall_subset_closedBall ?_
      rw [outerCompactRadius_apply, outerCompactRadius_apply, hδ_half]
      have hnonneg :
          0 ≤ alphaUpper * gradSupOnBall F (thetaSeq F θ₀ δ₀ ρ δBar ε k) :=
        mul_nonneg alphaUpper_pos.le (gradSupOnBall_nonneg F _)
      nlinarith

/-- Outer-loop compact trapping ball properties: each `C_k` is compact, contains `θ_k` and all
inner iterates `ψ_0^k, …, ψ_{j_k}^k`, and satisfies `C_{k+1} ⊆ C_k` whenever `θ_k = θ_{k+1}`. -/
theorem result_compact_sets {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar : ℝ} (hρ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar)
    (k : ℕ) :
    IsCompact (outerCompactSet F θ₀ δ₀ ρ δBar 0 k) ∧
      thetaSeq F θ₀ δ₀ ρ δBar 0 k ∈ outerCompactSet F θ₀ δ₀ ρ δBar 0 k ∧
      (∀ i ≤ exitIndexSeq F θ₀ δ₀ ρ δBar 0 k,
        innerPsiSeq F θ₀ δ₀ ρ δBar 0 k i ∈ outerCompactSet F θ₀ δ₀ ρ δBar 0 k) ∧
      (thetaSeq F θ₀ δ₀ ρ δBar 0 k = thetaSeq F θ₀ δ₀ ρ δBar 0 (k + 1) →
        outerCompactSet F θ₀ δ₀ ρ δBar 0 (k + 1) ⊆ outerCompactSet F θ₀ δ₀ ρ δBar 0 k) :=
  outerCompactSet_properties_of_nonneg hf θ₀ hρ hδBar hδ₀_pos hδ₀_le le_rfl k

/-- At a non-stationary rejected outer step, the outer trapping ball radius strictly decreases. -/
theorem outerCompactRadius_succ_lt_of_thetaSeq_eq {F : E → ℝ} (hf : IsLocallyLipSmooth F)
    (θ₀ : E) {δ₀ ρ δBar : ℝ} (hρ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀)
    (hδ₀_le : δ₀ ≤ δBar) {k : ℕ}
    (heq : thetaSeq F θ₀ δ₀ ρ δBar 0 k = thetaSeq F θ₀ δ₀ ρ δBar 0 (k + 1))
    (hgrad : ∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ≠ 0) :
    outerCompactRadius F (thetaSeq F θ₀ δ₀ ρ δBar 0 (k + 1))
        (deltaSeq F θ₀ δ₀ ρ δBar 0 (k + 1)) <
      outerCompactRadius F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) (deltaSeq F θ₀ δ₀ ρ δBar 0 k) := by
  have hδ_pos := (deltaSeq_bounds F θ₀ hδBar hδ₀_pos hδ₀_le (ρ := ρ) (ε := 0) k).1
  have hδ_half := thetaSeq_succ_eq_deltaSeq_zero F θ₀ hρ hδBar hδ₀_pos hδ₀_le heq.symm hgrad
  have hG_pos : 0 < gradSupOnBall F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) :=
    (norm_pos_iff.mpr hgrad).trans_le (le_gradSupOnBall hf (self_mem_triggerBall _))
  rw [← heq, outerCompactRadius_apply, outerCompactRadius_apply, hδ_half]
  have hprod_pos :
      0 < deltaSeq F θ₀ δ₀ ρ δBar 0 k * alphaUpper *
          gradSupOnBall F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) :=
    mul_pos (mul_pos hδ_pos alphaUpper_pos) hG_pos
  linarith

/-- Along any outer-iterate plateau `θ_j = θ_n` for `n ≤ j ≤ k`, `C_k ⊆ C_n`. -/
theorem outerCompactSet_subset_of_thetaSeq_const {F : E → ℝ} (hf : IsLocallyLipSmooth F)
    (θ₀ : E) {δ₀ ρ δBar : ℝ} (hρ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀)
    (hδ₀_le : δ₀ ≤ δBar) {n k : ℕ} (hnk : n ≤ k)
    (hconst : ∀ j, n ≤ j → j ≤ k →
      thetaSeq F θ₀ δ₀ ρ δBar 0 j = thetaSeq F θ₀ δ₀ ρ δBar 0 n) :
    outerCompactSet F θ₀ δ₀ ρ δBar 0 k ⊆ outerCompactSet F θ₀ δ₀ ρ δBar 0 n := by
  induction k with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact Subset.rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · exact Subset.rfl
    · have hnk' : n ≤ k := Nat.lt_succ_iff.mp hlt
      have heq_k :
          thetaSeq F θ₀ δ₀ ρ δBar 0 k = thetaSeq F θ₀ δ₀ ρ δBar 0 (k + 1) := by
        rw [hconst k hnk' (Nat.le_succ k), hconst (k + 1) hnk le_rfl]
      exact ((result_compact_sets hf θ₀ hρ hδBar hδ₀_pos hδ₀_le k).2.2.2 heq_k).trans
        (ih hnk' fun j hnj hjk ↦ hconst j hnj (hjk.trans (Nat.le_succ k)))

end CompactTrappingBalls

/-! ### 2. Sufficient scaling and iterate acceptance (`result-sufficient-scaling`,
`result-accept-new-iterates`, `coro-decrease-objective`) -/

section SufficientScalingAndAcceptance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma innerPsiSeq_descent_step {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar L : ℝ} {C : Set E} {k j : ℕ} (hρ_pos : 0 < ρ) (hδBar : 0 < δBar)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar)
    (hsub : outerCompactSet F θ₀ δ₀ ρ δBar 0 k ⊆ C) (hL_pos : 0 < L)
    (hlip : LipschitzOnWith L.toNNReal (∇ F) C)
    (hδ : deltaSeq F θ₀ δ₀ ρ δBar 0 k < 2 * (1 - ρ) / (L * alphaUpper))
    (hj : j < exitIndexSeq F θ₀ δ₀ ρ δBar 0 k) :
    F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k (j + 1)) - F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k j) ≤
      (-deltaSeq F θ₀ δ₀ ρ δBar 0 k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k j +
        L / 2 * (deltaSeq F θ₀ δ₀ ρ δBar 0 k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k j) ^ 2) *
          ‖∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k j)‖ ^ 2 ∧
      -deltaSeq F θ₀ δ₀ ρ δBar 0 k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k j +
        L / 2 * (deltaSeq F θ₀ δ₀ ρ δBar 0 k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k j) ^ 2 <
          -ρ * (deltaSeq F θ₀ δ₀ ρ δBar 0 k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k j) := by
  have hC_mem := (result_compact_sets hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le k).2.2.1
  have hψj_mem : innerPsiSeq F θ₀ δ₀ ρ δBar 0 k j ∈ outerCompactSet F θ₀ δ₀ ρ δBar 0 k :=
    hC_mem j hj.le
  have hψj1_mem :
      innerPsiSeq F θ₀ δ₀ ρ δBar 0 k (j + 1) ∈ outerCompactSet F θ₀ δ₀ ρ δBar 0 k :=
    hC_mem (j + 1) (Nat.succ_le_of_lt hj)
  have hδ_pos := (deltaSeq_bounds F θ₀ hδBar hδ₀_pos hδ₀_le (ρ := ρ) (ε := 0) k).1
  have hα_pos := innerAlphaSeq_pos F θ₀ δ₀ ρ δBar 0 k j
  have hα_hi := (innerAlphaSeq_bounds F θ₀ δ₀ ρ δBar 0 k j).2
  set s := deltaSeq F θ₀ δ₀ ρ δBar 0 k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k j
  have hs_pos : 0 < s := mul_pos hδ_pos hα_pos
  have hquad := sub_le_inner_add_half_mul_norm_sq_of_locallyLipSmooth hf
    (convex_outerCompactSet F θ₀ δ₀ ρ δBar 0 k) hL_pos.le (hlip.mono hsub) hψj_mem hψj1_mem
  have hdiff_eq :
      innerPsiSeq F θ₀ δ₀ ρ δBar 0 k (j + 1) - innerPsiSeq F θ₀ δ₀ ρ δBar 0 k j =
        -(s • ∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k j)) := by
    rw [innerPsiSeq_succ, sub_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [hdiff_eq, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
      norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow] at hquad
    linarith
  · have hδ_mul : deltaSeq F θ₀ δ₀ ρ δBar 0 k * (L * alphaUpper) < 2 * (1 - ρ) :=
      (lt_div_iff₀ (mul_pos hL_pos alphaUpper_pos)).mp hδ
    have hsL_le :
        s * L ≤ deltaSeq F θ₀ δ₀ ρ δBar 0 k * (L * alphaUpper) := by
      have h1 : s ≤ deltaSeq F θ₀ δ₀ ρ δBar 0 k * alphaUpper :=
        mul_le_mul_of_nonneg_left hα_hi hδ_pos.le
      calc
        s * L ≤ (deltaSeq F θ₀ δ₀ ρ δBar 0 k * alphaUpper) * L :=
          mul_le_mul_of_nonneg_right h1 hL_pos.le
        _ = deltaSeq F θ₀ δ₀ ρ δBar 0 k * (L * alphaUpper) := by ring
    have hsL_lt : L / 2 * s < 1 - ρ := by linarith
    have hmul_lt : s * (L / 2 * s) < s * (1 - ρ) := mul_lt_mul_of_pos_left hsL_lt hs_pos
    nlinarith

/-- Sufficient smallness of `δ_k` relative to the gradient Lipschitz constant `L` on any
superset `C ⊇ C_k` forces the terminal inner-loop iterate `ψ_{j_k}^k` to satisfy the strict
non-sequential Armijo condition, together with the intermediate telescoping sum bound. -/
theorem sufficient_scaling_sum_lt {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar L : ℝ} {C : Set E} {k : ℕ} (hρ_pos : 0 < ρ)
    (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar)
    (hsub : outerCompactSet F θ₀ δ₀ ρ δBar 0 k ⊆ C) (hL_pos : 0 < L)
    (hlip : LipschitzOnWith L.toNNReal (∇ F) C)
    (hgrad : ∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ≠ 0)
    (hδ : deltaSeq F θ₀ δ₀ ρ δBar 0 k < 2 * (1 - ρ) / (L * alphaUpper)) :
    F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k (exitIndexSeq F θ₀ δ₀ ρ δBar 0 k)) <
      F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) -
        ρ * deltaSeq F θ₀ δ₀ ρ δBar 0 k *
          ∑ i ∈ Finset.range (exitIndexSeq F θ₀ δ₀ ρ δBar 0 k),
            innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k i *
              ‖∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k i)‖ ^ 2 := by
  have hj_ge1 : 1 ≤ exitIndexSeq F θ₀ δ₀ ρ δBar 0 k :=
    (exitIndexSeq_bounds F θ₀ δ₀ ρ δBar le_rfl k (norm_pos_iff.mpr hgrad)).1
  suffices h : ∀ m : ℕ, 1 ≤ m → m ≤ exitIndexSeq F θ₀ δ₀ ρ δBar 0 k →
      F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k m) <
        F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) -
          ρ * deltaSeq F θ₀ δ₀ ρ δBar 0 k *
            ∑ i ∈ Finset.range m,
              innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k i *
                ‖∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k i)‖ ^ 2 from
    h _ hj_ge1 le_rfl
  intro m hm_ge1 hm_le
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have h0 := innerPsiSeq_descent_step hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le hsub hL_pos
        hlip hδ (by omega : 0 < exitIndexSeq F θ₀ δ₀ ρ δBar 0 k)
      have hnorm_sq_pos : 0 < ‖∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k 0)‖ ^ 2 := by
        rw [innerPsiSeq_zero]
        exact sq_pos_of_pos (norm_pos_iff.mpr hgrad)
      have hstrict := mul_lt_mul_of_pos_right h0.2 hnorm_sq_pos
      have h0_le := h0.1
      rw [innerPsiSeq_zero] at h0_le hstrict
      rw [Finset.sum_range_one, innerPsiSeq_zero]
      linarith
    · have ihm := ih hm_pos (Nat.le_of_succ_le hm_le)
      have hm_step := innerPsiSeq_descent_step hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le hsub
        hL_pos hlip hδ (Nat.lt_of_succ_le hm_le)
      have hle_step :
          (-deltaSeq F θ₀ δ₀ ρ δBar 0 k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k m +
              L / 2 * (deltaSeq F θ₀ δ₀ ρ δBar 0 k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k m) ^ 2) *
            ‖∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k m)‖ ^ 2 ≤
          (-ρ * (deltaSeq F θ₀ δ₀ ρ δBar 0 k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k m)) *
            ‖∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k m)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hm_step.2.le (sq_nonneg _)
      rw [Finset.sum_range_succ, mul_add]
      linarith [hm_step.1]

/-- If `C` contains `C_k`, `∇ F` is `L`-Lipschitz on `C` with `L > 0`, `∇ F θ_k ≠ 0`, and
`δ_k < 2 (1 - ρ) / (L * alphaUpper)`, then the terminal inner iterate `ψ_{j_k}^k` satisfies the
strict outer-loop descent condition. -/
theorem result_sufficient_scaling {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar L : ℝ} {C : Set E} {k : ℕ} (hρ_pos : 0 < ρ)
    (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar)
    (hsub : outerCompactSet F θ₀ δ₀ ρ δBar 0 k ⊆ C) (hL_pos : 0 < L)
    (hlip : LipschitzOnWith L.toNNReal (∇ F) C)
    (hgrad : ∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ≠ 0)
    (hδ : deltaSeq F θ₀ δ₀ ρ δBar 0 k < 2 * (1 - ρ) / (L * alphaUpper)) :
    F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k (exitIndexSeq F θ₀ δ₀ ρ δBar 0 k)) <
      F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) -
        ρ * deltaSeq F θ₀ δ₀ ρ δBar 0 k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k 0 *
          ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k)‖ ^ 2 := by
  have hsum := sufficient_scaling_sum_lt hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le hsub hL_pos
    hlip hgrad hδ
  have hj_ge1 : 1 ≤ exitIndexSeq F θ₀ δ₀ ρ δBar 0 k :=
    (exitIndexSeq_bounds F θ₀ δ₀ ρ δBar le_rfl k (norm_pos_iff.mpr hgrad)).1
  have hδ_pos := (deltaSeq_bounds F θ₀ hδBar hδ₀_pos hδ₀_le (ρ := ρ) (ε := 0) k).1
  have h0_mem : 0 ∈ Finset.range (exitIndexSeq F θ₀ δ₀ ρ δBar 0 k) :=
    Finset.mem_range.mpr (by omega)
  have hterm_le :
      innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k 0 * ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k)‖ ^ 2 ≤
        ∑ i ∈ Finset.range (exitIndexSeq F θ₀ δ₀ ρ δBar 0 k),
          innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k i *
            ‖∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k i)‖ ^ 2 := by
    have hsingle := Finset.single_le_sum
      (f := fun i ↦ innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k i *
        ‖∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k i)‖ ^ 2)
      (fun i _ ↦ mul_nonneg (innerAlphaSeq_pos F θ₀ δ₀ ρ δBar 0 k i).le (sq_nonneg _)) h0_mem
    rwa [innerPsiSeq_zero] at hsingle
  have hmul_le :
      ρ * deltaSeq F θ₀ δ₀ ρ δBar 0 k *
          (innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k 0 * ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k)‖ ^ 2) ≤
        ρ * deltaSeq F θ₀ δ₀ ρ δBar 0 k *
          ∑ i ∈ Finset.range (exitIndexSeq F θ₀ δ₀ ρ δBar 0 k),
            innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k i *
              ‖∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k i)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hterm_le (mul_nonneg hρ_pos.le hδ_pos.le)
  linarith

/-- Compact-superset form of sufficient scaling: any compact `C ⊇ C_k` admits a positive gradient
Lipschitz constant `L > 0` for which `δ_k < 2 (1 - ρ) / (L * alphaUpper)` guarantees strict
Armijo descent at step `k`. -/
theorem result_sufficient_scaling_of_isCompact {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar : ℝ} {C : Set E} {k : ℕ} (hρ_pos : 0 < ρ)
    (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) (hC : IsCompact C)
    (hsub : outerCompactSet F θ₀ δ₀ ρ δBar 0 k ⊆ C)
    (hgrad : ∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ≠ 0) :
    ∃ L : ℝ, 0 < L ∧ LipschitzOnWith L.toNNReal (∇ F) C ∧
      (deltaSeq F θ₀ δ₀ ρ δBar 0 k < 2 * (1 - ρ) / (L * alphaUpper) →
        F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k (exitIndexSeq F θ₀ δ₀ ρ δBar 0 k)) <
          F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) -
            ρ * deltaSeq F θ₀ δ₀ ρ δBar 0 k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k 0 *
              ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k)‖ ^ 2) := by
  obtain ⟨L, hL_pos, hlip⟩ :=
    exists_pos_lipschitzOnWith_of_isCompact hf.locallyLipschitz_gradient hC
  have hlip' : LipschitzOnWith (L : ℝ).toNNReal (∇ F) C := by
    simpa [Real.toNNReal_coe] using hlip
  exact ⟨(L : ℝ), hL_pos, hlip', fun hδ ↦
    result_sufficient_scaling hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le hsub hL_pos hlip' hgrad hδ⟩

/-- Contrapositive lower bound on `δ_k` and `δ_{k+1}` whenever a non-stationary outer step `k`
is rejected (`θ_{k+1} = θ_k`). -/
theorem le_deltaSeq_of_thetaSeq_succ_eq {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar L : ℝ} {C : Set E} {k : ℕ} (hρ_pos : 0 < ρ)
    (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar)
    (hsub : outerCompactSet F θ₀ δ₀ ρ δBar 0 k ⊆ C) (hL_pos : 0 < L)
    (hlip : LipschitzOnWith L.toNNReal (∇ F) C)
    (heq : thetaSeq F θ₀ δ₀ ρ δBar 0 (k + 1) = thetaSeq F θ₀ δ₀ ρ δBar 0 k)
    (hgrad : ∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ≠ 0) :
    2 * (1 - ρ) / (L * alphaUpper) ≤ deltaSeq F θ₀ δ₀ ρ δBar 0 k ∧
      (1 - ρ) / (L * alphaUpper) ≤ deltaSeq F θ₀ δ₀ ρ δBar 0 (k + 1) := by
  have hδk : 2 * (1 - ρ) / (L * alphaUpper) ≤ deltaSeq F θ₀ δ₀ ρ δBar 0 k := by
    by_contra hlt
    have harm_fail := armijo_fail_of_thetaSeq_succ_eq F θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le le_rfl
      heq (norm_pos_iff.mpr hgrad)
    have harm_ok := result_sufficient_scaling hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le
      hsub hL_pos hlip hgrad (not_le.mp hlt)
    linarith
  have hδ_half := thetaSeq_succ_eq_deltaSeq_zero F θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le heq hgrad
  refine ⟨hδk, ?_⟩
  rw [hδ_half]
  have hhalf_eq :
      (1 / 2 : ℝ) * (2 * (1 - ρ) / (L * alphaUpper)) = (1 - ρ) / (L * alphaUpper) := by ring
  linarith

/-- If the `t`-th accepted iterate index `ℓ_t = n` is finite and `∇ F θ_n ≠ 0`, then the next
accepted iterate index `ℓ_{t+1}` is also finite. -/
theorem result_accept_new_iterates {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (hδBar : 0 < δBar)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) {t n : ℕ}
    (ht : acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t = n)
    (hgrad : ∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 n) ≠ 0) :
    acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) (t + 1) < ⊤ := by
  by_contra hnot_lt
  have ht1 : acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) (t + 1) = ⊤ :=
    not_lt_top_iff.mp hnot_lt
  have hconst : ∀ k, n ≤ k → thetaSeq F θ₀ δ₀ ρ δBar 0 k = thetaSeq F θ₀ δ₀ ρ δBar 0 n :=
    fun k hnk ↦ acceptedSubseq_eq_top_const ht ht1 hnk
  have hδ_pow : ∀ m : ℕ,
      deltaSeq F θ₀ δ₀ ρ δBar 0 (n + m) = (1 / 2 : ℝ) ^ m * deltaSeq F θ₀ δ₀ ρ δBar 0 n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have heq_m :
          thetaSeq F θ₀ δ₀ ρ δBar 0 (n + m + 1) = thetaSeq F θ₀ δ₀ ρ δBar 0 (n + m) := by
        rw [hconst (n + m + 1) (by omega), hconst (n + m) (by omega)]
      have hgrad_m : ∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 (n + m)) ≠ 0 := by
        rw [hconst (n + m) (by omega)]; exact hgrad
      rw [show n + (m + 1) = n + m + 1 by omega,
        thetaSeq_succ_eq_deltaSeq_zero F θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le heq_m hgrad_m, ih]
      ring
  have hCn_compact := (result_compact_sets hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le n).1
  obtain ⟨L, hL_pos, hlip⟩ :=
    exists_pos_lipschitzOnWith_of_isCompact hf.locallyLipschitz_gradient hCn_compact
  have hlip' : LipschitzOnWith (L : ℝ).toNNReal (∇ F) (outerCompactSet F θ₀ δ₀ ρ δBar 0 n) := by
    simpa [Real.toNNReal_coe] using hlip
  have hbound_pos : 0 < 2 * (1 - ρ) / ((L : ℝ) * alphaUpper) :=
    div_pos (by linarith) (mul_pos hL_pos alphaUpper_pos)
  have htend :
      Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * deltaSeq F θ₀ δ₀ ρ δBar 0 n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (deltaSeq F θ₀ δ₀ ρ δBar 0 n)
  obtain ⟨m, hm_lt⟩ := ((tendsto_order.mp htend).2 _ hbound_pos).exists
  rw [← hδ_pow m] at hm_lt
  have hsub_m :
      outerCompactSet F θ₀ δ₀ ρ δBar 0 (n + m) ⊆ outerCompactSet F θ₀ δ₀ ρ δBar 0 n :=
    outerCompactSet_subset_of_thetaSeq_const hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le (by omega)
      (fun j hnj _ ↦ hconst j hnj)
  have heq_m :
      thetaSeq F θ₀ δ₀ ρ δBar 0 (n + m + 1) = thetaSeq F θ₀ δ₀ ρ δBar 0 (n + m) := by
    rw [hconst (n + m + 1) (by omega), hconst (n + m) (by omega)]
  have hgrad_m : ∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 (n + m)) ≠ 0 := by
    rw [hconst (n + m) (by omega)]; exact hgrad
  have hge := (le_deltaSeq_of_thetaSeq_succ_eq hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le
    hsub_m hL_pos hlip' heq_m hgrad_m).1
  linarith

/-- Formulation of eventual iterate acceptance directly in terms of `ℓ_t < ⊤` and
`(ℓ_t).toNat`. -/
theorem result_accept_new_iterates_of_lt_top {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (hδBar : 0 < δBar)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) {t : ℕ}
    (ht : acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t < ⊤)
    (hgrad : ∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0
      (acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t).toNat) ≠ 0) :
    acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) (t + 1) < ⊤ := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht.ne
  have htoNat : (acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t).toNat = n := by
    rw [← hn, ENat.toNat_natCast]
  rw [htoNat] at hgrad
  exact result_accept_new_iterates hf θ₀ hρ_pos hρ_lt hδBar hδ₀_pos hδ₀_le hn.symm hgrad

/-- Non-increasing objective values `F(θ_T) ≤ F(θ_0)` across all outer iterations, and eventual
strict decrease `F(θ_t) < F(θ_0)` whenever `∇ F(θ_0) ≠ 0`. -/
theorem coro_decrease_objective {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (hδBar : 0 < δBar)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) :
    (∀ T : ℕ, F (thetaSeq F θ₀ δ₀ ρ δBar 0 T) ≤ F θ₀) ∧
      (∇ F θ₀ ≠ 0 → ∃ Tstar : ℕ, ∀ t : ℕ, Tstar ≤ t →
        F (thetaSeq F θ₀ δ₀ ρ δBar 0 t) < F θ₀) := by
  have hant := antitone_objective_outerSeq F θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le (ε := 0)
  refine ⟨fun T ↦ by simpa only [thetaSeq_zero] using hant (Nat.zero_le T), fun hgrad0 ↦ ?_⟩
  have hl0 : acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) 0 = (0 : ℕ) := by simp
  have hl1_lt : acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) 1 < ⊤ :=
    result_accept_new_iterates hf θ₀ hρ_pos hρ_lt hδBar hδ₀_pos hδ₀_le hl0
      (by simpa only [thetaSeq_zero] using hgrad0)
  obtain ⟨Tstar, hTstar⟩ := ENat.ne_top_iff_exists.mp hl1_lt.ne
  obtain ⟨hT_pos, _, hne, hpred⟩ := acceptedSubseq_succ_eq_natCast hTstar.symm
  have hpred0 :
      thetaSeq F θ₀ δ₀ ρ δBar 0 (Tstar - 1) = θ₀ := by
    simpa [acceptedSubseq_zero, thetaSeq_zero] using hpred
  have hsucc_eq : Tstar - 1 + 1 = Tstar := by omega
  have hne' :
      thetaSeq F θ₀ δ₀ ρ δBar 0 (Tstar - 1 + 1) ≠ thetaSeq F θ₀ δ₀ ρ δBar 0 (Tstar - 1) := by
    rwa [hsucc_eq]
  obtain ⟨hact, hpsi_eq, harm⟩ := thetaSeq_succ_ne_armijo F θ₀ hne'
  rw [hsucc_eq] at hpsi_eq
  have hδ_pos := (deltaSeq_bounds F θ₀ hδBar hδ₀_pos hδ₀_le (ρ := ρ) (ε := 0) (Tstar - 1)).1
  have hα_pos := innerAlphaSeq_pos F θ₀ δ₀ ρ δBar 0 (Tstar - 1) 0
  have hdrop :
      0 < ρ * deltaSeq F θ₀ δ₀ ρ δBar 0 (Tstar - 1) *
          innerAlphaSeq F θ₀ δ₀ ρ δBar 0 (Tstar - 1) 0 *
          ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 (Tstar - 1))‖ ^ 2 :=
    mul_pos (mul_pos (mul_pos hρ_pos hδ_pos) hα_pos) (sq_pos_of_pos hact)
  have hFTstar_lt : F (thetaSeq F θ₀ δ₀ ρ δBar 0 Tstar) < F θ₀ := by
    rw [hpsi_eq]; rw [hpred0] at harm hdrop; linarith
  exact ⟨Tstar, fun t ht ↦ (hant ht).trans_lt hFTstar_lt⟩

end SufficientScalingAndAcceptance

/-! ### 3. Uniform adjustment-parameter lower bound (`result-adjustment-parameter-lower-bound`) -/

section AdjustmentParameterLowerBound

/-- Whenever an outer step is accepted (`θ_{k+1} ≠ θ_k`), `δ_k ≤ δ_{k+1}`. -/
theorem deltaSeq_le_succ_of_thetaSeq_succ_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F : E → ℝ) (θ₀ : E) {δ₀ ρ δBar ε : ℝ}
    (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) {k : ℕ}
    (hne : thetaSeq F θ₀ δ₀ ρ δBar ε (k + 1) ≠ thetaSeq F θ₀ δ₀ ρ δBar ε k) :
    deltaSeq F θ₀ δ₀ ρ δBar ε k ≤ deltaSeq F θ₀ δ₀ ρ δBar ε (k + 1) := by
  have hδ := deltaSeq_bounds F θ₀ hδBar hδ₀_pos hδ₀_le (ρ := ρ) (ε := ε) k
  simp only [deltaSeq_apply] at hδ
  simp only [thetaSeq_apply, outerSeq_succ] at hne
  simp only [deltaSeq_apply, outerSeq_succ]
  set cur := outerSeq F θ₀ δ₀ ρ δBar ε k
  rcases le_or_gt ‖∇ F cur.theta‖ ε with hstop | hact
  · exfalso; apply hne; rw [outerStep_of_norm_grad_le hstop]
  · rcases le_or_gt
        (F cur.theta - ρ * cur.delta * outerAlphaInit F cur * ‖∇ F cur.theta‖ ^ 2)
        (F (outerExitIterate F cur).psi) with hrej | hacc
    · exfalso; apply hne; rw [outerStep_reject hact hrej]
    · rcases le_or_gt ‖∇ F (outerExitIterate F cur).psi‖ cur.tauLower with hlow | hnlow
      · rw [outerStep_accept_low hact hacc hlow]
      · rcases le_or_gt cur.tauUpper ‖∇ F (outerExitIterate F cur).psi‖ with hhigh | hnhigh
        · rw [outerStep_accept_high hact hacc hnlow hhigh]
          exact le_min (by linarith [hδ.1]) hδ.2
        · rw [outerStep_accept_mid hact hacc hnlow hnhigh]
          exact le_min (by linarith [hδ.1]) hδ.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If every outer trapping ball `C_k` is contained in a fixed set `C` on which `∇ F` is
`L`-Lipschitz (`L > 0`), then `min ((1 - ρ) / (L * alphaUpper)) δ₀ ≤ δ_k` for all `k`. -/
theorem le_deltaSeq_of_outerCompactSet_subset {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar L : ℝ} {C : Set E} (hρ_pos : 0 < ρ) (hδBar : 0 < δBar)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar)
    (hsub : ∀ k : ℕ, outerCompactSet F θ₀ δ₀ ρ δBar 0 k ⊆ C) (hL_pos : 0 < L)
    (hlip : LipschitzOnWith L.toNNReal (∇ F) C) (k : ℕ) :
    min ((1 - ρ) / (L * alphaUpper)) δ₀ ≤ deltaSeq F θ₀ δ₀ ρ δBar 0 k := by
  induction k with
  | zero =>
    rw [deltaSeq_zero]
    exact min_le_right _ _
  | succ k ih =>
    by_cases hne : thetaSeq F θ₀ δ₀ ρ δBar 0 (k + 1) ≠ thetaSeq F θ₀ δ₀ ρ δBar 0 k
    · exact ih.trans (deltaSeq_le_succ_of_thetaSeq_succ_ne F θ₀ hδBar hδ₀_pos hδ₀_le hne)
    · push Not at hne
      by_cases hgrad : ∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) = 0
      · have hle0 : ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k)‖ ≤ 0 := by rw [hgrad, norm_zero]
        have hout := outerSeq_eq_of_norm_grad_le F θ₀ δ₀ ρ δBar 0 hle0 (k + 1) (Nat.le_succ k)
        rw [deltaSeq_apply, hout, ← deltaSeq_apply]
        exact ih
      · have hstep := le_deltaSeq_of_thetaSeq_succ_eq hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le
          (hsub k) hL_pos hlip hne hgrad
        exact (min_le_left _ _).trans hstep.2

/-- If the outer iterate sequence `{θ_k}` is bounded, then `δ_k` is uniformly bounded away from
zero and `0 < ⨅ k, δ_k`. -/
theorem result_adjustment_parameter_lower_bound {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (hδBar : 0 < δBar)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar)
    (hbdd : Bornology.IsBounded (Set.range (thetaSeq F θ₀ δ₀ ρ δBar 0))) :
    (∃ δLower : ℝ, 0 < δLower ∧ ∀ k : ℕ, δLower ≤ deltaSeq F θ₀ δ₀ ρ δBar 0 k) ∧
      0 < ⨅ k : ℕ, deltaSeq F θ₀ δ₀ ρ δBar 0 k := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall θ₀
  set R := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hrange_sub : Set.range (thetaSeq F θ₀ δ₀ ρ δBar 0) ⊆ Metric.closedBall θ₀ R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  set B : Set E := Metric.closedBall θ₀ (R + 10)
  have hB_compact : IsCompact B := isCompact_closedBall θ₀ (R + 10)
  have hB_bdd : BddAbove ((fun ψ ↦ ‖∇ F ψ‖) '' B) :=
    (hB_compact.image hf.continuous_gradient.norm).bddAbove
  set G : ℝ := sSup ((fun ψ ↦ ‖∇ F ψ‖) '' B)
  have hG_nonneg : 0 ≤ G :=
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  set C : Set E := Metric.closedBall θ₀ (R + 10 + δBar * alphaUpper * G)
  have hC_sub : ∀ k : ℕ, outerCompactSet F θ₀ δ₀ ρ δBar 0 k ⊆ C := by
    intro k ψ hψ
    have hθk_norm : ‖thetaSeq F θ₀ δ₀ ρ δBar 0 k - θ₀‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hrange_sub ⟨k, rfl⟩
    have htrig_sub : triggerBall (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ⊆ B := by
      intro φ hφ
      rw [mem_triggerBall_iff] at hφ
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsplit : φ - θ₀ = (φ - thetaSeq F θ₀ δ₀ ρ δBar 0 k) +
          (thetaSeq F θ₀ δ₀ ρ δBar 0 k - θ₀) := by abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith)
    have hgrad_le_G : gradSupOnBall F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ≤ G := by
      rw [gradSupOnBall_apply]
      exact csSup_le_csSup hB_bdd
        ⟨‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k)‖, thetaSeq F θ₀ δ₀ ρ δBar 0 k,
          self_mem_triggerBall _, rfl⟩
        (Set.image_mono htrig_sub)
    have hδ_bounds := deltaSeq_bounds F θ₀ hδBar hδ₀_pos hδ₀_le (ρ := ρ) (ε := 0) k
    have hrad_le :
        outerCompactRadius F (thetaSeq F θ₀ δ₀ ρ δBar 0 k)
            (deltaSeq F θ₀ δ₀ ρ δBar 0 k) ≤
          10 + δBar * alphaUpper * G := by
      rw [outerCompactRadius_apply]
      have h1 : deltaSeq F θ₀ δ₀ ρ δBar 0 k * alphaUpper ≤ δBar * alphaUpper :=
        mul_le_mul_of_nonneg_right hδ_bounds.2 alphaUpper_pos.le
      have h2 :
          deltaSeq F θ₀ δ₀ ρ δBar 0 k * alphaUpper *
              gradSupOnBall F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ≤
            δBar * alphaUpper * G :=
        mul_le_mul h1 hgrad_le_G (gradSupOnBall_nonneg F _)
          (mul_nonneg hδBar.le alphaUpper_pos.le)
      linarith
    rw [outerCompactSet_apply, Metric.mem_closedBall, dist_eq_norm] at hψ
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsplit : ψ - θ₀ = (ψ - thetaSeq F θ₀ δ₀ ρ δBar 0 k) +
        (thetaSeq F θ₀ δ₀ ρ δBar 0 k - θ₀) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hC_compact : IsCompact C := isCompact_closedBall _ _
  obtain ⟨L, hL_pos, hlip⟩ :=
    exists_pos_lipschitzOnWith_of_isCompact hf.locallyLipschitz_gradient hC_compact
  have hlip' : LipschitzOnWith (L : ℝ).toNNReal (∇ F) C := by
    simpa [Real.toNNReal_coe] using hlip
  set δLower := min ((1 - ρ) / ((L : ℝ) * alphaUpper)) δ₀
  have hδLower_pos : 0 < δLower :=
    lt_min (div_pos (by linarith) (mul_pos hL_pos alphaUpper_pos)) hδ₀_pos
  have hδLower_le : ∀ k : ℕ, δLower ≤ deltaSeq F θ₀ δ₀ ρ δBar 0 k :=
    le_deltaSeq_of_outerCompactSet_subset hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le
      hC_sub hL_pos hlip'
  exact ⟨⟨δLower, hδLower_pos, hδLower_le⟩, hδLower_pos.trans_le (le_ciInf hδLower_le)⟩

end AdjustmentParameterLowerBound

/-! ### 4. Telescoping helpers and Zoutendijk-type global convergence (`result-zoutendjik`) -/

section ZoutendijkTrichotomy

section TelescopingHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Guaranteed strict objective reduction across every finite accepted step `ℓ_{t+1} < ⊤`, both
with the exact initial step size `α_0^{ℓ_{t+1}-1}` and with its universal lower bound
`alphaLower`. -/
theorem objective_acceptedSubseq_succ_lt (F : E → ℝ) (θ₀ : E) {δ₀ ρ δBar : ℝ}
    (hρ_pos : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) {t : ℕ}
    (ht1 : acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) (t + 1) < ⊤) :
    let θ := thetaSeq F θ₀ δ₀ ρ δBar 0
    let δ := deltaSeq F θ₀ δ₀ ρ δBar 0
    let α := innerAlphaSeq F θ₀ δ₀ ρ δBar 0
    let ℓ := acceptedSubseq θ
    F (θ (ℓ (t + 1)).toNat) <
      F (θ (ℓ t).toNat) -
        ρ * δ ((ℓ (t + 1)).toNat - 1) * α ((ℓ (t + 1)).toNat - 1) 0 *
          ‖∇ F (θ (ℓ t).toNat)‖ ^ 2 ∧
    F (θ (ℓ (t + 1)).toNat) <
      F (θ (ℓ t).toNat) -
        ρ * δ ((ℓ (t + 1)).toNat - 1) * alphaLower * ‖∇ F (θ (ℓ t).toNat)‖ ^ 2 := by
  dsimp only
  set m := (acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) (t + 1)).toNat
  have hm : acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) (t + 1) = (m : ℕ) :=
    (ENat.natCast_toNat ht1.ne).symm
  obtain ⟨hm_pos, _, hne, hpred⟩ := acceptedSubseq_succ_eq_natCast hm
  have hm_succ : m - 1 + 1 = m := by omega
  have hne' :
      thetaSeq F θ₀ δ₀ ρ δBar 0 (m - 1 + 1) ≠ thetaSeq F θ₀ δ₀ ρ δBar 0 (m - 1) := by
    rwa [hm_succ]
  obtain ⟨_, hpsi_eq, harm⟩ := thetaSeq_succ_ne_armijo F θ₀ hne'
  rw [hm_succ] at hpsi_eq
  have hexact :
      F (thetaSeq F θ₀ δ₀ ρ δBar 0 m) <
        F (thetaSeq F θ₀ δ₀ ρ δBar 0
            (acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t).toNat) -
          ρ * deltaSeq F θ₀ δ₀ ρ δBar 0 (m - 1) * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 (m - 1) 0 *
            ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0
              (acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t).toNat)‖ ^ 2 := by
    rw [hpsi_eq]; rwa [hpred] at harm
  have hδ_pos := (deltaSeq_bounds F θ₀ hδBar hδ₀_pos hδ₀_le (ρ := ρ) (ε := 0) (m - 1)).1
  have hα_lo := (innerAlphaSeq_bounds F θ₀ δ₀ ρ δBar 0 (m - 1) 0).1
  have hterm_le :
      ρ * deltaSeq F θ₀ δ₀ ρ δBar 0 (m - 1) * alphaLower *
          ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0
            (acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t).toNat)‖ ^ 2 ≤
        ρ * deltaSeq F θ₀ δ₀ ρ δBar 0 (m - 1) * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 (m - 1) 0 *
          ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0
            (acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t).toNat)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hα_lo (mul_nonneg hρ_pos.le hδ_pos.le)) (sq_nonneg _)
  exact ⟨hexact, by linarith⟩

/-- Guaranteed strict objective reduction across every finite accepted step under a uniform lower
bound `δLower ≤ δ_k`. -/
theorem objective_acceptedSubseq_succ_lt_of_delta_lower (F : E → ℝ) (θ₀ : E)
    {δ₀ ρ δBar δLower : ℝ} (hρ_pos : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀)
    (hδ₀_le : δ₀ ≤ δBar) (hδ : ∀ k : ℕ, δLower ≤ deltaSeq F θ₀ δ₀ ρ δBar 0 k) {t : ℕ}
    (ht1 : acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) (t + 1) < ⊤) :
    let θ := thetaSeq F θ₀ δ₀ ρ δBar 0
    let ℓ := acceptedSubseq θ
    F (θ (ℓ (t + 1)).toNat) <
      F (θ (ℓ t).toNat) - ρ * δLower * alphaLower * ‖∇ F (θ (ℓ t).toNat)‖ ^ 2 := by
  dsimp only
  have hlt := (objective_acceptedSubseq_succ_lt F θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le ht1).2
  have hle :
      ρ * δLower * alphaLower *
          ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0
            (acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t).toNat)‖ ^ 2 ≤
        ρ * deltaSeq F θ₀ δ₀ ρ δBar 0
            ((acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) (t + 1)).toNat - 1) *
          alphaLower *
          ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0
            (acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t).toNat)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hδ _) hρ_pos.le) alphaLower_pos.le)
      (sq_nonneg _)
  linarith

private lemma summable_of_sum_range_le_const {g : ℕ → ℝ} (c : ℝ) (hg : ∀ n, 0 ≤ g n)
    (hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, g n ≤ c) : Summable g := by
  refine summable_of_sum_le (c := c) hg fun u ↦ ?_
  have hsub : u ⊆ Finset.range (u.sup id + 1) := fun x hx ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hg x).trans (hsum _)

/-- Reusable telescoping bound and summability of `‖∇ F(θ_{ℓ_t})‖^2` whenever all `ℓ_t` are
finite and `δ_k ≥ δLower > 0`. -/
theorem sum_norm_grad_sq_le_of_delta_lower {F : E → ℝ} {fStar : ℝ} (hlb : IsLowerBounded F fStar)
    (θ₀ : E) {δ₀ ρ δBar δLower : ℝ} (hρ_pos : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀)
    (hδ₀_le : δ₀ ≤ δBar)
    (hfin : ∀ t : ℕ, acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t < ⊤)
    (hδLower_pos : 0 < δLower)
    (hδ : ∀ k : ℕ, δLower ≤ deltaSeq F θ₀ δ₀ ρ δBar 0 k) :
    (∀ T : ℕ,
      ∑ t ∈ Finset.range T,
        ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0
          (acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t).toNat)‖ ^ 2 ≤
        (F θ₀ - fStar) / (ρ * δLower * alphaLower)) ∧
      Summable (fun t : ℕ ↦
        ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0
          (acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t).toNat)‖ ^ 2) := by
  set θ := thetaSeq F θ₀ δ₀ ρ δBar 0
  set ℓ := acceptedSubseq θ
  have hc_pos : 0 < ρ * δLower * alphaLower :=
    mul_pos (mul_pos hρ_pos hδLower_pos) alphaLower_pos
  have htel : ∀ T : ℕ,
      (ρ * δLower * alphaLower) * ∑ t ∈ Finset.range T, ‖∇ F (θ (ℓ t).toNat)‖ ^ 2 ≤
        F θ₀ - F (θ (ℓ T).toNat) := by
    intro T
    induction T with
    | zero => simp [ℓ, θ]
    | succ T ih =>
      have hstep := objective_acceptedSubseq_succ_lt_of_delta_lower F θ₀ hρ_pos hδBar hδ₀_pos
        hδ₀_le hδ (hfin (T + 1))
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have hbound : ∀ T : ℕ,
      ∑ t ∈ Finset.range T, ‖∇ F (θ (ℓ t).toNat)‖ ^ 2 ≤
        (F θ₀ - fStar) / (ρ * δLower * alphaLower) := by
    intro T
    rw [le_div_iff₀' hc_pos]
    have hfStar_le : fStar ≤ F (θ (ℓ T).toNat) := (isLowerBounded_iff.mp hlb).2 _
    linarith [htel T]
  exact ⟨hbound, summable_of_sum_range_le_const _ (fun _ ↦ sq_nonneg _) hbound⟩

/-- Companion weighted gradient-norm summability `∑_t δ_{ℓ_{t+1}-1} ‖∇ F(θ_{ℓ_t})‖^2 < ∞`
whenever all accepted indices `ℓ_t` are finite and `F` is lower bounded. -/
theorem summable_deltaSeq_mul_norm_grad_sq {F : E → ℝ} {fStar : ℝ} (hlb : IsLowerBounded F fStar)
    (θ₀ : E) {δ₀ ρ δBar : ℝ} (hρ_pos : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀)
    (hδ₀_le : δ₀ ≤ δBar)
    (hfin : ∀ t : ℕ, acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t < ⊤) :
    Summable (fun t : ℕ ↦
      deltaSeq F θ₀ δ₀ ρ δBar 0 ((acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) (t + 1)).toNat - 1) *
        ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0
          (acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) t).toNat)‖ ^ 2) := by
  set θ := thetaSeq F θ₀ δ₀ ρ δBar 0
  set δ := deltaSeq F θ₀ δ₀ ρ δBar 0
  set ℓ := acceptedSubseq θ
  have hc_pos : 0 < ρ * alphaLower := mul_pos hρ_pos alphaLower_pos
  have hnonneg : ∀ t : ℕ, 0 ≤ δ ((ℓ (t + 1)).toNat - 1) * ‖∇ F (θ (ℓ t).toNat)‖ ^ 2 := fun t ↦
    mul_nonneg (deltaSeq_bounds F θ₀ hδBar hδ₀_pos hδ₀_le _).1.le (sq_nonneg _)
  have htel : ∀ T : ℕ,
      (ρ * alphaLower) * ∑ t ∈ Finset.range T,
          δ ((ℓ (t + 1)).toNat - 1) * ‖∇ F (θ (ℓ t).toNat)‖ ^ 2 ≤
        F θ₀ - F (θ (ℓ T).toNat) := by
    intro T
    induction T with
    | zero => simp [ℓ, θ]
    | succ T ih =>
      have hstep := (objective_acceptedSubseq_succ_lt F θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le
        (hfin (T + 1))).2
      rw [Finset.sum_range_succ, mul_add]
      have hrew :
          (ρ * alphaLower) * (δ ((ℓ (T + 1)).toNat - 1) * ‖∇ F (θ (ℓ T).toNat)‖ ^ 2) =
            ρ * δ ((ℓ (T + 1)).toNat - 1) * alphaLower * ‖∇ F (θ (ℓ T).toNat)‖ ^ 2 := by ring
      linarith
  refine summable_of_sum_range_le_const ((F θ₀ - fStar) / (ρ * alphaLower)) hnonneg fun T ↦ ?_
  rw [le_div_iff₀' hc_pos]
  have hfStar_le : fStar ≤ F (θ (ℓ T).toNat) := (isLowerBounded_iff.mp hlb).2 _
  linarith [htel T]

end TelescopingHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Dichotomy between finite-time exact stationarity `∇ F(θ_{ℓ_t}) = 0` with `F(θ_{ℓ_t}) ≤ F(θ_0)`
and infinite continuation where every `ℓ_t < ⊤` has `∇ F(θ_{ℓ_t}) ≠ 0`. -/
theorem stationary_or_all_acceptedSubseq_lt_top {F : E → ℝ} (hf : IsLocallyLipSmooth F) (θ₀ : E)
    {δ₀ ρ δBar : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (hδBar : 0 < δBar)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) :
    let θ := thetaSeq F θ₀ δ₀ ρ δBar 0
    let ℓ := acceptedSubseq θ
    (∃ t n : ℕ, ℓ t = n ∧ F (θ n) ≤ F θ₀ ∧ ∇ F (θ n) = 0) ∨
      (∀ t : ℕ, ℓ t < ⊤ ∧ ∇ F (θ (ℓ t).toNat) ≠ 0) := by
  dsimp only
  set θ := thetaSeq F θ₀ δ₀ ρ δBar 0
  set ℓ := acceptedSubseq θ
  by_cases hstat : ∃ t n : ℕ, ℓ t = n ∧ F (θ n) ≤ F θ₀ ∧ ∇ F (θ n) = 0
  · exact Or.inl hstat
  · refine Or.inr fun t ↦ ?_
    have hant := antitone_objective_outerSeq F θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le (ε := 0)
    induction t with
    | zero =>
      have hl0 : ℓ 0 = (0 : ℕ) := by simp [ℓ]
      refine ⟨by rw [hl0]; exact ENat.natCast_lt_top 0, ?_⟩
      intro h0
      have h0' : ∇ F (θ 0) = 0 := by simpa [ℓ] using h0
      exact hstat ⟨0, 0, hl0, by simp [θ], h0'⟩
    | succ t ih =>
      have ht1_lt : ℓ (t + 1) < ⊤ :=
        result_accept_new_iterates_of_lt_top hf θ₀ hρ_pos hρ_lt hδBar hδ₀_pos hδ₀_le ih.1 ih.2
      refine ⟨ht1_lt, ?_⟩
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ht1_lt.ne
      have hm_toNat : (ℓ (t + 1)).toNat = m := by rw [← hm, ENat.toNat_natCast]
      rw [hm_toNat]
      intro hm_zero
      have hFm : F (θ m) ≤ F θ₀ := by simpa [θ] using hant (Nat.zero_le m)
      exact hstat ⟨t + 1, m, hm.symm, hFm, hm_zero⟩

private lemma exists_pos_forall_le_of_eventually_le {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) {c : ℝ}
    (hc : 0 < c) {K : ℕ} (hK : ∀ k, K ≤ k → c ≤ f k) :
    ∃ m : ℝ, 0 < m ∧ ∀ k : ℕ, m ≤ f k := by
  induction K generalizing c with
  | zero => exact ⟨c, hc, fun k ↦ hK k (Nat.zero_le k)⟩
  | succ K ih =>
    refine ih (c := min c (f K)) (lt_min hc (hf K)) fun k hk ↦ ?_
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hK k (Nat.succ_le_of_lt hlt))

private lemma exists_acceptedSubseq_interval {α : Type*} {θ : ℕ → α}
    (hfin : ∀ t : ℕ, acceptedSubseq θ t < ⊤) :
    ∀ k : ℕ, ∃ s : ℕ, (acceptedSubseq θ s).toNat ≤ k ∧ k < (acceptedSubseq θ (s + 1)).toNat := by
  have hlt_next : ∀ s : ℕ, (acceptedSubseq θ s).toNat < (acceptedSubseq θ (s + 1)).toNat := by
    intro s
    have hs := ENat.natCast_toNat (hfin s).ne
    have hs1 := ENat.natCast_toNat (hfin (s + 1)).ne
    have hlt := acceptedSubseq_lt_succ (hfin (s + 1))
    rw [← hs, ← hs1] at hlt
    exact ENat.natCast_lt_natCast.mp hlt
  intro k
  induction k with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    simpa only [acceptedSubseq_zero, ENat.toNat_zero] using hlt_next 0
  | succ k ih =>
    obtain ⟨s, hlo, hhi⟩ := ih
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hhi) with hlt | heq
    · exact ⟨s, hlo.trans (Nat.le_succ k), hlt⟩
    · exact ⟨s + 1, heq.symm.le, by have := hlt_next (s + 1); omega⟩

private lemma tendsto_zero_of_sq_tendsto_zero {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hsq : Tendsto (fun n ↦ g n ^ 2) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hsq ⊢
  intro ε hε
  filter_upwards [hsq (ε ^ 2) (sq_pos_of_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg n)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hn
  nlinarith

/-- Global convergence trichotomy for the event-driven first-order method: either
(1) a stationary iterate `∇ F(θ_{ℓ_t}) = 0` with `F(θ_{ℓ_t}) ≤ F(θ_0)` is reached in finite time,
(2) all `ℓ_t` are finite, `liminf δ_k > 0`, and `‖∇ F(θ_k)‖ → 0` as `k → ∞`, or
(3) all `ℓ_t` are finite, `liminf δ_k = 0`, and along an infinite index set `T ⊆ ℕ` of accepted
steps preceded by at least one rejection, both `∑_{t ∈ T} δ_{ℓ_t - 1} ‖∇ F(θ_{ℓ_{t-1}})‖^2 < ∞`
and `∑_{t ∈ T} ‖∇ F(θ_{ℓ_{t-1}})‖^2 / L(C_{ℓ_{t-1}}) < ∞` hold. -/
theorem result_zoutendjik {F : E → ℝ} {fStar : ℝ} (hlb : IsLowerBounded F fStar)
    (hf : IsLocallyLipSmooth F) (θ₀ : E) {δ₀ ρ δBar : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) :
    let θ := thetaSeq F θ₀ δ₀ ρ δBar 0
    let δ := deltaSeq F θ₀ δ₀ ρ δBar 0
    let ℓ := acceptedSubseq θ
    let C := outerCompactSet F θ₀ δ₀ ρ δBar 0
    (∃ t n : ℕ, ℓ t = n ∧ F (θ n) ≤ F θ₀ ∧ ∇ F (θ n) = 0) ∨
      ((∀ t : ℕ, ℓ t < ⊤) ∧
        0 < Filter.liminf (fun k ↦ ((δ k : ℝ) : EReal)) atTop ∧
        Tendsto (fun k ↦ ‖∇ F (θ k)‖) atTop (𝓝 0)) ∨
      ((∀ t : ℕ, ℓ t < ⊤) ∧
        Filter.liminf (fun k ↦ ((δ k : ℝ) : EReal)) atTop = 0 ∧
        ∃ T : Set ℕ, T.Infinite ∧ (∀ t ∈ T, 1 ≤ t) ∧
          Summable (fun t : T ↦ δ ((ℓ t.1).toNat - 1) * ‖∇ F (θ (ℓ (t.1 - 1)).toNat)‖ ^ 2) ∧
          ∀ L : ℕ → ℝ,
            (∀ k, 0 < L k ∧ LipschitzOnWith (L k).toNNReal (∇ F) (C k)) →
            Summable (fun t : T ↦
              ‖∇ F (θ (ℓ (t.1 - 1)).toNat)‖ ^ 2 / L (ℓ (t.1 - 1)).toNat)) := by
  dsimp only
  rcases stationary_or_all_acceptedSubseq_lt_top hf θ₀ hρ_pos hρ_lt hδBar hδ₀_pos hδ₀_le with
      hstat | hall
  · exact Or.inl hstat
  · refine Or.inr ?_
    have hsum_all := summable_deltaSeq_mul_norm_grad_sq hlb θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le
      (fun t ↦ (hall t).1)
    set θ := thetaSeq F θ₀ δ₀ ρ δBar 0
    set δ := deltaSeq F θ₀ δ₀ ρ δBar 0
    set ℓ := acceptedSubseq θ
    set C := outerCompactSet F θ₀ δ₀ ρ δBar 0
    have hfin : ∀ t : ℕ, ℓ t < ⊤ := fun t ↦ (hall t).1
    have hgrad_ne : ∀ t : ℕ, ∇ F (θ (ℓ t).toNat) ≠ 0 := fun t ↦ (hall t).2
    have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦
      (deltaSeq_bounds F θ₀ hδBar hδ₀_pos hδ₀_le (ρ := ρ) (ε := 0) k).1
    have hinterval : ∀ k : ℕ, ∃ s : ℕ, (ℓ s).toNat ≤ k ∧ k < (ℓ (s + 1)).toNat :=
      exists_acceptedSubseq_interval hfin
    have hlt_toNat : ∀ s : ℕ, (ℓ s).toNat < (ℓ (s + 1)).toNat := by
      intro s
      have hs := ENat.natCast_toNat (hfin s).ne
      have hs1 := ENat.natCast_toNat (hfin (s + 1)).ne
      have hlt : ℓ s < ℓ (s + 1) := acceptedSubseq_lt_succ (hfin (s + 1))
      rw [← hs, ← hs1] at hlt
      exact ENat.natCast_lt_natCast.mp hlt
    have hmono_toNat : Monotone (fun t : ℕ ↦ (ℓ t).toNat) :=
      monotone_nat_of_le_succ fun s ↦ (hlt_toNat s).le
    set u : ℕ → EReal := fun k ↦ ((δ k : ℝ) : EReal)
    have hlim_nonneg : (0 : EReal) ≤ Filter.liminf u atTop := by
      rw [Filter.liminf_eq]
      exact le_sSup (Filter.Eventually.of_forall fun k ↦ EReal.coe_nonneg.mpr (hδ_pos k).le)
    rcases eq_or_lt_of_le hlim_nonneg with hlim_zero | hlim_pos
    · refine Or.inr ⟨hfin, hlim_zero.symm, ?_⟩
      set T : Set ℕ := {t : ℕ | 1 ≤ t ∧ (ℓ (t - 1)).toNat + 1 < (ℓ t).toNat}
      have hT_one : ∀ t ∈ T, 1 ≤ t := fun _ ht ↦ ht.1
      have hT_inf : T.Infinite := by
        by_contra hnot_inf
        obtain ⟨M, hM⟩ := (Set.not_infinite.mp hnot_inf).bddAbove
        set k₀ := (ℓ (M + 1)).toNat
        have hstep_ne : ∀ k, k₀ ≤ k → θ (k + 1) ≠ θ k := by
          intro k hk
          obtain ⟨s, hs_lo, hs_hi⟩ := hinterval k
          have hMs : M + 1 ≤ s := by
            by_contra hlt
            have hle : (ℓ (s + 1)).toNat ≤ k₀ := hmono_toNat (by omega)
            omega
          have hs1_not_T : s + 1 ∉ T := fun hsT ↦ by
            have := hM hsT; omega
          have hs_lt_s1 := hlt_toNat s
          have hs1_eq : (ℓ (s + 1)).toNat = (ℓ s).toNat + 1 := by
            by_contra hne_eq
            have hgap : (ℓ s).toNat + 1 < (ℓ (s + 1)).toNat := by omega
            exact hs1_not_T ⟨by omega, by simpa using hgap⟩
          have hk_eq : k = (ℓ s).toNat := by omega
          have hcoe_s1 : ℓ (s + 1) = ((k + 1 : ℕ) : ℕ∞) := by
            have hs1_c := ENat.natCast_toNat (hfin (s + 1)).ne
            rw [← hs1_c, hs1_eq, hk_eq]
          obtain ⟨_, _, hne_k, _⟩ := acceptedSubseq_succ_eq_natCast hcoe_s1
          simpa using hne_k
        have hδ_ge : ∀ k, k₀ ≤ k → δ k₀ ≤ δ k := by
          intro k hk
          induction k with
          | zero =>
            have hk0 : k₀ = 0 := by omega
            rw [hk0]
          | succ k ih =>
            rcases eq_or_lt_of_le hk with heq | hlt
            · rw [heq]
            · have hk' : k₀ ≤ k := Nat.lt_succ_iff.mp hlt
              exact (ih hk').trans
                (deltaSeq_le_succ_of_thetaSeq_succ_ne F θ₀ hδBar hδ₀_pos hδ₀_le (hstep_ne k hk'))
        have hlim_ge : ((δ k₀ : ℝ) : EReal) ≤ Filter.liminf u atTop := by
          rw [Filter.liminf_eq]
          exact le_sSup (Filter.eventually_atTop.mpr
            ⟨k₀, fun k hk ↦ EReal.coe_le_coe_iff.mpr (hδ_ge k hk)⟩)
        have hpos_k₀ : (0 : EReal) < ((δ k₀ : ℝ) : EReal) := EReal.coe_pos.mpr (hδ_pos k₀)
        exact absurd (hpos_k₀.trans_le (hlim_ge.trans_eq hlim_zero.symm)) (lt_irrefl _)
      have hinj : Function.Injective (fun t : T ↦ t.1 - 1) := by
        intro t₁ t₂ heq
        ext
        have h1 := t₁.2.1
        have h2 := t₂.2.1
        dsimp only at heq
        omega
      have hsum_delta :
          Summable (fun t : T ↦ δ ((ℓ t.1).toNat - 1) * ‖∇ F (θ (ℓ (t.1 - 1)).toNat)‖ ^ 2) := by
        have hcomp := hsum_all.comp_injective hinj
        refine hcomp.congr fun t ↦ ?_
        have ht1 : t.1 - 1 + 1 = t.1 := Nat.sub_add_cancel t.2.1
        simp only [Function.comp_apply, ht1]
      refine ⟨T, hT_inf, hT_one, hsum_delta, fun L hL ↦ ?_⟩
      have h1mρ_pos : 0 < 1 - ρ := by linarith
      refine Summable.of_nonneg_of_le (fun t ↦ div_nonneg (sq_nonneg _) (hL _).1.le) (fun t ↦ ?_)
        (hsum_delta.mul_left (alphaUpper / (1 - ρ)))
      set n := (ℓ (t.1 - 1)).toNat
      set m := (ℓ t.1).toNat
      have ht_gap : n + 1 < m := t.2.2
      have ht_sub_succ : t.1 - 1 + 1 = t.1 := Nat.sub_add_cancel t.2.1
      have hn_cast : ℓ (t.1 - 1) = (n : ℕ) := (ENat.natCast_toNat (hfin _).ne).symm
      have hm_cast : ℓ (t.1 - 1 + 1) = (m : ℕ) := by
        rw [ht_sub_succ]; exact (ENat.natCast_toNat (hfin _).ne).symm
      have hplat : ∀ j, n ≤ j → j < m → θ j = θ n := by
        intro j hnj hjm
        refine acceptedSubseq_plateau_const hn_cast hnj ?_
        change (j : ℕ∞) < ℓ (t.1 - 1 + 1)
        rw [hm_cast]
        exact ENat.natCast_lt_natCast.mpr hjm
      have hm2_ge : n ≤ m - 2 := by omega
      have hm2_succ : m - 2 + 1 = m - 1 := by omega
      have hθ_m2 : θ (m - 2) = θ n := hplat (m - 2) hm2_ge (by omega)
      have hθ_m1 : θ (m - 2 + 1) = θ n := by
        rw [hm2_succ]; exact hplat (m - 1) (by omega) (by omega)
      have heq_m2 : θ (m - 2 + 1) = θ (m - 2) := hθ_m1.trans hθ_m2.symm
      have hgrad_m2 : ∇ F (θ (m - 2)) ≠ 0 := by
        rw [hθ_m2]; exact hgrad_ne (t.1 - 1)
      have hsub_m2 : C (m - 2) ⊆ C n :=
        outerCompactSet_subset_of_thetaSeq_const hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le hm2_ge
          (fun j hnj hjm2 ↦ hplat j hnj (by omega))
      have hδ_lo : (1 - ρ) / (L n * alphaUpper) ≤ δ (m - 1) := by
        rw [← hm2_succ]
        exact (le_deltaSeq_of_thetaSeq_succ_eq hf θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le
          hsub_m2 (hL n).1 (hL n).2 heq_m2 hgrad_m2).2
      have hLn_pos := (hL n).1
      have hmul := mul_le_mul_of_nonneg_right hδ_lo (sq_nonneg ‖∇ F (θ n)‖)
      have hdiv_le :
          (1 - ρ) / alphaUpper * (‖∇ F (θ n)‖ ^ 2 / L n) ≤ δ (m - 1) * ‖∇ F (θ n)‖ ^ 2 := by
        calc
          (1 - ρ) / alphaUpper * (‖∇ F (θ n)‖ ^ 2 / L n)
            = (1 - ρ) / (L n * alphaUpper) * ‖∇ F (θ n)‖ ^ 2 := by ring
          _ ≤ δ (m - 1) * ‖∇ F (θ n)‖ ^ 2 := hmul
      have hscale_pos : 0 < alphaUpper / (1 - ρ) := div_pos alphaUpper_pos h1mρ_pos
      have hscaled := mul_le_mul_of_nonneg_left hdiv_le hscale_pos.le
      have hcancel :
          alphaUpper / (1 - ρ) * ((1 - ρ) / alphaUpper * (‖∇ F (θ n)‖ ^ 2 / L n)) =
            ‖∇ F (θ n)‖ ^ 2 / L n := by
        field_simp [alphaUpper_pos.ne', h1mρ_pos.ne']
      linarith
    · refine Or.inl ⟨hfin, hlim_pos, ?_⟩
      have hex_c : ∃ c : ℝ, 0 < c ∧ (c : EReal) < Filter.liminf u atTop := by
        generalize hL : Filter.liminf u atTop = L at hlim_pos
        induction L using EReal.rec with
        | bot => exact absurd hlim_pos (not_lt_bot)
        | coe x =>
          have hx : 0 < x := EReal.coe_pos.mp hlim_pos
          exact ⟨x / 2, half_pos hx, EReal.coe_lt_coe_iff.mpr (half_lt_self hx)⟩
        | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
      obtain ⟨c, hc_pos, hc_lt⟩ := hex_c
      have hev : ∀ᶠ k in atTop, (c : EReal) < u k :=
        Filter.eventually_lt_of_lt_liminf hc_lt
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨δLower, hδLower_pos, hδLower⟩ :=
        exists_pos_forall_le_of_eventually_le hδ_pos hc_pos
          (fun k hk ↦ (EReal.coe_lt_coe_iff.mp (hK k hk)).le)
      have hsum_sq : Summable (fun t : ℕ ↦ ‖∇ F (θ (ℓ t).toNat)‖ ^ 2) :=
        (sum_norm_grad_sq_le_of_delta_lower hlb θ₀ hρ_pos hδBar hδ₀_pos hδ₀_le
          hfin hδLower_pos hδLower).2
      have htend_sub : Tendsto (fun t : ℕ ↦ ‖∇ F (θ (ℓ t).toNat)‖) atTop (𝓝 0) :=
        tendsto_zero_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) hsum_sq.tendsto_atTop_zero
      rw [Metric.tendsto_nhds] at htend_sub ⊢
      intro ε hε
      obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (htend_sub ε hε)
      refine Filter.eventually_atTop.mpr ⟨(ℓ T₀).toNat, fun k hk ↦ ?_⟩
      obtain ⟨s, hs_lo, hs_hi⟩ := hinterval k
      have hT₀_le_s : T₀ ≤ s := by
        by_contra hlt
        have hle : (ℓ (s + 1)).toNat ≤ (ℓ T₀).toNat := hmono_toNat (by omega)
        omega
      have hs_cast : ℓ s = ((ℓ s).toNat : ℕ) := (ENat.natCast_toNat (hfin s).ne).symm
      have hs1_cast : ℓ (s + 1) = ((ℓ (s + 1)).toNat : ℕ) :=
        (ENat.natCast_toNat (hfin (s + 1)).ne).symm
      have hθ_eq : θ k = θ (ℓ s).toNat := by
        refine acceptedSubseq_plateau_const hs_cast hs_lo ?_
        change (k : ℕ∞) < ℓ (s + 1)
        rw [hs1_cast]
        exact ENat.natCast_lt_natCast.mpr hs_hi
      simpa only [hθ_eq] using hT₀ s hT₀_le_s

/-- Variant of `result_zoutendjik` assuming `HasLowerBound F`
(`∃ fStar, IsLowerBounded F fStar`). -/
theorem result_zoutendjik_of_hasLowerBound {F : E → ℝ} (hlb : HasLowerBound F)
    (hf : IsLocallyLipSmooth F) (θ₀ : E) {δ₀ ρ δBar : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) :
    let θ := thetaSeq F θ₀ δ₀ ρ δBar 0
    let δ := deltaSeq F θ₀ δ₀ ρ δBar 0
    let ℓ := acceptedSubseq θ
    let C := outerCompactSet F θ₀ δ₀ ρ δBar 0
    (∃ t n : ℕ, ℓ t = n ∧ F (θ n) ≤ F θ₀ ∧ ∇ F (θ n) = 0) ∨
      ((∀ t : ℕ, ℓ t < ⊤) ∧
        0 < Filter.liminf (fun k ↦ ((δ k : ℝ) : EReal)) atTop ∧
        Tendsto (fun k ↦ ‖∇ F (θ k)‖) atTop (𝓝 0)) ∨
      ((∀ t : ℕ, ℓ t < ⊤) ∧
        Filter.liminf (fun k ↦ ((δ k : ℝ) : EReal)) atTop = 0 ∧
        ∃ T : Set ℕ, T.Infinite ∧ (∀ t ∈ T, 1 ≤ t) ∧
          Summable (fun t : T ↦ δ ((ℓ t.1).toNat - 1) * ‖∇ F (θ (ℓ (t.1 - 1)).toNat)‖ ^ 2) ∧
          ∀ L : ℕ → ℝ,
            (∀ k, 0 < L k ∧ LipschitzOnWith (L k).toNNReal (∇ F) (C k)) →
            Summable (fun t : T ↦
              ‖∇ F (θ (ℓ (t.1 - 1)).toNat)‖ ^ 2 / L (ℓ (t.1 - 1)).toNat)) := by
  obtain ⟨fStar, hfStar⟩ := hasLowerBound_iff_exists_isLowerBounded.mp hlb
  exact result_zoutendjik hfStar hf θ₀ hρ_pos hρ_lt hδBar hδ₀_pos hδ₀_le

end ZoutendijkTrichotomy

end Papers.arxiv_2503_03526
