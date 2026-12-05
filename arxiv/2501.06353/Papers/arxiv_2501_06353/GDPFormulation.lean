module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Stefan Mazzadi, Carl D.
   Laird, Ignacio E. Grossmann, Joshua L. Pulsipher, "Event Constrained Programming",
   arXiv:2501.06353, https://arxiv.org/abs/2501.06353v1, DOI:
   https://doi.org/10.1016/j.compchemeng.2025.109145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2501_06353.EventFeasibility

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# InfiniteOpt Unifying Abstraction, Infinite-Dimensional GDP Exactness, and Hull vs Big-M

Formalization of the unifying `InfiniteOpt` abstraction, finite-dimensional generalized
disjunctive programming (GDP) and continuous Lee--Grossmann Hull vs Big-$M$ relaxations,
one-sided Big-$M$ event strategies (indicator inexactness and non-monotone failure of
conservativeness), exactness of the infinite-dimensional GDP event representation, and the
$\delta$-regularized GDP disjunction with its two-sided CNF-coupled Big-$M$ reformulation from
Ovalle, Mazzadi, Laird, Grossmann, and Pulsipher, *Event Constrained Programming*
(`arXiv:2501.06353v1`), proved under standard Lean axioms.

## Main declarations
- **Unifying `InfiniteOpt` abstraction**: `IsInfiniteOptFeasible`, `eventMeasureOp`,
  `isInfiniteOptFeasible_eventMeasureOp_iff`,
  `isInfiniteOptFeasible_logicAll_iff_isMeasureJCCFeasible`.
- **Finite GDP & Hull vs Big-$M$**: `IsGeneralGDPFeasible`, `IsContinuousBigMRelaxation`,
  `IsHullRelaxation`, `IsHullRelaxation.isContinuousBigMRelaxation`,
  `hull_strictly_tighter_than_bigM`.
- **One-sided Big-$M$ strategies**: `IsOneSidedEventBigM`, `exists_isOneSidedEventBigM_iff`,
  `exists_isOneSidedEventBigM_inexact_indicator`,
  `isOneSidedEventBigM_not_isMeasureEventFeasible_logicNot`, `IsSingleBinaryEventBigM`,
  `IsWeightedDiscreteBigMAnd`.
- **Infinite-dimensional GDP & $\delta$-regularized two-sided Big-$M$**:
  `IsGDPConstraintDisjunction`, `IsGDPImplicationDisjunction`, `isGDPConstraintDisjunction_iff`,
  `IsInfiniteGDPFeasible`, `isInfiniteGDPFeasible_iff`, `IsDeltaGDPDisjunction`,
  `tendsto_measureReal_strip_nhdsWithin_zero`, `IsDeltaInfiniteGDPFeasible`,
  `IsTwoSidedGDPBigM`, `isTwoSidedGDPBigM_iff_isDeltaInfiniteGDPFeasible`,
  `exists_isTwoSidedGDPBigM_iff_isEventProgramFeasible`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2501.06353v1`):
- `\label{sec:abstraction}`, `\eqref{eq:infiniteopt_form}`, `\eqref{eq:chance_measure}`,
  `\eqref{eq:event_form}`: `IsInfiniteOptFeasible`, `eventMeasureOp`,
  `isInfiniteOptFeasible_eventMeasureOp_iff`,
  `isInfiniteOptFeasible_logicAll_iff_isMeasureJCCFeasible`.
- `\label{sec:gdp}`, `\eqref{eqn:gdp.general}`, `\label{sec:gdp_solution_techniques}`:
  `IsGeneralGDPFeasible`, `isGeneralGDPFeasible_iff_implication`, `IsContinuousBigMRelaxation`,
  `IsHullRelaxation`, `IsHullRelaxation.isContinuousBigMRelaxation`,
  `hull_strictly_tighter_than_bigM`.
- `\label{sec:previous_strategies}`, `\eqref{eq:event_bigm}`, `\eqref{eq:infinite_bigm_and}`,
  `\eqref{eq:finite_bigm_and}`: `IsOneSidedEventBigM`, `exists_isOneSidedEventBigM_iff`,
  `exists_isOneSidedEventBigM_inexact_indicator`,
  `isOneSidedEventBigM_not_isMeasureEventFeasible_logicNot`, `IsSingleBinaryEventBigM`,
  `IsWeightedDiscreteBigMAnd`.
- `\label{sec:gdp-representation}`, `\eqref{eq:gdp_disjunctions}`, `\eqref{eq:event_logic}`,
  `\eqref{eq:gdp_event_constraint}`, `\eqref{eq:infinite_gdp}`,
  `\eqref{eq:right_side}`, `\eqref{eq:right_disjunct}`, `\eqref{eq:union}`,
  `\eqref{eq:intersect}`, `\eqref{eq:all_space}`, `\eqref{eq:left_side}`:
  `IsGDPConstraintDisjunction`, `IsGDPImplicationDisjunction`, `logicExactly_one_pair_neg`,
  `isGDPConstraintDisjunction_iff`, `IsInfiniteGDPFeasible`, `isInfiniteGDPFeasible_iff`.
- `\label{sec:gdp_solution_techniques}`, `\eqref{eq:gdp_disjunctions_delta}`,
  `\eqref{eq:infinite_gdp_BM}`: `IsDeltaGDPDisjunction`, `isDeltaGDPDisjunction_iff_of_pos`,
  `tendsto_measureReal_strip_nhdsWithin_zero`, `IsDeltaInfiniteGDPFeasible`, `IsTwoSidedGDPBigM`,
  `isTwoSidedGDPBigM_iff_isDeltaInfiniteGDPFeasible`,
  `exists_isTwoSidedGDPBigM_iff_isEventProgramFeasible`.

## Formalization Notes
None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2501_06353

private lemma ite_eq_indicator_one {D : Type*} (p : D → Prop) [DecidablePred p] :
    (fun d ↦ if p d then (1 : ℝ) else 0) = {d | p d}.indicator (1 : D → ℝ) := by
  ext d; by_cases hp : p d <;> simp [hp]

/-! ### 1. General InfiniteOpt unifying abstraction and event-measure operator -/

section InfiniteOptAbstraction
variable {Z Q DQ D : Type*} {m n : ℕ} {Zset : Set Z} {Qset : Set (D → Q)}
  {diffOp : (D → Q) → (D → DQ)} {z : Z} {q : D → Q}

/-- Unifying `InfiniteOpt` feasibility predicate with differential and measure operators. -/
def IsInfiniteOptFeasible (Zset : Set Z) (Qset : Set (D → Q)) (diffOp : (D → Q) → (D → DQ))
    (g : Fin m → Z → (D → DQ) → Q → D → ℝ) (measH : Z → (D → DQ) → (D → Q) → ℝ)
    (z : Z) (q : D → Q) : Prop :=
  z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z (diffOp q) (q d) d ≤ 0) ∧ 0 ≤ measH z (diffOp q) q
@[simp, grind =] theorem isInfiniteOptFeasible_iff {g : Fin m → Z → (D → DQ) → Q → D → ℝ}
    {measH : Z → (D → DQ) → (D → Q) → ℝ} : IsInfiniteOptFeasible Zset Qset diffOp g measH z q ↔
      z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z (diffOp q) (q d) d ≤ 0) ∧
        0 ≤ measH z (diffOp q) q := by exact Iff.rfl

variable [MeasurableSpace D] (P : Measure D) (Zset Qset diffOp)

/-- Scalar event-measure operator `P.real (eventSatisfiedSet Ω h) - α`. -/
noncomputable def eventMeasureOp (Ω : EventLogic n) (α : ℝ) (h : Fin n → D → ℝ) : ℝ :=
  P.real (eventSatisfiedSet Ω h) - α
lemma eventMeasureOp_def (Ω : EventLogic n) (α : ℝ) :
    eventMeasureOp P Ω α = fun h ↦ P.real (eventSatisfiedSet Ω h) - α := by rfl
@[simp, grind =] lemma eventMeasureOp_apply (Ω : EventLogic n) (α : ℝ) (h : Fin n → D → ℝ) :
    eventMeasureOp P Ω α h = P.real (eventSatisfiedSet Ω h) - α := by rfl
theorem nonneg_eventMeasureOp_iff {P : Measure D} {Ω : EventLogic n} {α : ℝ}
    {h : Fin n → D → ℝ} : 0 ≤ eventMeasureOp P Ω α h ↔ IsMeasureEventFeasible P Ω h α := by
  rw [eventMeasureOp_apply, isMeasureEventFeasible_iff, sub_nonneg]
/-- Substituting `eventMeasureOp` into `IsInfiniteOptFeasible` yields `IsEventProgramFeasible`. -/
theorem isInfiniteOptFeasible_eventMeasureOp_iff (g : Fin m → Z → (D → DQ) → Q → D → ℝ)
    (Ω : EventLogic n) (h : Z → (D → DQ) → Q → Fin n → D → ℝ) (α : ℝ) (z : Z) (q : D → Q) :
    IsInfiniteOptFeasible Zset Qset diffOp g
        (fun z' dq' q' ↦ eventMeasureOp P Ω α (fun i d ↦ h z' dq' (q' d) i d)) z q ↔
      IsEventProgramFeasible P Zset Qset (fun j z' q' d ↦ g j z' (diffOp q') (q' d) d) Ω
        (fun z' q' i d ↦ h z' (diffOp q') (q' d) i d) α z q := by
  rw [isInfiniteOptFeasible_iff, isEventProgramFeasible_iff, nonneg_eventMeasureOp_iff]
theorem nonneg_eventMeasureOp_logicAll_iff_isMeasureJCCFeasible {X : Type*}
    (h : Fin n → X → D → ℝ) (ε : ℝ) (x : X) :
    0 ≤ eventMeasureOp P logicAll (1 - ε) (fun i ξ ↦ h i x ξ) ↔
      ChanceConstrained.IsMeasureJCCFeasible P h ε x := by
  rw [nonneg_eventMeasureOp_iff, isMeasureEventFeasible_logicAll_iff_isMeasureJCCFeasible]
/-- Removing `diffOp` and choosing `Ω = logicAll` at `α = 1 - ε` recovers two-stage JCC. -/
theorem isInfiniteOptFeasible_logicAll_iff_isMeasureJCCFeasible (g : Fin m → Z → Q → D → ℝ)
    (h : Fin n → Z → Q → D → ℝ) (ε : ℝ) (z : Z) (q : D → Q) :
    IsInfiniteOptFeasible Zset Qset diffOp (fun j z' _ qd ξ ↦ g j z' qd ξ)
        (fun z' _ q' ↦ eventMeasureOp P logicAll (1 - ε) (fun i ξ ↦ h i z' (q' ξ) ξ)) z q ↔
      z ∈ Zset ∧ q ∈ Qset ∧ (∀ j ξ, g j z (q ξ) ξ ≤ 0) ∧
        ChanceConstrained.IsMeasureJCCFeasible P
          (fun i (zq : Z × (D → Q)) ξ ↦ h i zq.1 (zq.2 ξ) ξ) ε (z, q) := by
  rw [isInfiniteOptFeasible_iff, nonneg_eventMeasureOp_iff,
    ← isMeasureEventFeasible_logicAll_iff_isMeasureJCCFeasible P
      (fun i (zq : Z × (D → Q)) ξ ↦ h i zq.1 (zq.2 ξ) ξ) ε (z, q)]
end InfiniteOptAbstraction

/-! ### 2. Finite-dimensional GDP and continuous Lee--Grossmann Hull vs Big-M relaxations -/

section GeneralGDPAndHull
variable {X E : Type*} {J K m p : ℕ} {Xset : Set X} {g : Fin J → X → ℝ}
  {rX : Fin K → Fin m → Fin p → X → ℝ} {Ω : (Fin K → Fin m → Bool) → Bool} {xX : X}
  {Y : Fin K → Fin m → Bool} {B : Set E} {r : Fin m → E → ℝ} {M : Fin m → ℝ} {x : E}
  {y : Fin m → ℝ} {v : Fin m → E}

/-- Finite-dimensional generalized disjunctive program feasibility with `EXACTLY(1, Y_k)`. -/
def IsGeneralGDPFeasible (Xset : Set X) (g : Fin J → X → ℝ) (r : Fin K → Fin m → Fin p → X → ℝ)
    (Ω : (Fin K → Fin m → Bool) → Bool) (x : X) (Y : Fin K → Fin m → Bool) : Prop :=
  x ∈ Xset ∧ (∀ j, g j x ≤ 0) ∧ (∀ k, ∃ i, Y k i = true ∧ ∀ s, r k i s x ≤ 0) ∧
    (∀ k, logicExactly 1 (Y k) = true) ∧ Ω Y = true
@[simp, grind =] theorem isGeneralGDPFeasible_iff : IsGeneralGDPFeasible Xset g rX Ω xX Y ↔
    xX ∈ Xset ∧ (∀ j, g j xX ≤ 0) ∧ (∀ k, ∃ i, Y k i = true ∧ ∀ s, rX k i s xX ≤ 0) ∧
      (∀ k, logicExactly 1 (Y k) = true) ∧ Ω Y = true := by exact Iff.rfl
theorem logicExactly_one_eq_true_iff_existsUnique {b : Fin m → Bool} :
    logicExactly 1 b = true ↔ ∃! i, b i = true := by
  rw [logicExactly_eq_true_iff, Finset.card_eq_one]
  simp only [Finset.eq_singleton_iff_unique_mem, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl
/-- Under `EXACTLY(1, Y_k)`, existential disjunct satisfaction matches one-way implication. -/
theorem isGeneralGDPFeasible_iff_implication : IsGeneralGDPFeasible Xset g rX Ω xX Y ↔
    xX ∈ Xset ∧ (∀ j, g j xX ≤ 0) ∧ (∀ k i, Y k i = true → ∀ s, rX k i s xX ≤ 0) ∧
      (∀ k, logicExactly 1 (Y k) = true) ∧ Ω Y = true := by
  rw [isGeneralGDPFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hdisj, hex, hΩ⟩ ↦ ⟨fun k i hYi ↦ ?_, hex, hΩ⟩,
      fun ⟨himp, hex, hΩ⟩ ↦ ⟨fun k ↦ ?_, hex, hΩ⟩⟩
  · rcases logicExactly_one_eq_true_iff_existsUnique.mp (hex k) with ⟨_, _, huniq⟩
    rcases hdisj k with ⟨i₁, hYi₁, hr₁⟩; exact ((huniq i hYi).trans (huniq i₁ hYi₁).symm) ▸ hr₁
  · rcases logicExactly_one_eq_true_iff_existsUnique.mp (hex k) with ⟨i, hYi, _⟩
    exact ⟨i, hYi, himp k i hYi⟩

/-- Continuous Big-$M$ relaxation of `r i x ≤ 0` over `B : Set E` with simplex weights `y`. -/
def IsContinuousBigMRelaxation (B : Set E) (r : Fin m → E → ℝ) (M : Fin m → ℝ) (x : E)
    (y : Fin m → ℝ) : Prop :=
  x ∈ B ∧ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ i, r i x ≤ M i * (1 - y i)
@[simp, grind =] theorem isContinuousBigMRelaxation_iff : IsContinuousBigMRelaxation B r M x y ↔
    x ∈ B ∧ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ i, r i x ≤ M i * (1 - y i) := by exact Iff.rfl

section VectorSpaceHull
variable [AddCommGroup E] [Module ℝ E]
/-- Continuous Lee--Grossmann Hull Reformulation disaggregating `x = ∑ i, v i` over `B`. -/
def IsHullRelaxation (B : Set E) (r : Fin m → E → ℝ) (x : E) (y : Fin m → ℝ)
    (v : Fin m → E) : Prop :=
  x = ∑ i, v i ∧ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧
    (∀ i, 0 < y i → (y i)⁻¹ • v i ∈ B ∧ r i ((y i)⁻¹ • v i) ≤ 0) ∧ ∀ i, y i = 0 → v i = 0
@[simp, grind =] theorem isHullRelaxation_iff : IsHullRelaxation B r x y v ↔ x = ∑ i, v i ∧
    (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧
    (∀ i, 0 < y i → (y i)⁻¹ • v i ∈ B ∧ r i ((y i)⁻¹ • v i) ≤ 0) ∧
    ∀ i, y i = 0 → v i = 0 := by exact Iff.rfl
theorem isHullRelaxation_of_disjunct {Y : Fin m → Bool} (hx : x ∈ B)
    (hex : logicExactly 1 Y = true) (hr : ∀ i, Y i = true → r i x ≤ 0) :
    IsHullRelaxation B r x (fun i ↦ if Y i = true then 1 else 0)
      (fun i ↦ if Y i = true then x else 0) := by
  rcases logicExactly_one_eq_true_iff_existsUnique.mp hex with ⟨i₀, hYi₀, huniq⟩
  have hY_eq : ∀ i, (Y i = true) ↔ i = i₀ := fun i ↦ ⟨huniq i, fun h ↦ h ▸ hYi₀⟩
  refine ⟨by simp [hY_eq], fun _ ↦ by dsimp only; split_ifs <;> norm_num, by simp [hY_eq],
    fun i hpos ↦ ?_, fun i hy0 ↦ ?_⟩
  · by_cases hYi : Y i = true <;> [simp [hYi, hx, hr i hYi]; simp [hYi] at hpos]
  · by_cases hYi : Y i = true <;> [simp [hYi] at hy0; simp [hYi]]
/-- Hull-to-Big-$M$ dominance (`Hull ⊆ BigM`) for convex `B` and convex `r i` bounded by `M i`. -/
theorem IsHullRelaxation.isContinuousBigMRelaxation (hB : Convex ℝ B)
    (hr : ∀ i, ConvexOn ℝ B (r i)) (hM : ∀ i, ∀ z ∈ B, r i z ≤ M i)
    (hhull : IsHullRelaxation B r x y v) : IsContinuousBigMRelaxation B r M x y := by
  rcases hhull with ⟨hx_eq, hy_nn, hy_sum, hv_pos, hv_zero⟩
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, 0 < y j₀ := by
    by_contra hall; push Not at hall
    linarith [show ∑ j, y j = 0 from Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hy_nn j)]
  let p : Fin m → E := fun j ↦ if 0 < y j then (y j)⁻¹ • v j else (y j₀)⁻¹ • v j₀
  have hp_mem : ∀ j, p j ∈ B := fun j ↦ by
    dsimp only [p]; split_ifs with hj <;> [exact (hv_pos j hj).1; exact (hv_pos j₀ hj₀).1]
  have hyp_eq : ∀ j, y j • p j = v j := fun j ↦ by
    dsimp only [p]; split_ifs with hj
    · rw [smul_smul, mul_inv_cancel₀ hj.ne', one_smul]
    · have hyj0 := le_antisymm (not_lt.mp hj) (hy_nn j); rw [hyj0, zero_smul, hv_zero j hyj0]
  have hx_combo : x = ∑ j, y j • p j :=
    hx_eq.trans (Finset.sum_congr rfl fun j _ ↦ (hyp_eq j).symm)
  refine ⟨hx_combo ▸ hB.sum_mem (fun j _ ↦ hy_nn j) hy_sum (fun j _ ↦ hp_mem j),
    hy_nn, hy_sum, fun i ↦ ?_⟩
  have hjensen : r i x ≤ ∑ j, y j * r i (p j) := by
    rw [hx_combo]
    simpa [smul_eq_mul] using (hr i).map_sum_le (fun j _ ↦ hy_nn j) hy_sum (fun j _ ↦ hp_mem j)
  have hterm : ∑ j, y j * r i (p j) ≤ ∑ j, (y j - if j = i then y i else 0) * M i := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, sub_self, zero_mul]; dsimp only [p]; split_ifs with hi
      · exact mul_nonpos_of_nonneg_of_nonpos (hy_nn j) (hv_pos j hi).2
      · simp [le_antisymm (not_lt.mp hi) (hy_nn j)]
    · simp only [hji, ↓reduceIte, sub_zero]
      exact mul_le_mul_of_nonneg_left (hM i _ (hp_mem j)) (hy_nn j)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i] at hterm
  simp only [Finset.mem_univ, ↓reduceIte, hy_sum] at hterm; linarith
theorem IsHullRelaxation.isContinuousBigMRelaxation_of_univ (hB : Convex ℝ B)
    (hr : ∀ i, ConvexOn ℝ Set.univ (r i)) (hM : ∀ i, ∀ z ∈ B, r i z ≤ M i)
    (hhull : IsHullRelaxation B r x y v) : IsContinuousBigMRelaxation B r M x y :=
  hhull.isContinuousBigMRelaxation hB (fun i ↦ (hr i).subset (subset_univ B) hB) hM
end VectorSpaceHull

/-- Concrete 1D convex disjunct pair `r₀(x) = (x + 1)²`, `r₁(x) = (x - 1)²`. -/
def quadDisjunctPair : Fin 2 → ℝ → ℝ := ![fun x ↦ (x + 1) ^ 2, fun x ↦ (x - 1) ^ 2]
lemma quadDisjunctPair_def :
    quadDisjunctPair = ![fun x ↦ (x + 1) ^ 2, fun x ↦ (x - 1) ^ 2] := by rfl
@[simp, grind =] lemma quadDisjunctPair_zero (x : ℝ) :
    quadDisjunctPair 0 x = (x + 1) ^ 2 := by rfl
@[simp, grind =] lemma quadDisjunctPair_one (x : ℝ) :
    quadDisjunctPair 1 x = (x - 1) ^ 2 := by rfl
private lemma convexOn_univ_sq_add_const (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (x + c) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha _ hab ↦ ?_⟩
  have hdiff := mul_nonneg (mul_nonneg ha (show 0 ≤ 1 - a by linarith)) (sq_nonneg (x - y))
  simp only [smul_eq_mul, show b = 1 - a by linarith]
  linarith [show a * (x + c) ^ 2 + (1 - a) * (y + c) ^ 2 - (a * x + (1 - a) * y + c) ^ 2 =
    a * (1 - a) * (x - y) ^ 2 by ring]
theorem convexOn_and_le_nine_quadDisjunctPair : (∀ i, ConvexOn ℝ Set.univ (quadDisjunctPair i)) ∧
    ∀ i, ∀ z ∈ Icc (-2 : ℝ) 2, quadDisjunctPair i z ≤ 9 := by
  refine ⟨fun i ↦ ?_, fun i z ⟨hz1, hz2⟩ ↦ ?_⟩
  · fin_cases i
    · exact convexOn_univ_sq_add_const 1
    · exact (show quadDisjunctPair 1 = fun x ↦ (x + -1) ^ 2 by ext x; simp [sub_eq_add_neg]) ▸
        convexOn_univ_sq_add_const (-1)
  · fin_cases i <;> dsimp <;> [rw [quadDisjunctPair_zero]; rw [quadDisjunctPair_one]] <;>
      nlinarith
private lemma perspective_sq_zero {y v c : ℝ} (hy : 0 ≤ y)
    (hpos : 0 < y → (y⁻¹ * v + c) ^ 2 ≤ 0) (hz : y = 0 → v = 0) : v = -c * y := by
  by_cases h0 : 0 < y
  · have hmul := congrArg (y * ·) (show y⁻¹ * v + c = 0 by simpa using hpos h0)
    simp only [mul_add, mul_inv_cancel_left₀ h0.ne', mul_zero] at hmul; linarith
  · have hy0 := le_antisymm (not_lt.mp h0) hy; rw [hz hy0, hy0, mul_zero]
/-- Strict tightness of Lee--Grossmann Hull over continuous Big-$M$ (`BigM ⊈ Hull`) at `x = 5 / 4`
even under the tightest Big-$M$ constants `M₀ = M₁ = 9` on `[-2, 2]`. -/
theorem hull_strictly_tighter_than_bigM :
    IsContinuousBigMRelaxation (Icc (-2 : ℝ) 2) quadDisjunctPair ![9, 9] (5 / 4) ![1 / 4, 3 / 4] ∧
      ¬ ∃ y v, IsHullRelaxation (Icc (-2 : ℝ) 2) quadDisjunctPair (5 / 4) y v := by
  refine ⟨⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num,
    fun i ↦ by fin_cases i <;> simp <;> norm_num⟩,
    fun ⟨y, v, hx_eq, hy_nn, hy_sum, hv_pos, hv_z⟩ ↦ ?_⟩
  have hv0 := perspective_sq_zero (hy_nn 0) (fun h ↦ by simpa using (hv_pos 0 h).2) (hv_z 0)
  have hv1 := perspective_sq_zero (hy_nn 1)
    (fun h ↦ by simpa [sub_eq_add_neg] using (hv_pos 1 h).2) (hv_z 1)
  rw [Fin.sum_univ_two] at hx_eq hy_sum; linarith [hy_nn 0]
end GeneralGDPAndHull

/-! ### 3. One-sided Big-M event strategies, indicator inexactness, and non-monotone failure -/

section OneSidedBigM
variable {D : Type*} {K n : ℕ} {M : Fin n → ℝ} {h : Fin n → D → ℝ} {α : ℝ}

section MeasureBigM
variable [MeasurableSpace D] {P : Measure D} {Ω : EventLogic n}
/-- One-sided Big-$M$ event constraint formulation with binary indicator `y : D → Fin n → ℝ`. -/
def IsOneSidedEventBigM (P : Measure D) (Ω : EventLogic n) (M : Fin n → ℝ)
    (h : Fin n → D → ℝ) (α : ℝ) (y : D → Fin n → ℝ) : Prop :=
  (∀ d i, Optimization.IsBinary (y d i)) ∧ (∀ i d, h i d ≤ (1 - y d i) * M i) ∧
    Measurable (fun d ↦ if Ω (fun i ↦ decide (y d i = 1)) = true then (1 : ℝ) else 0) ∧
    α ≤ ∫ d, (if Ω (fun i ↦ decide (y d i = 1)) = true then (1 : ℝ) else 0) ∂P
@[simp, grind =] theorem isOneSidedEventBigM_iff {y : D → Fin n → ℝ} :
    IsOneSidedEventBigM P Ω M h α y ↔ (∀ d i, Optimization.IsBinary (y d i)) ∧
      (∀ i d, h i d ≤ (1 - y d i) * M i) ∧
      Measurable (fun d ↦ if Ω (fun i ↦ decide (y d i = 1)) = true then (1 : ℝ) else 0) ∧
      α ≤ ∫ d, (if Ω (fun i ↦ decide (y d i = 1)) = true then (1 : ℝ) else 0) ∂P := by
  exact Iff.rfl
private lemma measurableSet_of_ite_one_zero {p : D → Prop} [DecidablePred p]
    (hm : Measurable (fun d ↦ if p d then (1 : ℝ) else 0)) : MeasurableSet {d : D | p d} :=
  (show {d : D | p d} = (fun d ↦ if p d then (1 : ℝ) else 0) ⁻¹' Ioi 0 by
    ext d; by_cases hp : p d <;> simp [hp]) ▸ hm measurableSet_Ioi
/-- Monotone soundness of one-sided Big-$M$ on finite measures. -/
theorem IsOneSidedEventBigM.isMeasureEventFeasible [IsFiniteMeasure P] {y : D → Fin n → ℝ}
    (hΩ : IsMonotoneLogic Ω) (hy : IsOneSidedEventBigM P Ω M h α y) :
    IsMeasureEventFeasible P Ω h α := by
  rcases hy with ⟨_, hbigM, hmeas, hint⟩
  rw [ite_eq_indicator_one, integral_indicator_one (measurableSet_of_ite_one_zero hmeas)] at hint
  refine isMeasureEventFeasible_iff.mpr (hint.trans (measureReal_mono fun d hd ↦ ?_))
  rw [mem_eventSatisfiedSet_iff]
  refine Bool.le_iff_imp.mp ((isMonotoneLogic_iff.mp hΩ) fun i ↦ ?_) hd
  rw [Bool.le_iff_imp, constraintBool_apply, decide_eq_true_eq, decide_eq_true_eq]
  intro hy1; have hb := hbigM i d; rw [hy1, sub_self, zero_mul] at hb; exact hb
/-- Projection exactness of one-sided Big-$M$ for monotone `Ω` when `∀ i d, h i d ≤ M i`. -/
theorem exists_isOneSidedEventBigM_iff [IsFiniteMeasure P] (hΩ : IsMonotoneLogic Ω)
    (hh : ∀ i, Measurable (h i)) (hM : ∀ i d, h i d ≤ M i) :
    (∃ y, IsOneSidedEventBigM P Ω M h α y) ↔ IsMeasureEventFeasible P Ω h α := by
  refine ⟨fun ⟨_, hy⟩ ↦ hy.isMeasureEventFeasible hΩ, fun hfeas ↦ ?_⟩
  have hm := measurableSet_eventSatisfiedSet Ω h hh
  have hfn : (fun d ↦ if Ω (fun i ↦ decide ((if h i d ≤ 0 then (1 : ℝ) else 0) = 1)) = true
      then (1 : ℝ) else 0) = (eventSatisfiedSet Ω h).indicator (1 : D → ℝ) := by
    ext d; have hcb : (fun i ↦ decide ((if h i d ≤ 0 then (1 : ℝ) else 0) = 1)) =
        constraintBool h d := by
      ext i; rw [constraintBool_apply]; by_cases hid : h i d ≤ 0 <;> simp [hid]
    rw [hcb]; by_cases hd : Ω (constraintBool h d) = true <;> simp [mem_eventSatisfiedSet_iff, hd]
  refine ⟨fun d i ↦ if h i d ≤ 0 then 1 else 0, fun _ _ ↦ Optimization.isBinary_ite _,
    fun i d ↦ by by_cases hid : h i d ≤ 0 <;> simp [hid, hM i d],
    hfn ▸ measurable_const.indicator hm, ?_⟩
  rw [hfn, integral_indicator_one hm]; exact isMeasureEventFeasible_iff.mp hfeas
/-- Single-binary `AND` specialization of one-sided Big-$M$ with scalar `y : D → ℝ`. -/
def IsSingleBinaryEventBigM (P : Measure D) (M : Fin n → ℝ) (h : Fin n → D → ℝ) (α : ℝ)
    (y : D → ℝ) : Prop :=
  (∀ d, Optimization.IsBinary (y d)) ∧ (∀ i d, h i d ≤ (1 - y d) * M i) ∧
    Measurable y ∧ α ≤ ∫ d, y d ∂P
@[simp, grind =] theorem isSingleBinaryEventBigM_iff {y : D → ℝ} :
    IsSingleBinaryEventBigM P M h α y ↔ (∀ d, Optimization.IsBinary (y d)) ∧
      (∀ i d, h i d ≤ (1 - y d) * M i) ∧ Measurable y ∧ α ≤ ∫ d, y d ∂P := by exact Iff.rfl
theorem IsSingleBinaryEventBigM.isOneSidedEventBigM_logicAll {y : D → ℝ} (hn : 0 < n)
    (hy : IsSingleBinaryEventBigM P M h α y) :
    IsOneSidedEventBigM P logicAll M h α (fun d _ ↦ y d) := by
  rcases hy with ⟨hbin, hbigM, hmeas, hint⟩
  have hfn : (fun d ↦ if logicAll (fun _ : Fin n ↦ decide (y d = 1)) = true
      then (1 : ℝ) else 0) = y := by
    ext d; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rcases (Optimization.isBinary_iff _).mp (hbin d) with h0 | h1 <;>
      [simp [logicAll_apply, h0]; simp [logicAll_apply, h1]]
  refine ⟨fun d _ ↦ hbin d, hbigM, ?_, ?_⟩ <;> [rw [hfn]; rw [hfn]] <;> assumption
theorem exists_isSingleBinaryEventBigM_iff_logicAll (hn : 0 < n) (hM : ∀ i, 0 ≤ M i) :
    (∃ y, IsSingleBinaryEventBigM P M h α y) ↔
      ∃ yVec, IsOneSidedEventBigM P logicAll M h α yVec := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨fun d _ ↦ y d, hy.isOneSidedEventBigM_logicAll hn⟩,
    fun ⟨yVec, hbin, hbigM, hmeas, hint⟩ ↦ ⟨fun d ↦ if logicAll (fun i ↦ decide (yVec d i = 1)) =
      true then 1 else 0, fun _ ↦ Optimization.isBinary_ite _, fun i d ↦ ?_, hmeas, hint⟩⟩
  by_cases hall : logicAll (fun j ↦ decide (yVec d j = 1)) = true
  · have hb := hbigM i d
    rw [decide_eq_true_eq.mp (logicAll_eq_true_iff.mp hall i), sub_self, zero_mul] at hb
    simp [hall, hb]
  · simp only [hall, Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul]
    rcases (Optimization.isBinary_iff _).mp (hbin d i) with h0 | h1
    · simpa [h0] using hbigM i d
    · have hb := hbigM i d; rw [h1, sub_self, zero_mul] at hb; exact hb.trans (hM i)
end MeasureBigM

private lemma restrict_unit_real_Iic {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic c) = c := by
  have hinter : Iic c ∩ Icc (0 : ℝ) 1 = Icc 0 c := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans hc1⟩⟩
  rw [Measure.real, Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hc0]
/-- Indicator inexactness of one-sided Big-$M$ under `logicAll` on `volume.restrict (Icc 0 1)`. -/
theorem exists_isOneSidedEventBigM_inexact_indicator :
    ∃ y : ℝ → Fin 1 → ℝ, IsOneSidedEventBigM (volume.restrict (Icc (0 : ℝ) 1)) logicAll
      (fun _ ↦ 1) (fun _ _ ↦ -1) (1 / 2) y ∧
      ∀ t ∈ Ioc (1 / 2 : ℝ) 1, (-1 : ℝ) ≤ 0 ∧ y t 0 = 0 := by
  let y : ℝ → Fin 1 → ℝ := fun t _ ↦ if t ≤ 1 / 2 then 1 else 0
  have hfn : (fun t : ℝ ↦ if logicAll (fun i : Fin 1 ↦ decide (y t i = 1)) = true
      then (1 : ℝ) else 0) = (Iic (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) := by
    ext t; simp only [logicAll_apply, y]; split_ifs <;> simp_all
  refine ⟨y, ⟨fun _ _ ↦ Optimization.isBinary_ite _,
    fun _ _ ↦ by dsimp [y]; split_ifs <;> norm_num,
    hfn ▸ measurable_const.indicator measurableSet_Iic, ?_⟩,
    fun t ⟨htgt, _⟩ ↦ ⟨by norm_num, ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr htgt hle).elim⟩⟩
  rw [hfn, integral_indicator_one measurableSet_Iic,
    restrict_unit_real_Iic (by norm_num) (by norm_num)]
/-- Failure of conservativeness of one-sided Big-$M$ for non-monotone `logicNot logicAll`. -/
theorem isOneSidedEventBigM_not_isMeasureEventFeasible_logicNot :
    IsOneSidedEventBigM (volume.restrict (Icc (0 : ℝ) 1)) (logicNot (logicAll : EventLogic 1))
        (fun _ ↦ 1) (fun _ : Fin 1 ↦ fun _ ↦ -1) 1 (fun _ _ ↦ 0) ∧
      ¬ IsMeasureEventFeasible (volume.restrict (Icc (0 : ℝ) 1))
          (logicNot (logicAll : EventLogic 1)) (fun _ : Fin 1 ↦ fun _ ↦ -1) 1 := by
  have hfn : (fun _ : ℝ ↦
      if logicNot (logicAll : EventLogic 1) (fun _ ↦ decide ((0 : ℝ) = 1)) = true
      then (1 : ℝ) else 0) = (univ : Set ℝ).indicator (1 : ℝ → ℝ) := by
    ext t; simp [logicAll_apply]
  refine ⟨⟨fun _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ by norm_num,
    hfn ▸ measurable_const.indicator MeasurableSet.univ, ?_⟩, ?_⟩
  · rw [hfn, integral_indicator_one MeasurableSet.univ]
    exact (restrict_unit_real_Iic zero_le_one le_rfl).symm.le.trans
      (measureReal_mono (subset_univ _))
  · have hempty : eventSatisfiedSet (logicNot (logicAll : EventLogic 1))
        (fun _ : Fin 1 ↦ fun _ : ℝ ↦ (-1 : ℝ)) = (∅ : Set ℝ) := by
      ext t; simp [mem_eventSatisfiedSet_iff, logicAll_apply, constraintBool_apply]
    rw [isMeasureEventFeasible_iff, hempty, measureReal_empty]; norm_num
/-- Weighted finite-discretization Big-$M$ `AND` constraint over grid points `d : Fin K → D`. -/
def IsWeightedDiscreteBigMAnd (d : Fin K → D) (p : D → ℝ) (M : Fin n → ℝ)
    (h : Fin n → D → ℝ) (α : ℝ) (y : Fin K → ℝ) : Prop :=
  (∀ k, Optimization.IsBinary (y k)) ∧ (∀ i k, h i (d k) ≤ (1 - y k) * M i) ∧
    α ≤ (K : ℝ)⁻¹ * ∑ k, y k * p (d k)
@[simp, grind =] theorem isWeightedDiscreteBigMAnd_iff {d : Fin K → D} {p : D → ℝ}
    {y : Fin K → ℝ} : IsWeightedDiscreteBigMAnd d p M h α y ↔
      (∀ k, Optimization.IsBinary (y k)) ∧ (∀ i k, h i (d k) ≤ (1 - y k) * M i) ∧
      α ≤ (K : ℝ)⁻¹ * ∑ k, y k * p (d k) := by exact Iff.rfl
theorem IsWeightedDiscreteBigMAnd.weighted_sum_le {d : Fin K → D} {p : D → ℝ} {y : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p (d k)) (hy : IsWeightedDiscreteBigMAnd d p M h α y) :
    α ≤ (K : ℝ)⁻¹ * ∑ k,
      (if logicAll (constraintBool h (d k)) = true then (1 : ℝ) else 0) * p (d k) := by
  rcases hy with ⟨hbin, hbigM, hsum⟩
  refine hsum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right ?_ (hp k)) (inv_nonneg.mpr (Nat.cast_nonneg K)))
  rcases (Optimization.isBinary_iff _).mp (hbin k) with h0 | h1
  · rw [h0]; split_ifs <;> norm_num
  · have hall : logicAll (constraintBool h (d k)) = true := logicAll_eq_true_iff.mpr fun i ↦ by
      have hb := hbigM i k; rw [h1, sub_self, zero_mul] at hb; simp [constraintBool_apply, hb]
    simp [h1, hall]
theorem exists_isWeightedDiscreteBigMAnd_const_one_iff (d : Fin K → D) (M : Fin n → ℝ)
    (h : Fin n → D → ℝ) (α : ℝ) (hM : ∀ i k, h i (d k) ≤ M i) :
    (∃ y, IsWeightedDiscreteBigMAnd d (fun _ ↦ 1) M h α y) ↔
      IsSampleEventFeasible d logicAll h α := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hfeas ↦ ⟨fun k ↦ if logicAll (constraintBool h (d k)) = true
    then 1 else 0, fun _ ↦ Optimization.isBinary_ite _, fun i k ↦ ?_, by simpa using hfeas⟩⟩
  · simpa [isSampleEventFeasible_iff] using
      IsWeightedDiscreteBigMAnd.weighted_sum_le (p := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) hy
  · by_cases hall : logicAll (constraintBool h (d k)) = true
    · simp [hall, show h i (d k) ≤ 0 by simpa using logicAll_eq_true_iff.mp hall i]
    · simp [hall, hM i k]
end OneSidedBigM

/-! ### 4. Infinite-dimensional GDP representation and exactness -/

section ExactInfiniteGDP
variable {Z Q D : Type*} [MeasurableSpace D] {m n : ℕ} {P : Measure D} {Zset : Set Z}
  {Qset : Set (D → Q)} {g : Fin m → Z → (D → Q) → D → ℝ} {Ω : EventLogic n}
  {h : Z → (D → Q) → Fin n → D → ℝ} {α hval : ℝ} {z : Z} {q : D → Q}
  {Y : D → Fin n → Bool} {W : D → Bool} {Yb : Bool}

/-- Pointwise two-branch GDP constraint disjunction `(Y = true ∧ h ≤ 0) ∨ (Y = false ∧ 0 < h)`. -/
def IsGDPConstraintDisjunction (h : ℝ) (Y : Bool) : Prop :=
  (Y = true ∧ h ≤ 0) ∨ (Y = false ∧ 0 < h)
lemma isGDPConstraintDisjunction_def (h : ℝ) (Y : Bool) :
    IsGDPConstraintDisjunction h Y = ((Y = true ∧ h ≤ 0) ∨ (Y = false ∧ 0 < h)) := by rfl
/-- Pointwise GDP one-way implication semantics `(Y = true → h ≤ 0) ∧ (Y = false → 0 < h)`. -/
def IsGDPImplicationDisjunction (h : ℝ) (Y : Bool) : Prop :=
  (Y = true → h ≤ 0) ∧ (Y = false → 0 < h)
@[simp, grind =] theorem isGDPImplicationDisjunction_iff :
    IsGDPImplicationDisjunction hval Yb ↔ (Yb = true → hval ≤ 0) ∧ (Yb = false → 0 < hval) := by
  exact Iff.rfl
@[simp, grind =] theorem logicExactly_one_pair_neg (Y : Bool) :
    logicExactly 1 ![Y, !Y] = true := by
  rw [logicExactly_one_eq_true_iff_existsUnique]
  cases Y <;> [exact ⟨1, rfl, fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩;
    exact ⟨0, rfl, fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩]
theorem isGDPConstraintDisjunction_iff_implication :
    IsGDPConstraintDisjunction hval Yb ↔ IsGDPImplicationDisjunction hval Yb := by
  rw [isGDPConstraintDisjunction_def, isGDPImplicationDisjunction_iff]; cases Yb <;> simp
theorem IsGDPConstraintDisjunction.le_zero_of_eq_true
    (hd : IsGDPConstraintDisjunction hval Yb) (hY : Yb = true) : hval ≤ 0 :=
  (isGDPConstraintDisjunction_iff_implication.mp hd).1 hY
theorem IsGDPConstraintDisjunction.pos_of_eq_false
    (hd : IsGDPConstraintDisjunction hval Yb) (hY : Yb = false) : 0 < hval :=
  (isGDPConstraintDisjunction_iff_implication.mp hd).2 hY
theorem sublevel_union_strictSuperlevel {D : Type*} (f : D → ℝ) :
    {d : D | f d ≤ 0} ∪ {d : D | 0 < f d} = Set.univ := by ext d; simp [le_or_gt]
theorem sublevel_inter_strictSuperlevel {D : Type*} (f : D → ℝ) :
    {d : D | f d ≤ 0} ∩ {d : D | 0 < f d} = ∅ := by
  ext d; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  exact not_lt_of_ge
theorem IsGDPConstraintDisjunction.eq_true_of_le_zero
    (hd : IsGDPConstraintDisjunction hval Yb) (hh : hval ≤ 0) : Yb = true := by
  cases hY : Yb <;> [exact (not_lt_of_ge hh ((hY ▸ hd).pos_of_eq_false rfl)).elim; rfl]
/-- Pointwise exactness of `IsGDPConstraintDisjunction`: holds iff `Y = true ↔ h ≤ 0`. -/
@[simp, grind =] theorem isGDPConstraintDisjunction_iff :
    IsGDPConstraintDisjunction hval Yb ↔ (Yb = true ↔ hval ≤ 0) := by
  refine ⟨fun hd ↦ ⟨hd.le_zero_of_eq_true, hd.eq_true_of_le_zero⟩, fun hiff ↦ ?_⟩
  rw [isGDPConstraintDisjunction_iff_implication, isGDPImplicationDisjunction_iff]
  exact ⟨hiff.mp, fun hYf ↦ by_contra fun hnot ↦
    Bool.false_ne_true (hYf.symm.trans (hiff.mpr (not_lt.mp hnot)))⟩
theorem isGDPConstraintDisjunction_iff_eq_decide :
    IsGDPConstraintDisjunction hval Yb ↔ Yb = decide (hval ≤ 0) := by
  rw [isGDPConstraintDisjunction_iff]; cases Yb <;> simp

/-- Full infinite-dimensional GDP event-constrained program feasibility predicate. -/
def IsInfiniteGDPFeasible (P : Measure D) (Zset : Set Z) (Qset : Set (D → Q))
    (g : Fin m → Z → (D → Q) → D → ℝ) (Ω : EventLogic n) (h : Z → (D → Q) → Fin n → D → ℝ)
    (α : ℝ) (z : Z) (q : D → Q) (Y : D → Fin n → Bool) (W : D → Bool) : Prop :=
  z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧
    (∀ i d, IsGDPConstraintDisjunction (h z q i d) (Y d i)) ∧
    (∀ d, (Ω (Y d) = true ↔ W d = true)) ∧ MeasurableSet {d | W d = true} ∧
    α ≤ ∫ d, (if W d = true then (1 : ℝ) else 0) ∂P
lemma isInfiniteGDPFeasible_def : IsInfiniteGDPFeasible P Zset Qset g Ω h α z q Y W ↔
    z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧
      (∀ i d, IsGDPConstraintDisjunction (h z q i d) (Y d i)) ∧
      (∀ d, (Ω (Y d) = true ↔ W d = true)) ∧ MeasurableSet {d | W d = true} ∧
      α ≤ ∫ d, (if W d = true then (1 : ℝ) else 0) ∂P := by exact Iff.rfl
/-- Exactness of the infinite-dimensional GDP formulation for **arbitrary** (possibly
non-monotone) event logic `Ω : EventLogic n` when every `h z q i` is measurable. -/
theorem isInfiniteGDPFeasible_iff (hh : ∀ i, Measurable (h z q i)) :
    IsInfiniteGDPFeasible P Zset Qset g Ω h α z q Y W ↔
      Y = (fun d ↦ constraintBool (h z q) d) ∧ W = (fun d ↦ Ω (constraintBool (h z q) d)) ∧
        IsEventProgramFeasible P Zset Qset g Ω h α z q := by
  rw [isInfiniteGDPFeasible_def, isEventProgramFeasible_iff]
  refine ⟨fun ⟨hz, hq, hg, hdisj, hWiff, hWmeas, hint⟩ ↦ ?_,
    fun ⟨hY, hW, hz, hq, hg, hfeas⟩ ↦ ?_⟩
  · have hY : Y = fun d ↦ constraintBool (h z q) d := by
      ext d i; rw [constraintBool_apply]
      exact isGDPConstraintDisjunction_iff_eq_decide.mp (hdisj i d)
    have hW : W = fun d ↦ Ω (constraintBool (h z q) d) := by
      ext d; apply Bool.eq_iff_iff.mpr; rw [← hWiff d, hY]
    have hset : {d | W d = true} = eventSatisfiedSet Ω (h z q) := by
      ext d; simp [hW, mem_eventSatisfiedSet_iff]
    rw [ite_eq_indicator_one, hset, integral_indicator_one (hset ▸ hWmeas)] at hint
    exact ⟨hY, hW, hz, hq, hg, isMeasureEventFeasible_iff.mpr hint⟩
  · subst hY hW; have hm := measurableSet_eventSatisfiedSet Ω (h z q) hh
    refine ⟨hz, hq, hg, fun i d ↦ ?_, fun _ ↦ Iff.rfl, eventSatisfiedSet_def Ω (h z q) ▸ hm, ?_⟩
    · dsimp only; rw [isGDPConstraintDisjunction_iff_eq_decide, constraintBool_apply]
    · rw [ite_eq_indicator_one, ← eventSatisfiedSet_def, integral_indicator_one hm]
      exact isMeasureEventFeasible_iff.mp hfeas
end ExactInfiniteGDP

/-! ### 5. δ-regularized GDP disjunction, asymptotic recovery, and two-sided Big-M -/

section DeltaRegularizedAndTwoSidedBigM
variable {Z Q D : Type*} [MeasurableSpace D] {m n : ℕ} {P : Measure D} {δ : ℝ} {Zset : Set Z}
  {Qset : Set (D → Q)} {g : Fin m → Z → (D → Q) → D → ℝ} {Ω : EventLogic n} {M : Fin n → ℝ}
  {h : Z → (D → Q) → Fin n → D → ℝ} {α : ℝ} {z : Z} {q : D → Q}
  {Y : D → Fin n → Bool} {W : D → Bool} {y : D → Fin n → ℝ} {w : D → ℝ}

/-- Non-strict `δ`-regularized GDP disjunction `(Y = true ∧ h ≤ 0) ∨ (Y = false ∧ -h + δ ≤ 0)`. -/
def IsDeltaGDPDisjunction (δ h : ℝ) (Y : Bool) : Prop :=
  (Y = true ∧ h ≤ 0) ∨ (Y = false ∧ -h + δ ≤ 0)
lemma isDeltaGDPDisjunction_def (δ h : ℝ) (Y : Bool) :
    IsDeltaGDPDisjunction δ h Y = ((Y = true ∧ h ≤ 0) ∨ (Y = false ∧ -h + δ ≤ 0)) := by rfl
@[simp, grind =] theorem isDeltaGDPDisjunction_true_iff {δ h : ℝ} :
    IsDeltaGDPDisjunction δ h true ↔ h ≤ 0 := by simp [isDeltaGDPDisjunction_def]
@[simp, grind =] theorem isDeltaGDPDisjunction_false_iff {δ h : ℝ} :
    IsDeltaGDPDisjunction δ h false ↔ δ ≤ h := by
  simp only [isDeltaGDPDisjunction_def, Bool.false_eq_true, false_and, true_and, false_or]
  exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
theorem isDeltaGDPDisjunction_zero_ambiguous :
    IsDeltaGDPDisjunction 0 0 true ∧ IsDeltaGDPDisjunction 0 0 false := by simp
theorem deltaSublevel_inter_empty {D : Type*} {δ : ℝ} (hδ : 0 < δ) (f : D → ℝ) :
    {d : D | f d ≤ 0} ∩ {d : D | -f d + δ ≤ 0} = ∅ := by
  ext d; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro _ _; linarith
theorem not_isDeltaGDPDisjunction_of_mem_Ioo {δ hval : ℝ} (hh : hval ∈ Ioo 0 δ) (Yb : Bool) :
    ¬ IsDeltaGDPDisjunction δ hval Yb := by
  rcases hh with ⟨h0, hlt⟩; cases Yb <;> [simp [not_le.mpr hlt]; simp [not_le.mpr h0]]
/-- Exact characterization of `IsDeltaGDPDisjunction` for `0 < δ`. -/
theorem isDeltaGDPDisjunction_iff_of_pos {δ hval : ℝ} (hδ : 0 < δ) {Yb : Bool} :
    IsDeltaGDPDisjunction δ hval Yb ↔ (hval ≤ 0 ∨ δ ≤ hval) ∧ Yb = decide (hval ≤ 0) := by
  cases Yb <;> by_cases hle : hval ≤ 0 <;> simp [hle]; linarith
theorem biInter_strip_Ioi_eq_empty {D : Type*} (f : D → ℝ) :
    (⋂ δ ∈ Ioi (0 : ℝ), {d : D | 0 < f d ∧ f d < δ}) = ∅ := by
  ext d; simp only [mem_iInter, mem_Ioi, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false,
    not_forall]
  exact if hpos : 0 < f d then ⟨f d, hpos, fun hh ↦ lt_irrefl _ hh.2⟩
    else ⟨1, zero_lt_one, fun hh ↦ hpos hh.1⟩
theorem exists_Ioo_unique_isDeltaGDPDisjunction (hval : ℝ) : ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
    ∃! Yb : Bool, IsDeltaGDPDisjunction δ hval Yb ∧ (Yb = true ↔ hval ≤ 0) := by
  by_cases hh : hval ≤ 0
  · refine ⟨1, zero_lt_one, fun δ ⟨hδ0, _⟩ ↦ ⟨true, by simp [hh], fun Yb ⟨hd, _⟩ ↦ ?_⟩⟩
    exact ((isDeltaGDPDisjunction_iff_of_pos hδ0).mp hd).2.trans (decide_eq_true hh)
  · refine ⟨hval, not_le.mp hh, fun δ ⟨hδ0, hδh⟩ ↦ ⟨false, by simp [hδh.le, hh],
      fun Yb ⟨hd, _⟩ ↦ ?_⟩⟩
    exact ((isDeltaGDPDisjunction_iff_of_pos hδ0).mp hd).2.trans (decide_eq_false hh)
/-- Measure-theoretic asymptotic recovery: `P.real {d | 0 < f d ∧ f d < δ} → 0` as `δ → 0⁺`. -/
theorem tendsto_measureReal_strip_nhdsWithin_zero (P : Measure D) [IsFiniteMeasure P]
    {f : D → ℝ} (hf : Measurable f) :
    Tendsto (fun δ : ℝ ↦ P.real {d : D | 0 < f d ∧ f d < δ}) (𝓝[>] 0) (𝓝 0) := by
  let s : ℝ → Set D := fun δ ↦ {d : D | 0 < f d ∧ f d < δ}
  have hs_meas : ∀ δ > (0 : ℝ), NullMeasurableSet (s δ) P := fun _ _ ↦
    ((measurableSet_lt measurable_const hf).inter
      (measurableSet_lt hf measurable_const)).nullMeasurableSet
  have htend := tendsto_measure_biInter_gt hs_meas
    (fun _ _ _ hle _ ⟨h0, hlt⟩ ↦ ⟨h0, hlt.trans_le hle⟩) ⟨1, zero_lt_one, measure_ne_top P (s 1)⟩
  rw [show (⋂ δ > (0 : ℝ), s δ) = ∅ from biInter_strip_Ioi_eq_empty f, measure_empty] at htend
  have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  rw [ENNReal.toReal_zero] at hcomp; exact hcomp

/-- Infinite-dimensional `δ`-regularized GDP program feasibility predicate. -/
def IsDeltaInfiniteGDPFeasible (P : Measure D) (δ : ℝ) (Zset : Set Z) (Qset : Set (D → Q))
    (g : Fin m → Z → (D → Q) → D → ℝ) (Ω : EventLogic n) (h : Z → (D → Q) → Fin n → D → ℝ)
    (α : ℝ) (z : Z) (q : D → Q) (Y : D → Fin n → Bool) (W : D → Bool) : Prop :=
  z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧
    (∀ i d, IsDeltaGDPDisjunction δ (h z q i d) (Y d i)) ∧
    (∀ d, (Ω (Y d) = true ↔ W d = true)) ∧ MeasurableSet {d | W d = true} ∧
    α ≤ ∫ d, (if W d = true then (1 : ℝ) else 0) ∂P
@[simp, grind =] theorem isDeltaInfiniteGDPFeasible_iff :
    IsDeltaInfiniteGDPFeasible P δ Zset Qset g Ω h α z q Y W ↔
      z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧
        (∀ i d, IsDeltaGDPDisjunction δ (h z q i d) (Y d i)) ∧
        (∀ d, (Ω (Y d) = true ↔ W d = true)) ∧ MeasurableSet {d | W d = true} ∧
        α ≤ ∫ d, (if W d = true then (1 : ℝ) else 0) ∂P := by exact Iff.rfl
/-- Canonical two-sided GDP Big-$M$ reformulation coupled via `IsEventLogicCoupledMIP`. -/
def IsTwoSidedGDPBigM (P : Measure D) (δ : ℝ) (Zset : Set Z) (Qset : Set (D → Q))
    (g : Fin m → Z → (D → Q) → D → ℝ) (Ω : EventLogic n) (M : Fin n → ℝ)
    (h : Z → (D → Q) → Fin n → D → ℝ) (α : ℝ) (z : Z) (q : D → Q)
    (y : D → Fin n → ℝ) (w : D → ℝ) : Prop :=
  z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧
    (∀ d i, Optimization.IsBinary (y d i)) ∧ (∀ d, Optimization.IsBinary (w d)) ∧
    (∀ i d, h z q i d ≤ M i * (1 - y d i)) ∧ (∀ i d, δ - h z q i d ≤ M i * y d i) ∧
    (∀ d, IsEventLogicCoupledMIP Ω (y d) (w d)) ∧ Measurable w ∧ α ≤ ∫ d, w d ∂P
@[simp, grind =] theorem isTwoSidedGDPBigM_iff :
    IsTwoSidedGDPBigM P δ Zset Qset g Ω M h α z q y w ↔
      z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧
        (∀ d i, Optimization.IsBinary (y d i)) ∧ (∀ d, Optimization.IsBinary (w d)) ∧
        (∀ i d, h z q i d ≤ M i * (1 - y d i)) ∧ (∀ i d, δ - h z q i d ≤ M i * y d i) ∧
        (∀ d, IsEventLogicCoupledMIP Ω (y d) (w d)) ∧ Measurable w ∧ α ≤ ∫ d, w d ∂P := by
  exact Iff.rfl
/-- For `0 < δ`, two-sided GDP Big-$M$ strictly forbids `y d i = 0 ∧ h z q i d ≤ 0`. -/
theorem IsTwoSidedGDPBigM.not_eq_zero_and_le_zero (hδ : 0 < δ)
    (hbm : IsTwoSidedGDPBigM P δ Zset Qset g Ω M h α z q y w) (i : Fin n) (d : D) :
    ¬ (y d i = 0 ∧ h z q i d ≤ 0) := by
  rintro ⟨hy0, hhle⟩; have hlo := hbm.2.2.2.2.2.2.1 i d; rw [hy0, mul_zero] at hlo; linarith
theorem IsTwoSidedGDPBigM.isDeltaInfiniteGDPFeasible
    (hbm : IsTwoSidedGDPBigM P δ Zset Qset g Ω M h α z q y w) :
    IsDeltaInfiniteGDPFeasible P δ Zset Qset g Ω h α z q
      (fun d i ↦ decide (y d i = 1)) (fun d ↦ decide (w d = 1)) := by
  rcases hbm with ⟨hz, hq, hg, hybin, hwbin, hup, hlo, hmip, hwmeas, hint⟩
  refine ⟨hz, hq, hg, fun i d ↦ ?_, fun d ↦ ?_, ?_, ?_⟩
  · rcases (Optimization.isBinary_iff _).mp (hybin d i) with h0 | h1
    · have hb := hlo i d; rw [h0, mul_zero] at hb; simp [h0]; linarith
    · have hb := hup i d; rw [h1, sub_self, mul_zero] at hb; simp [h1, hb]
  · simpa [decide_eq_true_eq] using
      ((isEventLogicCoupledMIP_iff (hybin d) (hwbin d)).mp (hmip d)).symm
  · exact (show {d : D | decide (w d = 1) = true} = w ⁻¹' {1} by ext d; simp) ▸
      hwmeas (measurableSet_singleton 1)
  · have hfn : (fun d ↦ if decide (w d = 1) = true then (1 : ℝ) else 0) = w := by
      ext d; rcases (Optimization.isBinary_iff _).mp (hwbin d) with h0 | h1 <;>
        [simp [h0]; simp [h1]]
    dsimp only; rw [hfn]; exact hint
/-- Exact equivalence between `IsTwoSidedGDPBigM` and `IsDeltaInfiniteGDPFeasible` under valid
two-sided bounds `-M i + δ ≤ h z q i d` and `h z q i d ≤ M i`. -/
theorem isTwoSidedGDPBigM_iff_isDeltaInfiniteGDPFeasible
    (hM_lo : ∀ i d, -M i + δ ≤ h z q i d) (hM_hi : ∀ i d, h z q i d ≤ M i) :
    IsTwoSidedGDPBigM P δ Zset Qset g Ω M h α z q
        (fun d i ↦ if Y d i = true then 1 else 0) (fun d ↦ if W d = true then 1 else 0) ↔
      IsDeltaInfiniteGDPFeasible P δ Zset Qset g Ω h α z q Y W := by
  refine ⟨fun hbm ↦ ?_, fun ⟨hz, hq, hg, hdisj, hWiff, hWmeas, hint⟩ ↦ ?_⟩
  · have hY : (fun d i ↦ decide ((if Y d i = true then (1 : ℝ) else 0) = 1)) = Y := by
      ext d i; cases Y d i <;> simp
    have hW : (fun d ↦ decide ((if W d = true then (1 : ℝ) else 0) = 1)) = W := by
      ext d; cases W d <;> simp
    simpa [hY, hW] using hbm.isDeltaInfiniteGDPFeasible
  · refine ⟨hz, hq, hg, fun _ _ ↦ Optimization.isBinary_ite _,
      fun _ ↦ Optimization.isBinary_ite _, fun i d ↦ ?_, fun i d ↦ ?_, fun d ↦ ?_, ?_, hint⟩
    · cases hY : Y d i <;>
        [simp [hY, hM_hi i d]; simp [hY, isDeltaGDPDisjunction_true_iff.mp (hY ▸ hdisj i d)]]
    · cases hY : Y d i
      · have hhδ := isDeltaGDPDisjunction_false_iff.mp (hY ▸ hdisj i d)
        simp only [hY, Bool.false_eq_true, ↓reduceIte, mul_zero]; linarith
      · have hlo := hM_lo i d; simp only [hY, ↓reduceIte, mul_one]; linarith
    · rw [isEventLogicCoupledMIP_iff (fun _ ↦ Optimization.isBinary_ite _)
        (Optimization.isBinary_ite _)]
      have hdec : (fun i ↦ decide ((if Y d i = true then (1 : ℝ) else 0) = 1)) = Y d := by
        ext i; cases Y d i <;> simp
      rw [hdec]; cases hWd : W d <;> simp [hWd, hWiff d]
    · rw [ite_eq_indicator_one]; exact measurable_const.indicator hWmeas
/-- Unconditional soundness of two-sided GDP Big-$M$ for **all** (even non-monotone) event logics
`Ω : EventLogic n` whenever `0 < δ`. -/
theorem IsTwoSidedGDPBigM.isEventProgramFeasible (hδ : 0 < δ)
    (hbm : IsTwoSidedGDPBigM P δ Zset Qset g Ω M h α z q y w) :
    IsEventProgramFeasible P Zset Qset g Ω h α z q := by
  rcases hbm.isDeltaInfiniteGDPFeasible with ⟨hz, hq, hg, hdisj, hWiff, hWmeas, hint⟩
  have hY : (fun d i ↦ decide (y d i = 1)) = fun d ↦ constraintBool (h z q) d := by
    ext d i; rw [constraintBool_apply]
    exact ((isDeltaGDPDisjunction_iff_of_pos hδ).mp (hdisj i d)).2
  have hset : {d : D | decide (w d = 1) = true} = eventSatisfiedSet Ω (h z q) := by
    ext d; simp only [Set.mem_ofPred_eq, mem_eventSatisfiedSet_iff]; rw [← hWiff d, hY]
  dsimp only at hint
  rw [ite_eq_indicator_one, hset, integral_indicator_one (hset ▸ hWmeas)] at hint
  exact isEventProgramFeasible_iff.mpr ⟨hz, hq, hg, isMeasureEventFeasible_iff.mpr hint⟩
/-- Exactness of two-sided GDP Big-$M$ for **all** (even non-monotone) event logics `Ω` when
`0 < δ`, each `h z q i` is measurable, and `-M i + δ ≤ h z q i d ≤ M i`. -/
theorem exists_isTwoSidedGDPBigM_iff_isEventProgramFeasible (hδ : 0 < δ)
    (hh : ∀ i, Measurable (h z q i)) (hM_lo : ∀ i d, -M i + δ ≤ h z q i d)
    (hM_hi : ∀ i d, h z q i d ≤ M i) :
    (∃ y w, IsTwoSidedGDPBigM P δ Zset Qset g Ω M h α z q y w) ↔
      (∀ i d, h z q i d ∉ Ioo 0 δ) ∧ IsEventProgramFeasible P Zset Qset g Ω h α z q := by
  refine ⟨fun ⟨_, _, hbm⟩ ↦ ⟨fun i d hmem ↦ not_isDeltaGDPDisjunction_of_mem_Ioo hmem _
    (hbm.isDeltaInfiniteGDPFeasible.2.2.2.1 i d), hbm.isEventProgramFeasible hδ⟩,
    fun ⟨hsep, hfeas⟩ ↦ ?_⟩
  rcases isEventProgramFeasible_iff.mp hfeas with ⟨hz, hq, hg, hmeas_feas⟩
  refine ⟨fun d i ↦ if constraintBool (h z q) d i = true then 1 else 0,
    fun d ↦ if Ω (constraintBool (h z q) d) = true then 1 else 0, ?_⟩
  rw [isTwoSidedGDPBigM_iff_isDeltaInfiniteGDPFeasible hM_lo hM_hi]
  have hm := measurableSet_eventSatisfiedSet Ω (h z q) hh
  refine ⟨hz, hq, hg, fun i d ↦ ?_, fun _ ↦ Iff.rfl, eventSatisfiedSet_def Ω (h z q) ▸ hm, ?_⟩
  · rw [isDeltaGDPDisjunction_iff_of_pos hδ]
    exact ⟨if hle : h z q i d ≤ 0 then Or.inl hle
      else Or.inr (le_of_not_gt fun hlt ↦ hsep i d ⟨not_le.mp hle, hlt⟩),
      by simp [constraintBool_apply]⟩
  · rw [ite_eq_indicator_one, ← eventSatisfiedSet_def, integral_indicator_one hm]
    exact isMeasureEventFeasible_iff.mp hmeas_feas
end DeltaRegularizedAndTwoSidedBigM

end Papers.arxiv_2501_06353
