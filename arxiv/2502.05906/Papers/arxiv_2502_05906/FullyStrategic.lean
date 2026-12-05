module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio D'Andrea, Marco Scarsini,
   "Strategic Queues with Priority Classes", arXiv:2502.05906 (v2),
   https://arxiv.org/abs/2502.05906. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05906.GamblerRuin
public import Papers.arxiv_2502_05906.Model
public import Papers.arxiv_2502_05906.SemiStrategic

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.Algebra.Field.GeomSum

/-!
# Strategic Queues with Priority Classes: Fully-Strategic Model (Baseline and Barrier Payoff)

This module formalizes the baseline expected sojourn time (`\label{eq:FSNetBenefitIneq}`), the
`\label{eq:Utime}` erratum witness in Appendix C, and the two-dimensional rectangular walk
barrier payoff and Bellman comparison principles of Section 4 (`\label{se:fully-strategic}`) of
Maurizio D'Andrea and Marco Scarsini, *Strategic Queues with Priority Classes*
(`arXiv:2502.05906v2`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2502.05906».uTimeClosedForm_text_counterexample`: counterexample to the displayed
  exponent in `\label{eq:Utime}`.
* `Papers.«arxiv-2502.05906».fullyStratNoRenegingTime`,
  `Papers.«arxiv-2502.05906».fullyStratNoRenegingTime_max_zero_eq`: baseline expected sojourn time
  `E(n_A, n_B)` without reneging.
* `Papers.«arxiv-2502.05906».rectExitSet`, `Papers.«arxiv-2502.05906».rectWalkBarrierPayoff`:
  barrier payoff on the 2D rectangular queueing random walk and Bellman comparison lemmas.

## Source correspondence

`arXiv20250314.tex` (`arXiv:2502.05906v2`):
* Section 4 (`\label{se:fully-strategic}`): `\label{eq:Naor}`, `\label{eq:FSNetBenefitIneq}`.
* Appendix C (`\label{se:appendix-proofs}`): `\label{eq:Utime}`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_05906

/-! ### 1. `\label{eq:Utime}` Counterexample and Baseline Expected Time `E(n_A, n_B)` -/

section CounterexampleAndBaseline

/-- Literal displayed `ρ_A ≠ 1` expression from `\label{eq:Utime}` in `arXiv:2502.05906v1`
(corrected to `ρ_A ^ (-(n_A : ℤ))` in `arXiv20250314.tex`, `v2`). -/
noncomputable def uTimeClosedFormText (L : ℕ) (lamA mu : ℝ) (nA : ℕ) : ℝ :=
  let rhoA : ℝ := lamA / mu
  if lamA = mu then
    (nA : ℝ) * (2 * (L : ℝ) + 1 - (nA : ℝ)) / (2 * mu)
  else
    (1 / (mu * (1 - rhoA))) *
      ((nA : ℝ) - (rhoA ^ (L + 1) / (1 - rhoA)) * (rhoA ^ (L - nA) - 1))

/-- Definitional expansion of `uTimeClosedFormText`. -/
theorem uTimeClosedFormText_def (L : ℕ) (lamA mu : ℝ) (nA : ℕ) :
    uTimeClosedFormText L lamA mu nA =
      let rhoA : ℝ := lamA / mu
      if lamA = mu then
        (nA : ℝ) * (2 * (L : ℝ) + 1 - (nA : ℝ)) / (2 * mu)
      else
        (1 / (mu * (1 - rhoA))) *
          ((nA : ℝ) - (rhoA ^ (L + 1) / (1 - rhoA)) * (rhoA ^ (L - nA) - 1)) := (rfl)

/-- **Counterexample to the displayed `\label{eq:Utime}` formula.** At `L = 1`, `n_A = 1`,
`λ_A = 1`, `μ = 2` (satisfying `0 < λ_A < μ` and `n_A ≤ L`), the true normalized expected hitting
time of `0` under `boundedWalkKernel` equals `1 / 2 = uTimeClosedForm 1 1 2 1`, whereas the
displayed `\label{eq:Utime}` expression with `ρ_A ^ (L - n_A) - 1` evaluates to `1 ≠ 1 / 2`. -/
theorem uTimeClosedForm_text_counterexample :
    let L : ℕ := 1
    let nA : ℕ := 1
    let lamA : ℝ := 1
    let mu : ℝ := 2
    0 < lamA ∧ lamA < mu ∧ nA ≤ L ∧
      ((boundedWalkKernel L (priorityStepProb lamA mu (by norm_num) (by norm_num)))
          |>.meanSetHittingTime {0} ⟨nA, by omega⟩).toReal / (lamA + mu) = 1 / 2 ∧
      uTimeClosedForm L lamA mu nA = 1 / 2 ∧
      uTimeClosedFormText L lamA mu nA = 1 ∧
      uTimeClosedFormText L lamA mu nA ≠ uTimeClosedForm L lamA mu nA := by
  dsimp only
  have hu : uTimeClosedForm 1 1 2 1 = 1 / 2 := by
    rw [uTimeClosedForm_def, ite_eq_right (by norm_num)]
    norm_num [zpow_neg_one]
  have htext : uTimeClosedFormText 1 1 2 1 = 1 := by
    rw [uTimeClosedFormText_def, ite_eq_right (by norm_num)]
    norm_num
  have hwalk :
      ((boundedWalkKernel 1 (priorityStepProb 1 2 (by norm_num) (by norm_num))).meanSetHittingTime
          {0} ⟨1, by omega⟩).toReal / ((1 : ℝ) + 2) = 1 / 2 := by
    rw [boundedWalk_meanSetHittingTime_zero 1 (by norm_num) (by norm_num)
      (priorityStepProb_coe 1 2 (by norm_num) (by norm_num)) ⟨1, by omega⟩]
    exact hu
  refine ⟨by norm_num, by norm_num, le_rfl, hwalk, hu, htext, ?_⟩
  linarith

/-- Baseline expected time `E(n_A, n_B) = H(n_A, n_B + 1)` spent in the system by a newly arriving
`B`-customer who observes `(n_A, n_B)` customers ahead and never reneges. -/
noncomputable def fullyStratNoRenegingTime (M_A : ℕ) (lamA mu : ℝ) (nA nB : ℕ) : ℝ :=
  rectTimeClosedForm M_A lamA mu nA (nB + 1)

/-- Definitional expansion of `fullyStratNoRenegingTime`. -/
theorem fullyStratNoRenegingTime_def (M_A : ℕ) (lamA mu : ℝ) (nA nB : ℕ) :
    fullyStratNoRenegingTime M_A lamA mu nA nB = rectTimeClosedForm M_A lamA mu nA (nB + 1) := (rfl)

/-- Decomposition `E(n_A, n_B) = U_{n_A} + (n_B + 1) * H(0, 1)`. -/
theorem fullyStratNoRenegingTime_eq_uTime_add (M_A : ℕ) (lamA mu : ℝ) (nA nB : ℕ) :
    fullyStratNoRenegingTime M_A lamA mu nA nB =
      uTimeClosedForm M_A lamA mu nA + ((nB + 1 : ℕ) : ℝ) * rectUnitTime M_A lamA mu := by
  rw [fullyStratNoRenegingTime_def, rectTimeClosedForm_eq_uTime_add, rectUnitTime_def]

/-- Strict positivity of `fullyStratNoRenegingTime` whenever `0 < λ_A`, `0 < μ`, and `n_A ≤ M_A`. -/
theorem fullyStratNoRenegingTime_pos (M_A : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu)
    {nA : ℕ} (hnA : nA ≤ M_A) (nB : ℕ) :
    0 < fullyStratNoRenegingTime M_A lamA mu nA nB := by
  rw [fullyStratNoRenegingTime_eq_uTime_add]
  have hu := uTimeClosedForm_nonneg M_A hlamA hmu hnA
  have hunit := rectUnitTime_pos M_A hlamA hmu
  have hpos : (0 : ℝ) < ((nB + 1 : ℕ) : ℝ) := by positivity
  linarith [mul_pos hpos hunit]

/-- Monotonicity of `fullyStratNoRenegingTime` in `n_A ≤ M_A`. -/
theorem fullyStratNoRenegingTime_mono_left (M_A : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (hiM : i₂ ≤ M_A) (nB : ℕ) :
    fullyStratNoRenegingTime M_A lamA mu i₁ nB ≤
      fullyStratNoRenegingTime M_A lamA mu i₂ nB :=
  rectTimeClosedForm_mono_left M_A hlamA hmu hi hiM (nB + 1)

/-- Monotonicity of `fullyStratNoRenegingTime` in `n_B`. -/
theorem fullyStratNoRenegingTime_mono_right (M_A : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (nA : ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    fullyStratNoRenegingTime M_A lamA mu nA j₁ ≤
      fullyStratNoRenegingTime M_A lamA mu nA j₂ :=
  rectTimeClosedForm_mono_right M_A hlamA hmu nA (Nat.succ_le_succ hj)

/-- Worst-case comparison `E(n_A, n_B) ≤ E(M_A, V_B - 1)` when `n_A ≤ M_A` and `n_B < V_B`. -/
theorem fullyStratNoRenegingTime_le_max_of_lt (M_A : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) {nA nB V_B : ℕ} (hnA : nA ≤ M_A) (hnB : nB < V_B) :
    fullyStratNoRenegingTime M_A lamA mu nA nB ≤
      fullyStratNoRenegingTime M_A lamA mu M_A (V_B - 1) := by
  rw [fullyStratNoRenegingTime_def, fullyStratNoRenegingTime_def,
    show V_B - 1 + 1 = V_B by omega]
  exact (rectTimeClosedForm_mono_left M_A hlamA hmu hnA le_rfl (nB + 1)).trans
    (rectTimeClosedForm_mono_right M_A hlamA hmu M_A (by omega))

/-- Identification of `fullyStratNoRenegingTime` with the mean hitting time of `(0, 0)` for
`rectangleWalkKernel`. -/
theorem fullyStratNoRenegingTime_eq_meanSetHittingTime_div (M_A Hmax : ℕ) {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) (nA : Fin (M_A + 1)) (nB : ℕ) (hnB : nB + 1 ≤ Hmax) :
    ((rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu hlamA hmu)).meanSetHittingTime
        {(0, 0)} (nA, ⟨nB + 1, by omega⟩)).toReal / (lamA + mu) =
      fullyStratNoRenegingTime M_A lamA mu nA.1 nB := by
  simpa only [fullyStratNoRenegingTime_def] using
    rectangleWalk_meanSetHittingTime_zero M_A Hmax hlamA hmu
      (priorityStepProb_coe lamA mu hlamA hmu) nA ⟨nB + 1, by omega⟩

/-- Closed-form worst-case `A`-only sojourn time
`uTimeClosedForm M_A lamA mu M_A = γ(λ_A / μ, M_A) / μ`. -/
theorem uTimeClosedForm_max_eq_gamma_div (M_A : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) :
    uTimeClosedForm M_A lamA mu M_A = gamma (lamA / mu) M_A / mu := by
  by_cases hEq : lamA = mu
  · subst hEq
    rw [uTimeClosedForm_def, ite_eq_left rfl, div_self hmu.ne', gamma_one_eq]
    ring
  · rw [uTimeClosedForm_def, ite_eq_right hEq]
    set ρ : ℝ := lamA / mu
    have hρ_pos : 0 < ρ := div_pos hlamA hmu
    have hρ_ne : ρ ≠ 1 := fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h)
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ_ne)
    have hzpow : ρ ^ (M_A + 1) * ρ ^ (-(M_A : ℤ)) = ρ := by
      rw [← zpow_natCast ρ (M_A + 1), ← zpow_add₀ hρ_pos.ne',
        show ((M_A + 1 : ℕ) : ℤ) + -(M_A : ℤ) = 1 by omega, zpow_one]
    rw [gamma_eq_of_ne_one hρ_ne, Real.rpow_natCast]
    calc
      (1 / (mu * (1 - ρ))) * ((M_A : ℝ) - ρ ^ (M_A + 1) / (1 - ρ) * (ρ ^ (-(M_A : ℤ)) - 1))
          = (1 / (mu * (1 - ρ))) *
              ((M_A : ℝ) - (ρ ^ (M_A + 1) * ρ ^ (-(M_A : ℤ)) - ρ ^ (M_A + 1)) / (1 - ρ)) := by
            ring
      _ = (1 / (mu * (1 - ρ))) * ((M_A : ℝ) - (ρ - ρ ^ (M_A + 1)) / (1 - ρ)) := by rw [hzpow]
      _ = ((M_A : ℝ) * (1 - ρ) - ρ * (1 - ρ ^ M_A)) / (1 - ρ) ^ 2 / mu := by
            field_simp [hmu.ne', h1ρ]; rw [pow_succ']; ring

/-- **Closed-form worst-case baseline time (`\label{eq:FSNetBenefitIneq}`).** For `0 < λ_A` and
`0 < μ`, `E(M_A, 0) = γ(λ_A / μ, M_A + 1) / μ`. -/
theorem fullyStratNoRenegingTime_max_zero_eq (M_A : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) :
    fullyStratNoRenegingTime M_A lamA mu M_A 0 = gamma (lamA / mu) (M_A + 1) / mu := by
  rw [fullyStratNoRenegingTime_eq_uTime_add, uTimeClosedForm_max_eq_gamma_div M_A hlamA hmu,
    rectUnitTime_eq_sum M_A hlamA hmu]
  set ρ : ℝ := lamA / mu
  have hsum_eq :
      (∑ j ∈ Finset.range M_A, ((M_A - j : ℕ) : ℝ) * ρ ^ j) +
          ∑ k ∈ Finset.range (M_A + 1), ρ ^ k =
        ∑ k ∈ Finset.range (M_A + 1), ((M_A + 1 - k : ℕ) : ℝ) * ρ ^ k := by
    rw [Finset.sum_range_succ (f := fun j ↦ ((M_A + 1 - j : ℕ) : ℝ) * ρ ^ j),
      show M_A + 1 - M_A = 1 by omega, Nat.cast_one, one_mul,
      Finset.sum_range_succ (f := fun k ↦ ρ ^ k), ← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjM : j < M_A := Finset.mem_range.mp hj
    rw [show M_A + 1 - j = M_A - j + 1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, one_mul,
    show (M_A : ℝ) + 1 = ((M_A + 1 : ℕ) : ℝ) by push_cast; rfl,
    gamma_natCast_eq_sum, gamma_natCast_eq_sum]
  calc
    (∑ j ∈ Finset.range M_A, ((M_A - j : ℕ) : ℝ) * ρ ^ j) / mu +
          1 / mu * ∑ k ∈ Finset.range (M_A + 1), ρ ^ k
        = ((∑ j ∈ Finset.range M_A, ((M_A - j : ℕ) : ℝ) * ρ ^ j) +
            ∑ k ∈ Finset.range (M_A + 1), ρ ^ k) / mu := by ring
    _ = (∑ k ∈ Finset.range (M_A + 1), ((M_A + 1 - k : ℕ) : ℝ) * ρ ^ k) / mu := by
          rw [hsum_eq]

/-- When `1 ≤ V_B`, `fullyStratNoRenegingTime M_A lamA mu 0 (V_B - 1)` equals
`rectTimeClosedForm M_A lamA mu 0 V_B`. -/
theorem fullyStratNoRenegingTime_zero_pred (M_A : ℕ) (lamA mu : ℝ) {V_B : ℕ} (hV : 1 ≤ V_B) :
    fullyStratNoRenegingTime M_A lamA mu 0 (V_B - 1) =
      rectTimeClosedForm M_A lamA mu 0 V_B := by
  rw [fullyStratNoRenegingTime_def, Nat.sub_add_cancel hV]

end CounterexampleAndBaseline

/-! ### 2. Rectangular Walk Barrier Payoff and Invariant-Set Bellman Principle -/

section RectWalkBarrierPayoff

/-- Total-occupancy reneging barrier `{q | B ≤ q.1 + q.2}` on `Fin (M_A + 1) × Fin (Hmax + 1)`. -/
def rectExitSet (M_A Hmax B : ℕ) : Set (Fin (M_A + 1) × Fin (Hmax + 1)) :=
  {q | B ≤ q.1.1 + q.2.1}

/-- Definitional expansion of `rectExitSet`. -/
theorem rectExitSet_def (M_A Hmax B : ℕ) :
    rectExitSet M_A Hmax B = {q | B ≤ q.1.1 + q.2.1} := (rfl)

/-- Membership equivalence for `rectExitSet`. -/
@[simp, grind =]
theorem mem_rectExitSet_iff {M_A Hmax B : ℕ} {q : Fin (M_A + 1) × Fin (Hmax + 1)} :
    q ∈ rectExitSet M_A Hmax B ↔ B ≤ q.1.1 + q.2.1 := by
  rw [rectExitSet_def, Set.mem_ofPred_eq]

/-- Expected payoff of a `B`-customer starting at `(n_A, b)` in the 2D rectangular queueing
walk `rectangleWalkKernel M_A Hmax p` with service completion at `(0, 0)` and reneging barrier
`rectExitSet M_A Hmax B`, defaulting to `0` outside `0 < λ_A ∧ 0 < μ ∧ n_A ≤ M_A ∧ b ≤ Hmax`. -/
noncomputable def rectWalkBarrierPayoff (M_A Hmax : ℕ) (R_B C_B lamA mu : ℝ)
    (nA b B : ℕ) : ℝ :=
  if h : 0 < lamA ∧ 0 < mu ∧ nA ≤ M_A ∧ b ≤ Hmax then
    let κ := rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu h.1 h.2.1)
    let q₀ : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨nA, by omega⟩, ⟨b, by omega⟩)
    let A₀ : Set (Fin (M_A + 1) × Fin (Hmax + 1)) := {(0, 0)}
    let E : Set (Fin (M_A + 1) × Fin (Hmax + 1)) := rectExitSet M_A Hmax B
    R_B * κ.hitBeforeProb A₀ E q₀ -
      C_B * ((κ.meanSetHittingTime (A₀ ∪ E) q₀).toReal / (lamA + mu))
  else 0

/-- Definitional expansion of `rectWalkBarrierPayoff`. -/
theorem rectWalkBarrierPayoff_def (M_A Hmax : ℕ) (R_B C_B lamA mu : ℝ) (nA b B : ℕ) :
    rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA b B =
      if h : 0 < lamA ∧ 0 < mu ∧ nA ≤ M_A ∧ b ≤ Hmax then
        let κ := rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu h.1 h.2.1)
        let q₀ : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨nA, by omega⟩, ⟨b, by omega⟩)
        let A₀ : Set (Fin (M_A + 1) × Fin (Hmax + 1)) := {(0, 0)}
        let E : Set (Fin (M_A + 1) × Fin (Hmax + 1)) := rectExitSet M_A Hmax B
        R_B * κ.hitBeforeProb A₀ E q₀ -
          C_B * ((κ.meanSetHittingTime (A₀ ∪ E) q₀).toReal / (lamA + mu))
      else 0 := (rfl)

/-- Unfolding `rectWalkBarrierPayoff` on its valid parameter domain. -/
theorem rectWalkBarrierPayoff_of_pos {M_A Hmax : ℕ} (R_B C_B : ℝ) {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) {nA b : ℕ} (hnA : nA ≤ M_A) (hb : b ≤ Hmax) (B : ℕ) :
    rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA b B =
      let κ := rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu hlamA hmu)
      let q₀ : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨nA, by omega⟩, ⟨b, by omega⟩)
      let A₀ : Set (Fin (M_A + 1) × Fin (Hmax + 1)) := {(0, 0)}
      let E : Set (Fin (M_A + 1) × Fin (Hmax + 1)) := rectExitSet M_A Hmax B
      R_B * κ.hitBeforeProb A₀ E q₀ -
        C_B * ((κ.meanSetHittingTime (A₀ ∪ E) q₀).toReal / (lamA + mu)) :=
  dite_eq_left ⟨hlamA, hmu, hnA, hb⟩

/-- Reneging immediately (`B ≤ n_A + b`) yields payoff `0`. -/
@[simp, grind =]
theorem rectWalkBarrierPayoff_self {M_A Hmax : ℕ} (R_B C_B lamA mu : ℝ)
    {nA b B : ℕ} (hB : B ≤ nA + b) :
    rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA b B = 0 := by
  by_cases h : 0 < lamA ∧ 0 < mu ∧ nA ≤ M_A ∧ b ≤ Hmax
  · rw [rectWalkBarrierPayoff_of_pos R_B C_B h.1 h.2.1 h.2.2.1 h.2.2.2 B]
    dsimp only
    set κ := rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu h.1 h.2.1)
    set q₀ : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨nA, by omega⟩, ⟨b, by omega⟩)
    set E := rectExitSet M_A Hmax B
    have hqE : q₀ ∈ E := by simp [E, q₀, hB]
    rw [κ.hitBeforeProb_of_mem_right MeasurableSet.of_discrete hqE,
      κ.meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete (Or.inr hqE)]
    simp
  · rw [rectWalkBarrierPayoff_def, dite_eq_right h]

/-- At `(0, 0)` with positive barrier `1 ≤ B`, the expected payoff equals `R_B`. -/
theorem rectWalkBarrierPayoff_zero_zero {M_A Hmax : ℕ} (R_B C_B : ℝ) {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) {B : ℕ} (hB : 1 ≤ B) :
    rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu 0 0 B = R_B := by
  rw [rectWalkBarrierPayoff_of_pos R_B C_B hlamA hmu (Nat.zero_le M_A) (Nat.zero_le Hmax) B]
  dsimp only
  set κ := rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu hlamA hmu)
  set A₀ : Set (Fin (M_A + 1) × Fin (Hmax + 1)) := {(0, 0)}
  set E := rectExitSet M_A Hmax B
  have h0A : (0 : Fin (M_A + 1) × Fin (Hmax + 1)) ∈ A₀ := rfl
  have h0E : (0 : Fin (M_A + 1) × Fin (Hmax + 1)) ∉ E := by simp [E]; omega
  change R_B * κ.hitBeforeProb A₀ E (0 : Fin (M_A + 1) × Fin (Hmax + 1)) -
    C_B * ((κ.meanSetHittingTime (A₀ ∪ E)
      (0 : Fin (M_A + 1) × Fin (Hmax + 1))).toReal / (lamA + mu)) = R_B
  rw [κ.hitBeforeProb_of_mem_left MeasurableSet.of_discrete MeasurableSet.of_discrete h0A h0E,
    κ.meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete (Or.inl h0A)]
  simp

private lemma kernel_pow_succ_pos_exists {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) (n : ℕ) {q y : S}
    (hpos : 0 < (κ ^ (n + 1)) q {y}) :
    ∃ z : S, 0 < κ q {z} ∧ 0 < (κ ^ n) z {y} := by
  cases nonempty_fintype S
  rw [show n + 1 = 1 + n by omega,
    Kernel.pow_add_apply_eq_lintegral κ 1 n q (measurableSet_singleton y), pow_one,
    lintegral_fintype] at hpos
  by_contra! hzero
  have hsum : ∑ z : S, (κ ^ n) z {y} * κ q {z} = 0 := Finset.sum_eq_zero fun z _ ↦ by
    rcases eq_or_ne (κ q {z}) 0 with h1 | h1
    · rw [h1, mul_zero]
    · have h2 : (κ ^ n) z {y} = 0 := le_antisymm (hzero z (pos_iff_ne_zero.mpr h1)) bot_le
      rw [h2, zero_mul]
  exact hpos.ne' hsum

private lemma nonneg_of_superharmonic_on_inv {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {S_inv T : Set S} (hinv : ∀ q ∈ S_inv, ∀ y : S, 0 < κ q {y} → y ∈ S_inv)
    (hreach : ∀ q ∈ S_inv, ∃ n : ℕ, 0 < (κ ^ n) q T)
    {Δ : S → ℝ} (hT : ∀ q ∈ S_inv ∩ T, 0 ≤ Δ q)
    (hsuper : ∀ q ∈ S_inv \ T, ∑ y : S, (κ q {y}).toReal * Δ y ≤ Δ q)
    {q₀ : S} (hq₀ : q₀ ∈ S_inv) : 0 ≤ Δ q₀ := by
  classical
  let sInv : Finset S := Finset.univ.filter (· ∈ S_inv)
  have hsInv : sInv.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
  obtain ⟨q_min, hq_min_fin, hq_min_le⟩ := Finset.exists_min_image sInv Δ hsInv
  have hq_min_inv : q_min ∈ S_inv := (Finset.mem_filter.mp hq_min_fin).2
  by_contra! hlt0
  have hq₀_min : Δ q_min < 0 :=
    (hq_min_le q₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩)).trans_lt hlt0
  let M_min : Set S := {q | q ∈ S_inv ∧ Δ q = Δ q_min}
  have hq_min_M : q_min ∈ M_min := ⟨hq_min_inv, rfl⟩
  have hstep_M : ∀ q ∈ M_min, ∀ z : S, 0 < κ q {z} → z ∈ M_min := fun q ⟨hqS, hqΔ⟩ z hz ↦ by
    have hq_not_T : q ∉ T := fun hqT ↦ by linarith [hT q ⟨hqS, hqT⟩]
    have hsup := hsuper q ⟨hqS, hq_not_T⟩
    have hzS : z ∈ S_inv := hinv q hqS z hz
    have hprob_sum : ∑ y : S, (κ q {y}).toReal = 1 := by
      have h1 : ∑ y : S, κ q {y} = 1 :=
        (sum_measure_singleton (μ := κ q) (s := Finset.univ)).trans (by simp)
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ENNReal.toReal_one] at h2
      exact h2
    have hdiff_le : ∑ y : S, (κ q {y}).toReal * (Δ y - Δ q) ≤ 0 := by
      have hsub_eq :
          ∑ y : S, (κ q {y}).toReal * (Δ y - Δ q) =
            (∑ y : S, (κ q {y}).toReal * Δ y) - Δ q := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob_sum, one_mul]
      linarith
    have hterm_nn : ∀ y ∈ (Finset.univ : Finset S), 0 ≤ (κ q {y}).toReal * (Δ y - Δ q) :=
      fun y _ ↦ by
        rcases eq_or_ne (κ q {y}) 0 with hy0 | hy0
        · rw [hy0, ENNReal.toReal_zero, zero_mul]
        · have hyS : y ∈ S_inv := hinv q hqS y (pos_iff_ne_zero.mpr hy0)
          have hle : Δ q ≤ Δ y := by
            rw [hqΔ]
            exact hq_min_le y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyS⟩)
          exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hle)
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp
      (le_antisymm hdiff_le (Finset.sum_nonneg hterm_nn)) z (Finset.mem_univ z)
    have hz_real_pos : 0 < (κ q {z}).toReal :=
      ENNReal.toReal_pos hz.ne' (measure_ne_top _ _)
    rcases mul_eq_zero.mp hterm_zero with h0 | h0
    · exact absurd h0 hz_real_pos.ne'
    · exact ⟨hzS, by linarith⟩
  have hpow_M : ∀ n : ℕ, ∀ q ∈ M_min, ∀ y : S, 0 < (κ ^ n) q {y} → y ∈ M_min := by
    intro n
    induction n with
    | zero =>
      intro q hqM y hy
      rw [show (κ ^ 0 : Kernel S S) = Kernel.id from rfl, Kernel.id_apply] at hy
      have hyq : y = q := by
        by_contra hne
        rw [Measure.dirac_apply' _ (measurableSet_singleton y)] at hy
        simp [Ne.symm hne] at hy
      exact hyq ▸ hqM
    | succ n ih =>
      intro q hqM y hy
      obtain ⟨z, hz, hzy⟩ := kernel_pow_succ_pos_exists κ n hy
      exact ih z (hstep_M q hqM z hz) y hzy
  obtain ⟨n, hn⟩ := hreach q_min hq_min_inv
  have hsum_pos : 0 < ∑ y ∈ Finset.univ.filter (· ∈ T), (κ ^ n) q_min {y} := by
    have heq : ∑ y ∈ Finset.univ.filter (· ∈ T), (κ ^ n) q_min {y} = (κ ^ n) q_min T := by
      rw [sum_measure_singleton]
      congr 1; ext y; simp
    rwa [heq]
  have hex : ∃ y ∈ Finset.univ.filter (· ∈ T), 0 < (κ ^ n) q_min {y} := by
    by_contra! hle
    have hsum0 : ∑ y ∈ Finset.univ.filter (· ∈ T), (κ ^ n) q_min {y} = 0 :=
      Finset.sum_eq_zero fun y hy ↦ le_antisymm (hle y hy) bot_le
    exact hsum_pos.ne' hsum0
  obtain ⟨y, hyT_fin, hy_pos⟩ := hex
  have hyM := hpow_M n q_min hq_min_M y hy_pos
  have hyT : y ∈ T := (Finset.mem_filter.mp hyT_fin).2
  linarith [hT y ⟨hyM.1, hyT⟩, hyM.2]

private lemma sum_eq_integral_fintype {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (q : S) (f : S → ℝ) :
    ∑ y : S, (κ q {y}).toReal * f y = ∫ y, f y ∂(κ q) := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [measureReal_def, smul_eq_mul]

/-- Valid invariant set `(n_A, n_B) = (0, 0) ∨ 1 ≤ n_B` for the rectangular walk. -/
def rectValidSet (M_A Hmax : ℕ) : Set (Fin (M_A + 1) × Fin (Hmax + 1)) :=
  {q | q = (0, 0) ∨ 1 ≤ q.2.1}

/-- Membership equivalence for `rectValidSet`. -/
@[simp, grind =]
theorem mem_rectValidSet_iff {M_A Hmax : ℕ} {q : Fin (M_A + 1) × Fin (Hmax + 1)} :
    q ∈ rectValidSet M_A Hmax ↔ q = (0, 0) ∨ 1 ≤ q.2.1 := by
  rw [rectValidSet, Set.mem_ofPred_eq]

private lemma rectValidSet_inv (M_A Hmax : ℕ) (p : unitInterval) :
    ∀ q ∈ rectValidSet M_A Hmax,
      ∀ y : Fin (M_A + 1) × Fin (Hmax + 1), 0 < rectangleWalkKernel M_A Hmax p q {y} →
        y ∈ rectValidSet M_A Hmax := by
  intro q hq y hy
  rw [rectangleWalkKernel_apply] at hy
  by_cases hq1 : q.1.1 = 0
  · rw [ite_eq_left hq1] at hy
    by_cases hq2 : q.2.1 = 0
    · rw [ite_eq_left hq2] at hy
      have hy0 : y = (0, 0) := by
        by_contra hne
        rw [Measure.dirac_apply' _ (measurableSet_singleton y)] at hy
        simp [Ne.symm hne] at hy
      exact Or.inl hy0
    · rw [ite_eq_right hq2] at hy
      let u : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨min 1 M_A, by omega⟩, q.2)
      let v : Fin (M_A + 1) × Fin (Hmax + 1) := (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
      by_cases hyu : y = u
      · rw [hyu]; right; dsimp [u]; omega
      · by_cases hyv : y = v
        · rw [hyv]
          rcases eq_or_lt_of_le (show 1 ≤ q.2.1 by omega) with hq2_1 | hq2_gt
          · left; ext <;> simp [v, hq2_1]
          · right; dsimp [v]; omega
        · rw [bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete
            (by intro h; exact hyu h.symm) (by intro h; exact hyv h.symm)] at hy
          exact absurd hy (lt_irrefl 0)
  · rw [ite_eq_right hq1] at hy
    have hq2_ge : 1 ≤ q.2.1 := by
      rcases hq with rfl | h
      · simp at hq1
      · exact h
    let u : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨min (q.1.1 + 1) M_A, by omega⟩, q.2)
    let v : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)
    by_cases hyu : y = u
    · rw [hyu]; right; exact hq2_ge
    · by_cases hyv : y = v
      · rw [hyv]; right; exact hq2_ge
      · rw [bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete
          (by intro h; exact hyu h.symm) (by intro h; exact hyv h.symm)] at hy
        exact absurd hy (lt_irrefl 0)

private lemma rectWalk_reaches_zero_superset (M_A Hmax : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (E : Set (Fin (M_A + 1) × Fin (Hmax + 1)))
    (q : Fin (M_A + 1) × Fin (Hmax + 1)) :
    ∃ n : ℕ, 0 < ((rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu hlamA hmu)) ^ n) q
        ({(0, 0)} ∪ E) := by
  set p := priorityStepProb lamA mu hlamA hmu
  set κ := rectangleWalkKernel M_A Hmax p
  have hne := rectangleWalk_meanSetHittingTime_zero_ne_top M_A Hmax hlamA hmu
    (priorityStepProb_coe lamA mu hlamA hmu) q.1 q.2
  have h1 := κ.hittingAfter_ne_top_of_meanSetHittingTime_ne_top MeasurableSet.of_discrete hne
  by_contra! hzero
  have h0 : ∀ n : ℕ, (κ ^ n) q {(0, 0)} = 0 := fun n ↦ by
    have hle : (κ ^ n) q {(0, 0)} ≤ (κ ^ n) q ({(0, 0)} ∪ E) :=
      measure_mono Set.subset_union_left
    exact le_antisymm (hle.trans (hzero n)) bot_le
  have hsub : {ω : ℕ → Fin (M_A + 1) × Fin (Hmax + 1) |
      hittingAfter (fun k w ↦ w k) ({(0, 0)} : Set _) 0 ω ≠ ⊤} ⊆
      ⋃ n : ℕ, (fun ω : ℕ → Fin (M_A + 1) × Fin (Hmax + 1) ↦ ω n) ⁻¹' {(0, 0)} := by
    intro ω hω
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω
    have hmem := hittingAfter_mem_set_of_ne_top (u := fun k w ↦ w k)
      (s := ({(0, 0)} : Set _)) (n := 0) (ω := ω) hω
    change ω (hittingAfter (fun k w ↦ w k) ({(0, 0)} : Set _) 0 ω).untopA ∈ ({(0, 0)} : Set _)
      at hmem
    have hu : (hittingAfter (fun k w ↦ w k) ({(0, 0)} : Set _) 0 ω).untopA = n := by
      rw [← hn]; rfl
    rw [hu] at hmem
    exact Set.mem_iUnion.mpr ⟨n, hmem⟩
  have hnull : markovChainLaw (Measure.dirac q) κ
      (⋃ n : ℕ, (fun ω : ℕ → Fin (M_A + 1) × Fin (Hmax + 1) ↦ ω n) ⁻¹' {(0, 0)}) = 0 := by
    refine measure_iUnion_null fun n ↦ ?_
    rw [← Measure.map_apply (measurable_pi_apply n) MeasurableSet.of_discrete,
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
    exact h0 n
  have hle0 := (measure_mono hsub).trans hnull.le
  rw [h1] at hle0
  exact one_ne_zero (le_antisymm hle0 bot_le)

private lemma rectWalkBarrierPayoff_poiss {M_A Hmax : ℕ} (R_B C_B : ℝ) {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) (B : ℕ) {q : Fin (M_A + 1) × Fin (Hmax + 1)}
    (hqT : q ∉ ({(0, 0)} : Set (Fin (M_A + 1) × Fin (Hmax + 1))) ∪ rectExitSet M_A Hmax B) :
    ∑ y : Fin (M_A + 1) × Fin (Hmax + 1),
        (rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu hlamA hmu) q {y}).toReal *
          rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu y.1.1 y.2.1 B -
        C_B / (lamA + mu) =
      rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu q.1.1 q.2.1 B := by
  set p := priorityStepProb lamA mu hlamA hmu
  set κ := rectangleWalkKernel M_A Hmax p
  set A₀ : Set (Fin (M_A + 1) × Fin (Hmax + 1)) := {(0, 0)}
  set E := rectExitSet M_A Hmax B
  set T := A₀ ∪ E
  let W : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ := fun z ↦
    rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu z.1.1 z.2.1 B
  have hW_eq : ∀ z : Fin (M_A + 1) × Fin (Hmax + 1),
      W z = R_B * κ.hitBeforeProb A₀ E z -
        C_B * ((κ.meanSetHittingTime T z).toReal / (lamA + mu)) := fun z ↦
    rectWalkBarrierPayoff_of_pos R_B C_B hlamA hmu (by omega) (by omega) B
  have hmean_ne : ∀ z : Fin (M_A + 1) × Fin (Hmax + 1), κ.meanSetHittingTime T z ≠ ⊤ := fun z ↦
    (κ.meanSetHittingTime_anti z Set.subset_union_left |>.trans_lt
      (rectangleWalk_meanSetHittingTime_zero_ne_top M_A Hmax hlamA hmu
        (priorityStepProb_coe lamA mu hlamA hmu) z.1 z.2).lt_top).ne
  have hp_int : κ.hitBeforeProb A₀ E q = ∫ y, κ.hitBeforeProb A₀ E y ∂(κ q) :=
    κ.hitBeforeProb_eq_integral MeasurableSet.of_discrete MeasurableSet.of_discrete hqT
  have hm_eq : (κ.meanSetHittingTime T q).toReal =
      1 + ∫ y, (κ.meanSetHittingTime T y).toReal ∂(κ q) := by
    have h1 := κ.meanSetHittingTime_eq_one_add_lintegral (A := T) MeasurableSet.of_discrete hqT
    have hlint_ne : ∫⁻ y, κ.meanSetHittingTime T y ∂(κ q) ≠ ⊤ := fun htop ↦
      hmean_ne q (by rw [h1, htop, add_top])
    rw [h1, ENNReal.toReal_add ENNReal.one_ne_top hlint_ne, ENNReal.toReal_one,
      integral_toReal (κ.measurable_meanSetHittingTime MeasurableSet.of_discrete).aemeasurable
        (Eventually.of_forall fun y ↦ (hmean_ne y).lt_top)]
  have hW_fun :
      W = fun y ↦ R_B * κ.hitBeforeProb A₀ E y -
        (C_B / (lamA + mu)) * (κ.meanSetHittingTime T y).toReal := by
    ext y; rw [hW_eq y]; ring
  change ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * W y - C_B / (lamA + mu) = W q
  rw [sum_eq_integral_fintype κ q W, hW_fun, integral_sub
    ((κ.integrable_hitBeforeProb MeasurableSet.of_discrete MeasurableSet.of_discrete q).const_mul
      R_B)
    (Integrable.of_finite), integral_const_mul, integral_const_mul, ← hp_int,
    show ∫ y, (κ.meanSetHittingTime T y).toReal ∂(κ q) = (κ.meanSetHittingTime T q).toReal - 1
      by linarith]
  ring

/-- Bellman superharmonic upper bound on `rectValidSet`. -/
lemma rect_bellman_upper_bound {M_A Hmax : ℕ} {R_B C_B lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) {B : ℕ} (hB : 1 ≤ B)
    {U : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ}
    (hU0 : R_B ≤ U (0, 0))
    (hUE : ∀ q ∈ rectValidSet M_A Hmax ∩ rectExitSet M_A Hmax B, 0 ≤ U q)
    (hUsuper : ∀ q ∈ rectValidSet M_A Hmax \ ({(0, 0)} ∪ rectExitSet M_A Hmax B),
      ∑ y : Fin (M_A + 1) × Fin (Hmax + 1),
        (rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu hlamA hmu) q {y}).toReal * U y -
          C_B / (lamA + mu) ≤ U q)
    {q₀ : Fin (M_A + 1) × Fin (Hmax + 1)} (hq₀ : q₀ ∈ rectValidSet M_A Hmax) :
    rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu q₀.1.1 q₀.2.1 B ≤ U q₀ := by
  set p := priorityStepProb lamA mu hlamA hmu
  set κ := rectangleWalkKernel M_A Hmax p
  set E := rectExitSet M_A Hmax B
  let W : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ := fun q ↦
    rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu q.1.1 q.2.1 B
  have hΔ := nonneg_of_superharmonic_on_inv κ (rectValidSet_inv M_A Hmax p)
    (fun q _ ↦ rectWalk_reaches_zero_superset M_A Hmax hlamA hmu E q) (Δ := fun q ↦ U q - W q)
    (fun q ⟨hqS, hqT⟩ ↦ by
      rcases hqT with hqA | hqE
      · have hq0 : q = (0, 0) := hqA
        subst hq0
        have hW0 : W (0, 0) = R_B := rectWalkBarrierPayoff_zero_zero R_B C_B hlamA hmu hB
        linarith
      · have hWE : W q = 0 := rectWalkBarrierPayoff_self R_B C_B lamA mu hqE
        linarith [hUE q ⟨hqS, hqE⟩])
    (fun q ⟨hqS, hqT⟩ ↦ by
      have hsum_sub :
          ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * (U y - W y) =
            (∑ y, (κ q {y}).toReal * U y) - ∑ y, (κ q {y}).toReal * W y := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsum_sub]
      linarith [hUsuper q ⟨hqS, hqT⟩, rectWalkBarrierPayoff_poiss R_B C_B hlamA hmu B hqT])
    hq₀
  change 0 ≤ U q₀ - W q₀ at hΔ
  linarith

private lemma rectWalkBarrierPayoff_neg {M_A Hmax : ℕ} (R_B C_B lamA mu : ℝ) (nA b B : ℕ) :
    rectWalkBarrierPayoff M_A Hmax (-R_B) (-C_B) lamA mu nA b B =
      -rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA b B := by
  by_cases h : 0 < lamA ∧ 0 < mu ∧ nA ≤ M_A ∧ b ≤ Hmax
  · simp only [rectWalkBarrierPayoff_of_pos _ _ h.1 h.2.1 h.2.2.1 h.2.2.2 B]; ring
  · simp only [rectWalkBarrierPayoff_def, dite_eq_right h, neg_zero]

/-- Bellman harmonic equality on `rectValidSet`. -/
lemma rect_bellman_eq_of_harmonic {M_A Hmax : ℕ} {R_B C_B lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) {B : ℕ} (hB : 1 ≤ B)
    {U : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ}
    (hU0 : U (0, 0) = R_B)
    (hUE : ∀ q ∈ rectValidSet M_A Hmax ∩ rectExitSet M_A Hmax B, U q = 0)
    (hUharm : ∀ q ∈ rectValidSet M_A Hmax \ ({(0, 0)} ∪ rectExitSet M_A Hmax B),
      ∑ y : Fin (M_A + 1) × Fin (Hmax + 1),
        (rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu hlamA hmu) q {y}).toReal * U y -
          C_B / (lamA + mu) = U q)
    {q₀ : Fin (M_A + 1) × Fin (Hmax + 1)} (hq₀ : q₀ ∈ rectValidSet M_A Hmax) :
    rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu q₀.1.1 q₀.2.1 B = U q₀ := by
  have h1 := rect_bellman_upper_bound hlamA hmu hB hU0.symm.le
    (fun q hq ↦ (hUE q hq).symm.le) (fun q hq ↦ (hUharm q hq).le) hq₀
  have h2 := rect_bellman_upper_bound (R_B := -R_B) (C_B := -C_B) hlamA hmu hB (U := fun q ↦ -U q)
    (by linarith) (fun q hq ↦ by simp [hUE q hq])
    (fun q hq ↦ by
      simp_rw [mul_neg, Finset.sum_neg_distrib, neg_div]
      linarith [hUharm q hq])
    hq₀
  rw [rectWalkBarrierPayoff_neg] at h2
  linarith

/-- Strict Bellman upper bound when one-step drift is strictly negative. -/
lemma rect_bellman_strict_neg {M_A Hmax : ℕ} {R_B C_B lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) {B : ℕ} (hB : 1 ≤ B)
    {U : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ}
    (hU0 : R_B ≤ U (0, 0))
    (hUE : ∀ q ∈ rectValidSet M_A Hmax ∩ rectExitSet M_A Hmax B, 0 ≤ U q)
    (hUsuper : ∀ q ∈ rectValidSet M_A Hmax \ ({(0, 0)} ∪ rectExitSet M_A Hmax B),
      ∑ y : Fin (M_A + 1) × Fin (Hmax + 1),
        (rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu hlamA hmu) q {y}).toReal * U y -
          C_B / (lamA + mu) ≤ U q)
    {q₀ : Fin (M_A + 1) × Fin (Hmax + 1)} (hq₀S : q₀ ∈ rectValidSet M_A Hmax)
    (hq₀T : q₀ ∉ ({(0, 0)} : Set (Fin (M_A + 1) × Fin (Hmax + 1))) ∪ rectExitSet M_A Hmax B)
    (hUq₀ : U q₀ = 0)
    (hstrict : ∑ y : Fin (M_A + 1) × Fin (Hmax + 1),
      (rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu hlamA hmu) q₀ {y}).toReal * U y -
        C_B / (lamA + mu) < U q₀) :
    rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu q₀.1.1 q₀.2.1 B < 0 := by
  set p := priorityStepProb lamA mu hlamA hmu
  set κ := rectangleWalkKernel M_A Hmax p
  have hpoiss := rectWalkBarrierPayoff_poiss R_B C_B hlamA hmu B hq₀T
  have hsum_le :
      ∑ y : Fin (M_A + 1) × Fin (Hmax + 1),
          (κ q₀ {y}).toReal * rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu y.1.1 y.2.1 B ≤
        ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q₀ {y}).toReal * U y := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rcases eq_or_ne (κ q₀ {y}) 0 with hy0 | hy0
    · rw [hy0, ENNReal.toReal_zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (rect_bellman_upper_bound hlamA hmu hB hU0 hUE hUsuper
        (rectValidSet_inv M_A Hmax p q₀ hq₀S y (pos_iff_ne_zero.mpr hy0))) ENNReal.toReal_nonneg
  linarith

/-- Expansion of one-step expectation on `rectValidSet \ {(0, 0)}`. -/
lemma sum_rectWalk_valid {M_A Hmax : ℕ} (p : unitInterval)
    (f : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ)
    {q : Fin (M_A + 1) × Fin (Hmax + 1)} (hqS : q ∈ rectValidSet M_A Hmax) (hq0 : q ≠ (0, 0)) :
    ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (rectangleWalkKernel M_A Hmax p q {y}).toReal * f y =
      (p : ℝ) * f (⟨min (q.1.1 + 1) M_A, by omega⟩, q.2) +
        (1 - (p : ℝ)) * (if q.1.1 = 0 then f (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
          else f (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)) := by
  have hq2 : 1 ≤ q.2.1 := hqS.resolve_left hq0
  obtain ⟨a, b⟩ := q
  dsimp only at hq2
  have hb_lt : b.1 < Hmax + 1 := b.2
  have ha_lt : a.1 < M_A + 1 := a.2
  rcases eq_or_ne a.1 0 with ha0 | ha_ne
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b.1 ≠ 0)
    let jb : Fin Hmax := ⟨j, by omega⟩
    have ha_eq : a = 0 := Fin.ext ha0
    have hb_eq : b = jb.succ := Fin.ext (by simp [jb, hj])
    rw [ha_eq, hb_eq, sum_eq_integral_fintype, rectangleWalkKernel_apply_zero_succ,
      integral_bernoulliMeasure]
    simp only [smul_eq_mul, Fin.val_zero, zero_add, ite_true, Fin.val_succ, jb, Nat.add_sub_cancel]
    rfl
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero ha_ne
    let ia : Fin M_A := ⟨i, by omega⟩
    have ha_eq : a = ia.succ := Fin.ext (by simp [ia, hi])
    rw [ha_eq, sum_eq_integral_fintype, rectangleWalkKernel_apply_succ, integral_bernoulliMeasure]
    rw [ite_eq_right (by omega : (ia.succ : Fin (M_A + 1)).1 ≠ 0)]
    simp only [smul_eq_mul, Fin.val_succ, ia, Nat.add_sub_cancel]
    rfl

/-- Poisson identity for `R_B - C_B * rectTimeClosedForm` on `rectangleWalkKernel`. -/
lemma rectTimeClosedForm_payoff_poiss {M_A Hmax : ℕ} (R_B C_B : ℝ) {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) {q : Fin (M_A + 1) × Fin (Hmax + 1)} (hq0 : q ≠ (0, 0)) :
    let W : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ := fun z ↦
      R_B - C_B * rectTimeClosedForm M_A lamA mu z.1.1 z.2.1
    ∑ y : Fin (M_A + 1) × Fin (Hmax + 1),
        (rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu hlamA hmu) q {y}).toReal * W y -
      C_B / (lamA + mu) = W q := by
  set B_big := M_A + Hmax + 2
  set p := priorityStepProb lamA mu hlamA hmu
  set κ := rectangleWalkKernel M_A Hmax p
  have hE_empty : ∀ z : Fin (M_A + 1) × Fin (Hmax + 1), z ∉ rectExitSet M_A Hmax B_big :=
    fun z hz ↦ by simp only [mem_rectExitSet_iff, B_big] at hz; omega
  have hW_eq : ∀ z : Fin (M_A + 1) × Fin (Hmax + 1),
      rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu z.1.1 z.2.1 B_big =
        R_B - C_B * rectTimeClosedForm M_A lamA mu z.1.1 z.2.1 := fun z ↦ by
    rw [rectWalkBarrierPayoff_of_pos R_B C_B hlamA hmu (by omega) (by omega) B_big]
    dsimp only
    have hsub : rectExitSet M_A Hmax B_big = ∅ := Set.eq_empty_of_forall_notMem hE_empty
    have hhit : κ.hitBeforeProb {(0, 0)} (rectExitSet M_A Hmax B_big) z = 1 := by
      rw [hsub, Kernel.hitBeforeProb_def, measureReal_def,
        show hitBeforeEvent ({(0, 0)} : Set (Fin (M_A + 1) × Fin (Hmax + 1))) ∅ =
          {ω | hittingAfter (fun k w ↦ w k) ({(0, 0)} : Set _) 0 ω ≠ ⊤} by
            ext ω; simp [lt_top_iff_ne_top],
        κ.hittingAfter_ne_top_of_meanSetHittingTime_ne_top MeasurableSet.of_discrete
          (rectangleWalk_meanSetHittingTime_zero_ne_top M_A Hmax hlamA hmu
            (priorityStepProb_coe lamA mu hlamA hmu) z.1 z.2),
        ENNReal.toReal_one]
    have hunion : ({(0, 0)} : Set _) ∪ rectExitSet M_A Hmax B_big = {(0, 0)} := by
      rw [hsub, Set.union_empty]
    rw [hhit, mul_one, hunion, rectangleWalk_meanSetHittingTime_zero M_A Hmax hlamA hmu
      (priorityStepProb_coe lamA mu hlamA hmu) z.1 z.2]
  have hqT :
      q ∉ ({(0, 0)} : Set (Fin (M_A + 1) × Fin (Hmax + 1))) ∪ rectExitSet M_A Hmax B_big := by
    rintro (h | h)
    · exact hq0 h
    · exact hE_empty q h
  have hpoiss := rectWalkBarrierPayoff_poiss R_B C_B hlamA hmu B_big hqT
  simpa only [hW_eq] using hpoiss

end RectWalkBarrierPayoff

end Papers.arxiv_2502_05906
