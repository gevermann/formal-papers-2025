module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Hod, "Sisyphus random walks in the
   presence of moving traps", arXiv:2503.08171 (v1), https://arxiv.org/abs/2503.08171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2503_08171.AsymptoticAnsatz
public import Papers.arxiv_2503_08171.CharEq
public import Papers.arxiv_2503_08171.DelayRecurrence
public import Papers.arxiv_2503_08171.FlooredTrapAsymptotics
public import Papers.arxiv_2503_08171.FlooredTrapBounds
public import Papers.arxiv_2503_08171.Model
public import Papers.arxiv_2503_08171.MovingTrapBounds
public import Papers.arxiv_2503_08171.Recurrence
public import Papers.arxiv_2503_08171.SubcriticalRegime
public import Papers.arxiv_2503_08171.SupercriticalRegime

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Source Counterexamples and Concrete Non-Vacuity Witnesses

This module formalizes explicit truncation-free counterexamples to the unconditioned formulas in
`arXiv:2503.08171v1` and instantiates the main asymptotic theorems on concrete parameter values
(`q = 1 / 2`, `b = 1`), under standard Lean axioms.

## Main declarations

* `survivalProb_above_trap_eq_one`, `totalPop_multiJump_lt_ne_one`: unit survival when the trap
  stays strictly above trajectories up to time `t`, contrasted with a positive monotone multi-jump
  trap where `2 < xT 2` yet `totalPop q xT 2 ≠ 1`.
* `absorbedAt_staticTrap_at_hit_ne_recurrence`, `absorbedAt_unitJump_ne_recurrence`,
  `absorbedAt_jumpAtHit_ne_pow`, `absorbedAt_multiJump_ne_recurrence`: truncation-free
  counterexamples demonstrating necessity of each regime condition in the moving-trap absorption
  recurrence.
* `witness_staticTrap_decay`, `witness_exactCharEqTrap_not_isBigO`,
  `witness_unflooredDelaySol_noteosc`, `witness_discrete_critLogTrap`,
  `witness_supercritical_and_subcritical`: concrete parameter witnesses at `q = 1 / 2`.

## Source correspondence

* Section 2, Eq. (5) `\label{Eq5}` (repaired): `survivalProb_above_trap_eq_one`,
  `totalPop_multiJump_lt_ne_one`.
* Section 3, Eq. (12) `\label{Eq12}` and Endnote `\bibitem{Notealph}` (repaired):
  `absorbedAt_staticTrap_at_hit_ne_recurrence`, `absorbedAt_unitJump_ne_recurrence`,
  `absorbedAt_jumpAtHit_ne_pow`, `absorbedAt_multiJump_ne_recurrence`.
* Sections 1, 4, and 5 (`\label{Eq3}`, `\label{Eq16}`, `\label{Eq20}`, `\bibitem{Noteund}`,
  `\bibitem{Noteosc}`, `\bibitem{Noteflo}`): `witness_staticTrap_decay`,
  `witness_exactCharEqTrap_not_isBigO`, `witness_unflooredDelaySol_noteosc`,
  `witness_discrete_critLogTrap`, `witness_supercritical_and_subcritical`.
-/

public section

namespace Papers.arxiv_2503_08171

open Filter Topology

/-! ### Counterexamples to unconditioned pre-crossing and recurrence formulas -/

/-- When a trap stays strictly above `t` for all `s ≤ t`, every Sisyphus trajectory survives
with probability `1`. -/
theorem survivalProb_above_trap_eq_one (q : unitInterval) (t : ℕ) :
    survivalProb q (fun _ ↦ t + 1) t = 1 :=
  survivalProb_eq_one_of_forall_lt q (fun _ ↦ t + 1) t fun _ hs ↦ Nat.lt_succ_of_le hs

/-- For a positive, non-decreasing trap with a multi-unit jump (`xT s = 1` for `s ≤ 1`,
`xT s = 3` for `s ≥ 2`), `2 < xT 2` holds yet `0 < totalPop q xT 2` and `totalPop q xT 2 ≠ 1`
whenever `0 < q < 1`. -/
theorem totalPop_multiJump_lt_ne_one (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    let xT : ℕ → ℕ := fun s ↦ if s ≤ 1 then 1 else 3
    (∀ s, 0 < xT s) ∧ Monotone xT ∧ 2 < xT 2 ∧
      0 < totalPop q xT 2 ∧ totalPop q xT 2 ≠ 1 := by
  intro xT
  have hpos : ∀ s, 0 < xT s := by
    intro s; dsimp only [xT]; split_ifs <;> omega
  have hmono : Monotone xT := by
    intro a b hab; dsimp only [xT]; split_ifs <;> omega
  have hS0 : survivalProb q xT 0 = 1 := by
    simp [survivalProb_zero, hpos 0]
  have hS1 : survivalProb q xT 1 = 1 - (q : ℝ) := by
    rw [survivalProb_succ_of_pos q xT 0 (hpos 1), hS0]
    have hx1 : xT 1 - 1 = 0 := by simp [xT]
    rw [hx1, Finset.range_zero, Finset.sum_empty]
    ring
  have hp1_0 : popAt q xT 1 0 = survivalProb q xT 1 := by
    have hsum := survivalProb_eq_sum_popAt q xT 1
    have hx1 : xT 1 = 1 := by simp [xT]
    rw [hx1, Finset.sum_range_one] at hsum
    exact hsum.symm
  have hp1_1 : popAt q xT 1 1 = 0 :=
    popAt_eq_zero_of_le q xT 1 1 (by simp [xT])
  have hS2 : totalPop q xT 2 = 1 - (q : ℝ) := by
    rw [← survivalProb_def, survivalProb_succ_of_pos q xT 1 (hpos 2)]
    have hx2 : xT 2 - 1 = 2 := by simp [xT]
    rw [hx2, Finset.sum_range_succ, Finset.sum_range_one, hp1_0, hp1_1, hS1]
    ring
  refine ⟨hpos, hmono, by simp [xT], ?_, ?_⟩
  · rw [hS2]; exact sub_pos.mpr hq1
  · rw [hS2]; linarith

/-- At the first stationary hitting time `t = xT t = 1`, `absorbedAt q (staticTrap 1) 1 = q`,
which differs from `(q : ℝ) ^ (staticTrap 1 1) * (1 - (q : ℝ)) * s` for every probability value
`s ∈ Set.Icc (0 : ℝ) 1` whenever `0 < q < 1`. -/
theorem absorbedAt_staticTrap_at_hit_ne_recurrence (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    absorbedAt q (staticTrap 1) 1 = (q : ℝ) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        absorbedAt q (staticTrap 1) 1 ≠ (q : ℝ) ^ (staticTrap 1 1) * (1 - (q : ℝ)) * s := by
  have habs : absorbedAt q (staticTrap 1) 1 = (q : ℝ) := by
    simpa using absorbedAt_eq_pow_at_trap q (staticTrap 1) 1 (by simp)
      (fun _ _ ↦ by simp) le_rfl (by simp) (by simp)
  refine ⟨habs, fun s hs ↦ ?_⟩
  rw [habs, staticTrap_apply, pow_one]
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hmul1 : (1 - (q : ℝ)) * s ≤ 1 - (q : ℝ) := mul_le_of_le_one_right h1q.le hs.2
  have hmul2 : (q : ℝ) * ((1 - (q : ℝ)) * s) ≤ (q : ℝ) * (1 - (q : ℝ)) :=
    mul_le_mul_of_nonneg_left hmul1 hq0.le
  nlinarith

/-- On a post-crossing unit trap advance (`xT 2 = 1 < 2 = xT 3 < 3`), `absorbedAt q xT 3 = 0`,
refuting application of the delayed recurrence without the stationarity hypothesis
`xT t = xT (t - 1)`. -/
theorem absorbedAt_unitJump_ne_recurrence (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    let xT : ℕ → ℕ := fun t ↦ if t ≤ 2 then 1 else 2
    absorbedAt q xT 3 = 0 ∧
      absorbedAt q xT 3 ≠
        (q : ℝ) ^ (xT 3) * (1 - (q : ℝ)) * survivalProb q xT (3 - xT 3 - 1) := by
  intro xT
  have hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1 := by
    intro s _; dsimp only [xT]; split_ifs <;> omega
  have habs : absorbedAt q xT 3 = 0 :=
    absorbedAt_eq_zero_of_jump q xT 3 (by omega) (by simp [xT]) (hstep 3 (by omega))
  have hrhs : (q : ℝ) ^ (xT 3) * (1 - (q : ℝ)) * survivalProb q xT (3 - xT 3 - 1) =
      (q : ℝ) ^ 2 * (1 - (q : ℝ)) := by
    have hx3 : xT 3 = 2 := by simp [xT]
    have hx0 : 0 < xT 0 := by simp [xT]
    rw [hx3]
    simp [survivalProb_zero, hx0]
  have hpos : 0 < (q : ℝ) ^ 2 * (1 - (q : ℝ)) :=
    mul_pos (pow_pos hq0 2) (sub_pos.mpr hq1)
  exact ⟨habs, by linarith⟩

/-- At a hitting time `t = xT t = 2` where the trap simultaneously jumps (`xT 1 = 1 < 2 = xT 2`),
`absorbedAt q xT 2 = 0 ≠ q ^ 2` and `survivalProb q xT 2 ≠ 1 - q ^ 2` for `0 < q < 1`, showing
that the boundary formulas `d(t) = q ^ xT(t)` and `S(t) = 1 - q ^ xT(t)` also require
`xT t = xT (t - 1)`. -/
theorem absorbedAt_jumpAtHit_ne_pow (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    let xT : ℕ → ℕ := fun t ↦ if t ≤ 1 then 1 else 2
    2 = xT 2 ∧ absorbedAt q xT 2 = 0 ∧ absorbedAt q xT 2 ≠ (q : ℝ) ^ (xT 2) ∧
      survivalProb q xT 2 ≠ 1 - (q : ℝ) ^ (xT 2) := by
  intro xT
  have hstep : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1 := by
    intro s _; dsimp only [xT]; split_ifs <;> omega
  have habs : absorbedAt q xT 2 = 0 :=
    absorbedAt_eq_zero_of_jump q xT 2 (by omega) (by simp [xT]) (hstep 2 (by omega))
  have hx0 : 0 < xT 0 := by simp [xT]
  have hS0 : survivalProb q xT 0 = 1 := by simp [survivalProb_zero, hx0]
  have hS1 : survivalProb q xT 1 = 1 - (q : ℝ) := by
    rw [survivalProb_succ_of_pos q xT 0 (by simp [xT]), hS0]
    have hx1 : xT 1 - 1 = 0 := by simp [xT]
    rw [hx1, Finset.range_zero, Finset.sum_empty]
    ring
  have hS2 : survivalProb q xT 2 = 1 - (q : ℝ) := by
    have habs_eq : survivalProb q xT 1 - survivalProb q xT 2 = 0 := by
      simpa [absorbedAt_def] using habs
    linarith
  have hx2 : xT 2 = 2 := by simp [xT]
  refine ⟨hx2.symm, habs, ?_, ?_⟩
  · rw [habs, hx2]; exact (pow_pos hq0 2).ne
  · rw [hS2, hx2]; nlinarith

/-- Following a multi-unit upward trap jump (`xT 2 = 1`, `xT 3 = xT 4 = 3`), no walker reaches
position `3` at time `4`, so `absorbedAt q xT 4 = 0` even though `xT 4 = xT 3 < 4`. -/
theorem absorbedAt_multiJump_ne_recurrence (q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    let xT : ℕ → ℕ := fun t ↦ if t ≤ 2 then 1 else 3
    xT 4 = xT 3 ∧ xT 4 < 4 ∧ absorbedAt q xT 4 = 0 ∧
      absorbedAt q xT 4 ≠
        (q : ℝ) ^ (xT 4) * (1 - (q : ℝ)) * survivalProb q xT (4 - xT 4 - 1) := by
  intro xT
  have hp2_1 : popAt q xT 2 1 = 0 :=
    popAt_eq_zero_of_le q xT 2 1 (by simp [xT])
  have hp3_2 : popAt q xT 3 2 = 0 := by
    rw [popAt_succ_succ q xT 2 1 (by simp [xT]), hp2_1, mul_zero]
  have hS3 : survivalProb q xT 3 = popAt q xT 3 0 + popAt q xT 3 1 := by
    rw [survivalProb_eq_sum_popAt]
    have hx3 : xT 3 = 3 := by simp [xT]
    rw [hx3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hp3_2, add_zero]
  have hS4 : survivalProb q xT 4 = survivalProb q xT 3 := by
    rw [survivalProb_succ_of_pos q xT 3 (by simp [xT])]
    have hx4 : xT 4 - 1 = 2 := by simp [xT]
    rw [hx4, Finset.sum_range_succ, Finset.sum_range_one, ← hS3]
    ring
  have habs : absorbedAt q xT 4 = 0 := by
    rw [absorbedAt_def, show 4 - 1 = 3 from rfl, hS4, sub_self]
  have hrhs : (q : ℝ) ^ (xT 4) * (1 - (q : ℝ)) * survivalProb q xT (4 - xT 4 - 1) =
      (q : ℝ) ^ 3 * (1 - (q : ℝ)) := by
    have hx4 : xT 4 = 3 := by simp [xT]
    have hx0 : 0 < xT 0 := by simp [xT]
    rw [hx4]
    simp [survivalProb_zero, hx0]
  have hpos : 0 < (q : ℝ) ^ 3 * (1 - (q : ℝ)) :=
    mul_pos (pow_pos hq0 3) (sub_pos.mpr hq1)
  exact ⟨by simp [xT], by simp [xT], habs, by linarith⟩

/-! ### Concrete non-vacuity instantiations at `q = 1 / 2` -/

/-- Concrete step probability `q = 1 / 2` in `unitInterval`. -/
@[expose]
noncomputable def halfProb : unitInterval := ⟨1 / 2, by norm_num⟩

private lemma halfProb_pos : 0 < (halfProb : ℝ) := by
  change (0 : ℝ) < 1 / 2; norm_num

private lemma halfProb_lt_one : (halfProb : ℝ) < 1 := by
  change (1 / 2 : ℝ) < 1; norm_num

/-- Concrete witness for static-trap exponential decay at `q = 1 / 2` and `L = 2`. -/
theorem witness_staticTrap_decay :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun t : ℕ ↦ -Real.log (survivalProb halfProb (staticTrap 2) t) / (t : ℝ))
        atTop (𝓝 (-Real.log r)) :=
  ⟨staticTrapRoot halfProb 2,
    staticTrapRoot_mem_Ioo halfProb 2 halfProb_pos halfProb_lt_one (by omega),
    tendsto_neg_log_survivalProb_staticTrap halfProb 2 halfProb_pos halfProb_lt_one (by omega)⟩

/-- Concrete witness for the subleading logarithmic correction in the characteristic equation at
`q = 1 / 2` and `b = 1`. -/
theorem witness_exactCharEqTrap_not_isBigO :
    ¬ (fun t : ℝ ↦
        (halfProb : ℝ) ^ exactCharEqTrap (halfProb : ℝ) (hodBeta (halfProb : ℝ) 1) t -
          hodBeta (halfProb : ℝ) 1 / ((1 - (halfProb : ℝ)) * t)) =O[atTop]
      fun t : ℝ ↦ t ^ (-2 : ℝ) :=
  exactCharEqTrap_sub_not_isBigO halfProb_pos halfProb_lt_one
    (hodBeta_pos halfProb_pos halfProb_lt_one)

/-- Concrete witness for the unfloored continuous-delay power-law asymptotic expansion at
`q = 1 / 2` and `b = 1`. -/
theorem witness_unflooredDelaySol_noteosc :
    ∃ (S : ℕ → ℝ) (α : ℝ),
      IsUnflooredDelaySol halfProb (hodCritCoeff (halfProb : ℝ)) 1 S ∧
        0 < α ∧
        (fun t : ℕ ↦
          (t : ℝ) ^ (hodBeta (halfProb : ℝ) 1) * S t / α -
            (1 + hodEps (halfProb : ℝ) 1 * Real.log (t : ℝ) / (t : ℝ))) =O[atTop]
          fun t : ℕ ↦ (t : ℝ)⁻¹ :=
  exists_unflooredDelaySol_noteosc halfProb halfProb_pos halfProb_lt_one 1

/-- Concrete witness for the discrete floored critical trap exponent shift and log-periodic
oscillations at `q = 1 / 2` and `b = 1`. -/
theorem witness_discrete_critLogTrap :
    Tendsto (fun t : ℕ ↦
        -Real.log (survivalProb halfProb (logFloorTrap (hodCritCoeff (halfProb : ℝ)) 1) t) /
          Real.log (t : ℝ))
      atTop (𝓝 (hodFlooredBeta (halfProb : ℝ) 1)) ∧
      ∀ α : ℝ, ¬ Tendsto (fun t : ℕ ↦
        (t : ℝ) ^ (hodFlooredBeta (halfProb : ℝ) 1) *
          survivalProb halfProb (logFloorTrap (hodCritCoeff (halfProb : ℝ)) 1) t)
        atTop (𝓝 α) :=
  ⟨tendsto_neg_log_survivalProb_div_log_critLogTrap halfProb_pos halfProb_lt_one 1,
    not_tendsto_rpow_hodFlooredBeta_mul_survivalProb halfProb_pos halfProb_lt_one 1⟩

/-- Concrete witness for the supercritical (`a = 2 * a_c`) and subcritical (`a = a_c / 2`)
regimes at `q = 1 / 2` and `b = 1`. -/
theorem witness_supercritical_and_subcritical :
    (∃ S_inf : ℝ, 0 < S_inf ∧
      Tendsto (survivalProb halfProb (logFloorTrap (2 * hodCritCoeff (halfProb : ℝ)) 1))
        atTop (𝓝 S_inf)) ∧
      ∀ β : ℝ, Tendsto (fun t : ℕ ↦
        (t : ℝ) ^ β *
          survivalProb halfProb (logFloorTrap (hodCritCoeff (halfProb : ℝ) / 2) 1) t)
        atTop (𝓝 0) := by
  have ha := hodCritCoeff_pos halfProb_pos halfProb_lt_one
  exact ⟨tendsto_survivalProb_supercritical halfProb halfProb_pos halfProb_lt_one
      (by linarith) 1,
    tendsto_rpow_mul_survivalProb_subcritical halfProb halfProb_pos halfProb_lt_one
      (by linarith) (by linarith) 1⟩

end Papers.arxiv_2503_08171
