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

public import Papers.arxiv_2502_05906.FullyStrategic
public import Papers.arxiv_2502_05906.FullyStrategicRegime1

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Strategic Queues with Priority Classes: Fully-Strategic Regime 2 and Sufficient Statistics

This module formalizes Regime 2 (`E(M_A, 0) ≤ R_B / C_B`, Theorem
`\label{theo:OptThresholdB-customers}` and Claim `\label{cl:G-increasing}`) and the observable
sufficient statistics remark (`\label{re:observanle-n}`) of Section 4 (`\label{se:fully-strategic}`)
of Maurizio D'Andrea and Marco Scarsini, *Strategic Queues with Priority Classes*
(`arXiv:2502.05906v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2502.05906».fullyStratV`, `Papers.«arxiv-2502.05906».fullyStratT`,
  `Papers.«arxiv-2502.05906».fullyStratServeProb`, `Papers.«arxiv-2502.05906».fullyStratExitTime`,
  `Papers.«arxiv-2502.05906».fullyStratExpectedTime`,
  `Papers.«arxiv-2502.05906».fullyStratGReal`, `Papers.«arxiv-2502.05906».fullyStratG`,
  `Papers.«arxiv-2502.05906».cl_G_increasing`,
  `Papers.«arxiv-2502.05906».rectWalk_regime2_formulas`,
  `Papers.«arxiv-2502.05906».theoOptThresholdB_optimal`: Regime 2 thresholds, monotonicity of `G`,
  2D walk identification, and global 2D Bellman optimality.
* `Papers.«arxiv-2502.05906».fullyStrat_observable_sufficient_stats`,
  `Papers.«arxiv-2502.05906».fullyStrat_regime1_witness`,
  `Papers.«arxiv-2502.05906».fullyStrat_regime2_witness`: Remark `\label{re:observanle-n}` and
  non-degenerate parameter witnesses for both regimes.

## Source correspondence

`arXiv20250314.tex` (`arXiv:2502.05906v2`, Section 4):
* `\label{theo:OptThresholdB-customers}`, `\label{eq:BThresholdStrat}`,
  `\label{eq:Threshold-FS-Bcustomer}`, `\label{eq:random-walk-1}`, `\label{eq:P-n-2}`,
  `\label{eq:Brianna-joins}`, `\label{eq:Brianna-joins-2}`,
  `\label{eq:Brianna-joins-rho-not-1}`, `\label{eq:G(n)}`, `\label{cl:G-increasing}`,
  `\label{eq:0=0}`, `\label{re:observanle-n}`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_05906

/-! ### 4. Regime 2: `E(M_A, 0) ≤ R_B / C_B`
(`\label{theo:OptThresholdB-customers}`, `\label{cl:G-increasing}`) -/

section Regime2

/-- First-stage threshold `V_B = ⌊(R_B / C_B - U_{M_A}) / H(0, 1)⌋` in Regime 2
(`\label{eq:BThresholdStrat}`). -/
noncomputable def fullyStratV (M_A : ℕ) (R_B C_B lamA mu : ℝ) : ℕ :=
  Nat.floor ((R_B / C_B - uTimeClosedForm M_A lamA mu M_A) / rectUnitTime M_A lamA mu)

/-- Definitional expansion of `fullyStratV`. -/
theorem fullyStratV_def (M_A : ℕ) (R_B C_B lamA mu : ℝ) :
    fullyStratV M_A R_B C_B lamA mu =
      Nat.floor ((R_B / C_B - uTimeClosedForm M_A lamA mu M_A) /
        rectUnitTime M_A lamA mu) := (rfl)

/-- Second-stage reneging threshold `T_B = M_A + V_B` in Regime 2
(`\label{eq:Threshold-FS-Bcustomer}`). -/
noncomputable def fullyStratT (M_A : ℕ) (R_B C_B lamA mu : ℝ) : ℕ :=
  M_A + fullyStratV M_A R_B C_B lamA mu

/-- Definitional expansion of `fullyStratT`. -/
theorem fullyStratT_def (M_A : ℕ) (R_B C_B lamA mu : ℝ) :
    fullyStratT M_A R_B C_B lamA mu = M_A + fullyStratV M_A R_B C_B lamA mu := (rfl)

private lemma rectUnitTime_eq_piecewise (M_A : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) :
    rectUnitTime M_A lamA mu =
      if lamA = mu then ((M_A : ℝ) + 1) / mu
      else (1 - (lamA / mu) ^ (M_A + 1)) / (mu * (1 - lamA / mu)) := by
  by_cases hEq : lamA = mu
  · subst hEq
    rw [ite_eq_left rfl, rectUnitTime_eq_sum M_A hlamA hlamA, div_self hlamA.ne']
    simp; ring
  · rw [ite_eq_right hEq, rectUnitTime_eq_sum M_A hlamA hmu]
    set ρ := lamA / mu
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h.symm)
    have hρ1 : ρ - 1 ≠ 0 := fun h ↦ h1ρ (by linarith)
    have hsum : ∑ k ∈ Finset.range (M_A + 1), ρ ^ k = (1 - ρ ^ (M_A + 1)) / (1 - ρ) := by
      rw [eq_div_of_mul_eq hρ1 (geom_sum_mul ρ (M_A + 1))]; field_simp [h1ρ, hρ1]; ring
    rw [hsum]; field_simp [hmu.ne', h1ρ]

/-- Closed-form piecewise formula `\label{eq:BThresholdStrat}` for `fullyStratV`. -/
theorem fullyStratV_eq_piecewise (M_A : ℕ) {R_B C_B lamA mu : ℝ} (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    fullyStratV M_A R_B C_B lamA mu =
      if lamA = mu then Nat.floor (R_B * mu / (C_B * ((M_A : ℝ) + 1)) - (M_A : ℝ) / 2)
      else
        let rhoA := lamA / mu
        Nat.floor (((1 - rhoA) / (1 - rhoA ^ (M_A + 1))) *
          (R_B * mu / C_B -
            (1 / (1 - rhoA)) * ((M_A : ℝ) - (rhoA / (1 - rhoA)) * (1 - rhoA ^ M_A)))) := by
  rw [fullyStratV_def, rectUnitTime_eq_piecewise M_A hlamA hmu,
    uTimeClosedForm_max_eq_gamma_div M_A hlamA hmu]
  by_cases hEq : lamA = mu
  · subst hEq
    rw [ite_eq_left rfl, ite_eq_left rfl, div_self hlamA.ne', gamma_one_eq]
    congr 1; field_simp [hC_B.ne', hlamA.ne', (show (M_A : ℝ) + 1 ≠ 0 by positivity)]
  · rw [ite_eq_right hEq, ite_eq_right hEq]
    set ρ := lamA / mu
    have hρ_ne : ρ ≠ 1 := fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h)
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ_ne.symm
    have hpow : 1 - ρ ^ (M_A + 1) ≠ 0 := by
      rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
      · exact sub_ne_zero.mpr (pow_lt_one₀ (div_pos hlamA hmu).le hlt (Nat.succ_ne_zero _)).ne'
      · exact sub_ne_zero.mpr (one_lt_pow₀ hgt (Nat.succ_ne_zero _)).ne
    rw [gamma_eq_of_ne_one hρ_ne, Real.rpow_natCast]
    congr 1; field_simp [hC_B.ne', hmu.ne', h1ρ, hpow]

/-- In Regime 2 (`E(M_A, 0) ≤ R_B / C_B`), `1 ≤ V_B` and `V_B` brackets
`(R_B / C_B - U_{M_A}) / H(0, 1)`. -/
theorem fullyStratV_spec {M_A : ℕ} {R_B C_B lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu)
    (hRegime2 : fullyStratNoRenegingTime M_A lamA mu M_A 0 ≤ R_B / C_B) :
    let V_B := fullyStratV M_A R_B C_B lamA mu
    1 ≤ V_B ∧
      uTimeClosedForm M_A lamA mu M_A + (V_B : ℝ) * rectUnitTime M_A lamA mu ≤ R_B / C_B ∧
      R_B / C_B < uTimeClosedForm M_A lamA mu M_A + ((V_B : ℝ) + 1) * rectUnitTime M_A lamA mu := by
  dsimp only
  have hunit := rectUnitTime_pos M_A hlamA hmu
  rw [fullyStratNoRenegingTime_eq_uTime_add] at hRegime2
  simp only [Nat.cast_one, zero_add, one_mul] at hRegime2
  set q : ℝ := (R_B / C_B - uTimeClosedForm M_A lamA mu M_A) / rectUnitTime M_A lamA mu
  have h1q : 1 ≤ q := (le_div_iff₀ hunit).mpr (by linarith)
  have hfl : (fullyStratV M_A R_B C_B lamA mu : ℝ) ≤ q := by
    rw [fullyStratV_def]; exact Nat.floor_le (by linarith)
  have hlt : q < (fullyStratV M_A R_B C_B lamA mu : ℝ) + 1 := by
    rw [fullyStratV_def]; exact Nat.lt_floor_add_one q
  refine ⟨by rw [fullyStratV_def]; exact Nat.floor_pos.mpr h1q, ?_, ?_⟩
  · have := (le_div_iff₀ hunit).mp hfl; linarith
  · have := (div_lt_iff₀ hunit).mp hlt; linarith

/-- Service probability `P(n)` (`\label{eq:P-n-2}`) for a `B`-customer in Regime 2 when the total
number of customers in the system (including the tagged customer) equals `n + 1` (`V_B ≤ n`). -/
noncomputable def fullyStratServeProb (M_A V_B : ℕ) (lamA mu : ℝ) (n : ℕ) : ℝ :=
  let T_B := M_A + V_B
  let rhoA := lamA / mu
  if lamA = mu then ((T_B - n : ℕ) : ℝ) / ((M_A : ℝ) + 1)
  else (1 - rhoA ^ (T_B - n)) / (1 - rhoA ^ (M_A + 1))

/-- Definitional expansion of `fullyStratServeProb`. -/
theorem fullyStratServeProb_def (M_A V_B : ℕ) (lamA mu : ℝ) (n : ℕ) :
    fullyStratServeProb M_A V_B lamA mu n =
      if lamA = mu then ((M_A + V_B - n : ℕ) : ℝ) / ((M_A : ℝ) + 1)
      else (1 - (lamA / mu) ^ (M_A + V_B - n)) / (1 - (lamA / mu) ^ (M_A + 1)) := (rfl)

/-- Conditional (unnormalized) exit time `E'(n)` (`\label{eq:Brianna-joins}`,
`\label{eq:Brianna-joins-2}`) until reaching either `n_B = V_B` or reneging at `T_B + 1`. -/
noncomputable def fullyStratExitTime (M_A V_B : ℕ) (lamA mu : ℝ) (n : ℕ) : ℝ :=
  let T_B := M_A + V_B
  let rhoA := lamA / mu
  if lamA = mu then (((n + 1 - V_B : ℕ) : ℝ) * ((T_B - n : ℕ) : ℝ)) / (2 * mu)
  else
    (((n + 1 - V_B : ℕ) : ℝ) * (1 - rhoA ^ (M_A + 1)) -
        ((M_A : ℝ) + 1) * (rhoA ^ (T_B - n) - rhoA ^ (M_A + 1))) /
      (mu * (1 - rhoA) * (1 - rhoA ^ (M_A + 1)))

/-- Definitional expansion of `fullyStratExitTime`. -/
theorem fullyStratExitTime_def (M_A V_B : ℕ) (lamA mu : ℝ) (n : ℕ) :
    fullyStratExitTime M_A V_B lamA mu n =
      if lamA = mu then (((n + 1 - V_B : ℕ) : ℝ) * ((M_A + V_B - n : ℕ) : ℝ)) / (2 * mu)
      else
        (((n + 1 - V_B : ℕ) : ℝ) * (1 - (lamA / mu) ^ (M_A + 1)) -
            ((M_A : ℝ) + 1) * ((lamA / mu) ^ (M_A + V_B - n) - (lamA / mu) ^ (M_A + 1))) /
          (mu * (1 - lamA / mu) * (1 - (lamA / mu) ^ (M_A + 1))) := (rfl)

/-- Total expected sojourn time `E(n) = E'(n) + P(n) H(0, V_B)` in Regime 2 for a `B`-customer at
total pre-entry count `n ≥ V_B`. -/
noncomputable def fullyStratExpectedTime (M_A V_B : ℕ) (lamA mu : ℝ) (n : ℕ) : ℝ :=
  fullyStratExitTime M_A V_B lamA mu n +
    fullyStratServeProb M_A V_B lamA mu n * rectTimeClosedForm M_A lamA mu 0 V_B

/-- Definitional expansion of `fullyStratExpectedTime`. -/
theorem fullyStratExpectedTime_def (M_A V_B : ℕ) (lamA mu : ℝ) (n : ℕ) :
    fullyStratExpectedTime M_A V_B lamA mu n =
      fullyStratExitTime M_A V_B lamA mu n +
        fullyStratServeProb M_A V_B lamA mu n * rectTimeClosedForm M_A lamA mu 0 V_B := (rfl)

/-- Continuous auxiliary function `G(x) = E'(x) / P(x)` (`\label{eq:G(n)}`) for `ρ_A ≠ 1`. -/
noncomputable def fullyStratGReal (M_A V_B : ℕ) (lamA mu x : ℝ) : ℝ :=
  let rhoA := lamA / mu
  let T_B : ℝ := (M_A : ℝ) + (V_B : ℝ)
  ((x + 1 - (V_B : ℝ)) * (1 - rhoA ^ (M_A + 1)) -
      ((M_A : ℝ) + 1) * (rhoA ^ (T_B - x) - rhoA ^ (M_A + 1))) /
    (mu * (1 - rhoA) * (1 - rhoA ^ (T_B - x)))

/-- Definitional expansion of `fullyStratGReal`. -/
theorem fullyStratGReal_def (M_A V_B : ℕ) (lamA mu x : ℝ) :
    fullyStratGReal M_A V_B lamA mu x =
      ((x + 1 - (V_B : ℝ)) * (1 - (lamA / mu) ^ (M_A + 1)) -
          ((M_A : ℝ) + 1) * ((lamA / mu) ^ ((M_A : ℝ) + (V_B : ℝ) - x) -
            (lamA / mu) ^ (M_A + 1))) /
        (mu * (1 - lamA / mu) * (1 - (lamA / mu) ^ ((M_A : ℝ) + (V_B : ℝ) - x))) := (rfl)

/-- Discrete `G(n) = E'(n) / P(n)` for `ρ_A ≠ 1` and `n < M_A + V_B`. -/
noncomputable def fullyStratG (M_A V_B : ℕ) (lamA mu : ℝ) (n : ℕ) : ℝ :=
  let T_B := M_A + V_B
  let rhoA := lamA / mu
  (((n + 1 - V_B : ℕ) : ℝ) * (1 - rhoA ^ (M_A + 1)) -
      ((M_A : ℝ) + 1) * (rhoA ^ (T_B - n) - rhoA ^ (M_A + 1))) /
    (mu * (1 - rhoA) * (1 - rhoA ^ (T_B - n)))

/-- Definitional expansion of `fullyStratG`. -/
theorem fullyStratG_def (M_A V_B : ℕ) (lamA mu : ℝ) (n : ℕ) :
    fullyStratG M_A V_B lamA mu n =
      (((n + 1 - V_B : ℕ) : ℝ) * (1 - (lamA / mu) ^ (M_A + 1)) -
          ((M_A : ℝ) + 1) * ((lamA / mu) ^ (M_A + V_B - n) - (lamA / mu) ^ (M_A + 1))) /
        (mu * (1 - lamA / mu) * (1 - (lamA / mu) ^ (M_A + V_B - n))) := (rfl)

/-- Strict positivity of `fullyStratServeProb` for `n < M_A + V_B`. -/
theorem fullyStratServeProb_pos (M_A V_B : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu)
    {n : ℕ} (hn : n < M_A + V_B) : 0 < fullyStratServeProb M_A V_B lamA mu n := by
  rw [fullyStratServeProb_def]
  by_cases hEq : lamA = mu
  · rw [ite_eq_left hEq]
    exact div_pos (by exact_mod_cast (by omega : 0 < M_A + V_B - n)) (by positivity)
  · rw [ite_eq_right hEq]
    set ρ := lamA / mu
    have hρ_pos : 0 < ρ := div_pos hlamA hmu
    have hρ_ne : ρ ≠ 1 := fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h)
    rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
    · exact div_pos (sub_pos.mpr (pow_lt_one₀ hρ_pos.le hlt (by omega)))
        (sub_pos.mpr (pow_lt_one₀ hρ_pos.le hlt (Nat.succ_ne_zero _)))
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (one_lt_pow₀ hgt (by omega)))
        (sub_neg.mpr (one_lt_pow₀ hgt (Nat.succ_ne_zero _)))

/-- Boundary identity `fullyStratServeProb (V_B - 1) = 1` when `1 ≤ V_B`. -/
@[simp, grind =]
theorem fullyStratServeProb_pred (M_A : ℕ) {V_B : ℕ} (hV : 1 ≤ V_B) {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    fullyStratServeProb M_A V_B lamA mu (V_B - 1) = 1 := by
  rw [fullyStratServeProb_def, show M_A + V_B - (V_B - 1) = M_A + 1 by omega]
  by_cases hEq : lamA = mu
  · rw [ite_eq_left hEq, Nat.cast_add, Nat.cast_one, div_self (by positivity)]
  · rw [ite_eq_right hEq]
    have hρ_ne : lamA / mu ≠ 1 := fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h)
    have hne : 1 - (lamA / mu) ^ (M_A + 1) ≠ 0 := by
      rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
      · exact sub_ne_zero.mpr (pow_lt_one₀ (div_pos hlamA hmu).le hlt (Nat.succ_ne_zero _)).ne'
      · exact sub_ne_zero.mpr (one_lt_pow₀ hgt (Nat.succ_ne_zero _)).ne
    exact div_self hne

/-- Absorbing-barrier value `fullyStratServeProb (M_A + V_B) = 0`. -/
@[simp, grind =]
theorem fullyStratServeProb_top (M_A V_B : ℕ) (lamA mu : ℝ) :
    fullyStratServeProb M_A V_B lamA mu (M_A + V_B) = 0 := by
  simp [fullyStratServeProb_def]

/-- Boundary identity `fullyStratExitTime (V_B - 1) = 0` when `1 ≤ V_B`. -/
@[simp, grind =]
theorem fullyStratExitTime_pred (M_A : ℕ) {V_B : ℕ} (hV : 1 ≤ V_B) (lamA mu : ℝ) :
    fullyStratExitTime M_A V_B lamA mu (V_B - 1) = 0 := by
  rw [fullyStratExitTime_def, show V_B - 1 + 1 - V_B = 0 by omega,
    show M_A + V_B - (V_B - 1) = M_A + 1 by omega]
  simp

/-- Absorbing-barrier value `fullyStratExitTime (M_A + V_B) = 0`. -/
@[simp, grind =]
theorem fullyStratExitTime_top (M_A V_B : ℕ) (lamA mu : ℝ) :
    fullyStratExitTime M_A V_B lamA mu (M_A + V_B) = 0 := by
  rw [fullyStratExitTime_def, show M_A + V_B + 1 - V_B = M_A + 1 by omega,
    show M_A + V_B - (M_A + V_B) = 0 by omega]
  simp

/-- Algebraic identity `E'(n) = P(n) * G(n)` for `ρ_A ≠ 1` and `n < M_A + V_B`. -/
theorem fullyStratExitTime_eq_mul_G (M_A V_B : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu)
    (hne : lamA ≠ mu) {n : ℕ} (hn : n < M_A + V_B) :
    fullyStratExitTime M_A V_B lamA mu n =
      fullyStratServeProb M_A V_B lamA mu n * fullyStratG M_A V_B lamA mu n := by
  rw [fullyStratExitTime_def, fullyStratServeProb_def, fullyStratG_def,
    ite_eq_right hne, ite_eq_right hne]
  have hρ_ne : lamA / mu ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hmu.ne').mp h)
  have hpow : 1 - (lamA / mu) ^ (M_A + 1) ≠ 0 := by
    rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
    · exact sub_ne_zero.mpr (pow_lt_one₀ (div_pos hlamA hmu).le hlt (Nat.succ_ne_zero _)).ne'
    · exact sub_ne_zero.mpr (one_lt_pow₀ hgt (Nat.succ_ne_zero _)).ne
  have hpow_n : 1 - (lamA / mu) ^ (M_A + V_B - n) ≠ 0 := by
    rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
    · exact sub_ne_zero.mpr (pow_lt_one₀ (div_pos hlamA hmu).le hlt (by omega)).ne'
    · exact sub_ne_zero.mpr (one_lt_pow₀ hgt (by omega)).ne
  field_simp [hpow, hpow_n, hmu.ne', sub_ne_zero.mpr hρ_ne.symm]

/-- Agreement of discrete `fullyStratG` with `fullyStratGReal` on `[V_B - 1, M_A + V_B]`. -/
theorem fullyStratG_eq_fullyStratGReal (M_A V_B : ℕ) (lamA mu : ℝ) {n : ℕ}
    (hn1 : V_B ≤ n + 1) (hn2 : n ≤ M_A + V_B) :
    fullyStratG M_A V_B lamA mu n = fullyStratGReal M_A V_B lamA mu n := by
  rw [fullyStratG_def, fullyStratGReal_def]
  have hc1 : ((n + 1 - V_B : ℕ) : ℝ) = (n : ℝ) + 1 - (V_B : ℝ) := by
    have h := Nat.cast_sub (R := ℝ) hn1; push_cast at h; exact h
  have hc2 : ((M_A + V_B - n : ℕ) : ℝ) = (M_A : ℝ) + (V_B : ℝ) - (n : ℝ) := by
    have h := Nat.cast_sub (R := ℝ) hn2; push_cast at h; exact h
  rw [hc1, ← Real.rpow_natCast (lamA / mu) (M_A + V_B - n), hc2]

/-- **Monotonicity of `G` (`\label{cl:G-increasing}`).** When `0 < λ_A`, `0 < μ`, and `λ_A ≠ μ`,
`fullyStratGReal M_A V_B lamA mu` is monotonically increasing on `[V_B, T_B - 1]`. -/
theorem cl_G_increasing (M_A V_B : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu)
    (hne : lamA ≠ mu) :
    MonotoneOn (fullyStratGReal M_A V_B lamA mu)
      (Set.Icc (V_B : ℝ) ((M_A : ℝ) + (V_B : ℝ) - 1)) := by
  set ρ : ℝ := lamA / mu
  set T_B : ℝ := (M_A : ℝ) + (V_B : ℝ)
  have hρ_pos : 0 < ρ := div_pos hlamA hmu
  have hρ_ne : ρ ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hmu.ne').mp h)
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ_ne.symm
  have hhas : ∀ x ∈ Set.Icc (V_B : ℝ) (T_B - 1),
      HasDerivAt (fullyStratGReal M_A V_B lamA mu)
        (((1 - ρ ^ (M_A + 1)) / (mu * (1 - ρ))) *
          ((1 - ρ ^ (T_B - x) + ρ ^ (T_B - x) * Real.log (ρ ^ (T_B - x))) /
            (1 - ρ ^ (T_B - x)) ^ 2)) x := fun x hx ↦ by
    have hu_ne : T_B - x ≠ 0 := by linarith [hx.2]
    have hpow_ne : 1 - ρ ^ (T_B - x) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have h1 := h.symm
      rw [Real.rpow_def_of_pos hρ_pos, Real.exp_eq_one_iff] at h1
      exact (mul_ne_zero (Real.log_ne_zero_of_pos_of_ne_one hρ_pos hρ_ne) hu_ne) h1
    have hD_ne : mu * (1 - ρ) * (1 - ρ ^ (T_B - x)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hmu.ne' h1ρ) hpow_ne
    have hpow_deriv :
        HasDerivAt (fun t : ℝ ↦ ρ ^ (T_B - t)) (-(Real.log ρ * ρ ^ (T_B - x))) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ T_B - t) (-1) x := by
        simpa using (hasDerivAt_const x T_B).fun_sub (hasDerivAt_id x)
      convert hsub.const_rpow hρ_pos using 1; ring
    have hN_deriv :
        HasDerivAt
          (fun t : ℝ ↦ (t + 1 - (V_B : ℝ)) * (1 - ρ ^ (M_A + 1)) -
            ((M_A : ℝ) + 1) * (ρ ^ (T_B - t) - ρ ^ (M_A + 1)))
          (1 * (1 - ρ ^ (M_A + 1)) -
            ((M_A : ℝ) + 1) * (-(Real.log ρ * ρ ^ (T_B - x)))) x :=
      ((((hasDerivAt_id x).add_const 1).sub_const (V_B : ℝ)).mul_const _).fun_sub
        ((hpow_deriv.sub_const _).const_mul ((M_A : ℝ) + 1))
    have hD_deriv :
        HasDerivAt (fun t : ℝ ↦ mu * (1 - ρ) * (1 - ρ ^ (T_B - t)))
          (mu * (1 - ρ) * (-( -(Real.log ρ * ρ ^ (T_B - x))))) x := by
      simpa using ((hasDerivAt_const x 1).fun_sub hpow_deriv).const_mul (mu * (1 - ρ))
    have hq := hN_deriv.div hD_deriv hD_ne
    change HasDerivAt (fullyStratGReal M_A V_B lamA mu) _ x at hq
    refine hq.congr_deriv ?_
    rw [Real.log_rpow hρ_pos]
    dsimp only [T_B]
    field_simp [hmu.ne', h1ρ, hpow_ne]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx ↦ (hhas x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hhas x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ ?_)
  rw [(hhas x (interior_subset hx)).deriv]
  have hunit_nn : 0 ≤ (1 - ρ ^ (M_A + 1)) / (mu * (1 - ρ)) := by
    have h := rectUnitTime_eq_piecewise M_A hlamA hmu
    rw [ite_eq_right hne] at h
    rw [← h]
    exact (rectUnitTime_pos M_A hlamA hmu).le
  have hlog_nn : 0 ≤ 1 - ρ ^ (T_B - x) + ρ ^ (T_B - x) * Real.log (ρ ^ (T_B - x)) := by
    by_cases h1 : ρ ^ (T_B - x) = 1
    · simp [h1]
    · exact (one_sub_add_mul_log_pos (Real.rpow_pos_of_pos hρ_pos _) h1).le
  exact mul_nonneg hunit_nn (div_nonneg hlog_nn (sq_nonneg _))

private lemma fullyStratG_le_uTime_max (M_A V_B : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) (hMA : 1 ≤ M_A) {n : ℕ} (hn1 : V_B ≤ n) (hn2 : n < M_A + V_B) :
    fullyStratExitTime M_A V_B lamA mu n ≤
      fullyStratServeProb M_A V_B lamA mu n * uTimeClosedForm M_A lamA mu M_A := by
  by_cases hEq : lamA = mu
  · subst hEq
    rw [fullyStratExitTime_def, fullyStratServeProb_def, uTimeClosedForm_def, ite_eq_left rfl,
      ite_eq_left rfl, ite_eq_left rfl]
    have hm_le : ((n + 1 - V_B : ℕ) : ℝ) ≤ (M_A : ℝ) := by
      exact_mod_cast (by omega : n + 1 - V_B ≤ M_A)
    have hprod : ((n + 1 - V_B : ℕ) : ℝ) * ((M_A + V_B - n : ℕ) : ℝ) / (2 * lamA) ≤
        (M_A : ℝ) * ((M_A + V_B - n : ℕ) : ℝ) / (2 * lamA) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg _)) (by positivity)
    refine hprod.trans_eq ?_
    field_simp [hlamA.ne', (show (M_A : ℝ) + 1 ≠ 0 by positivity)]
    ring
  · have hP := (fullyStratServeProb_pos M_A V_B hlamA hmu hn2).le
    rw [fullyStratExitTime_eq_mul_G M_A V_B hlamA hmu hEq hn2]
    refine mul_le_mul_of_nonneg_left ?_ hP
    rw [fullyStratG_eq_fullyStratGReal M_A V_B lamA mu (by omega) hn2.le]
    have hmono := cl_G_increasing M_A V_B hlamA hmu hEq
    have hn_le : (n : ℝ) ≤ (M_A : ℝ) + (V_B : ℝ) - 1 := by
      have hnat : (n : ℝ) + 1 ≤ (M_A : ℝ) + (V_B : ℝ) := by
        exact_mod_cast (by omega : n + 1 ≤ M_A + V_B)
      linarith
    have h1_le : (1 : ℝ) ≤ (M_A : ℝ) := by exact_mod_cast hMA
    have hx_mem : (n : ℝ) ∈ Set.Icc (V_B : ℝ) ((M_A : ℝ) + (V_B : ℝ) - 1) :=
      ⟨by exact_mod_cast hn1, hn_le⟩
    have htop_mem : (M_A : ℝ) + (V_B : ℝ) - 1 ∈ Set.Icc (V_B : ℝ) ((M_A : ℝ) + (V_B : ℝ) - 1) :=
      ⟨by linarith, le_rfl⟩
    have hle := hmono hx_mem htop_mem hn_le
    refine hle.trans_eq ?_
    rw [fullyStratGReal_def, uTimeClosedForm_max_eq_gamma_div M_A hlamA hmu]
    set ρ := lamA / mu
    have hρ_ne : ρ ≠ 1 := fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h)
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ_ne.symm
    rw [gamma_eq_of_ne_one hρ_ne,
      show (M_A : ℝ) + (V_B : ℝ) - ((M_A : ℝ) + (V_B : ℝ) - 1) = 1 by ring,
      Real.rpow_one, Real.rpow_natCast]
    field_simp [hmu.ne', h1ρ]; ring

private lemma rectTimeClosedForm_zero_eq (M_A : ℕ) (lamA mu : ℝ) (V_B : ℕ) :
    rectTimeClosedForm M_A lamA mu 0 V_B = (V_B : ℝ) * rectUnitTime M_A lamA mu := by
  rw [rectTimeClosedForm_eq_uTime_add, uTimeClosedForm_zero, zero_add, ← rectUnitTime_def]

/-- Nonnegativity of `R_B P(n) - C_B E(n)` on `V_B ≤ n < M_A + V_B` in Regime 2. -/
theorem fullyStratExpectedTime_payoff_nonneg {M_A : ℕ} {R_B C_B lamA mu : ℝ} (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu)
    (hRegime2 : fullyStratNoRenegingTime M_A lamA mu M_A 0 ≤ R_B / C_B)
    {n : ℕ} (hn1 : fullyStratV M_A R_B C_B lamA mu ≤ n)
    (hn2 : n < fullyStratT M_A R_B C_B lamA mu) :
    let V_B := fullyStratV M_A R_B C_B lamA mu
    0 ≤ R_B * fullyStratServeProb M_A V_B lamA mu n -
      C_B * fullyStratExpectedTime M_A V_B lamA mu n := by
  dsimp only
  set V_B := fullyStratV M_A R_B C_B lamA mu
  have hMA : 1 ≤ M_A := by rw [fullyStratT_def] at hn2; omega
  have hV_spec := fullyStratV_spec hlamA hmu hRegime2
  have hn_lt : n < M_A + V_B := by rwa [← fullyStratT_def]
  have hP := fullyStratServeProb_pos M_A V_B hlamA hmu hn_lt
  have hG := fullyStratG_le_uTime_max M_A V_B hlamA hmu hMA hn1 hn_lt
  rw [fullyStratExpectedTime_def, rectTimeClosedForm_zero_eq]
  have hbr :
      0 ≤ R_B - C_B * (uTimeClosedForm M_A lamA mu M_A + (V_B : ℝ) * rectUnitTime M_A lamA mu) := by
    have := mul_le_mul_of_nonneg_left hV_spec.2.1 hC_B.le
    rw [mul_div_cancel₀ _ hC_B.ne'] at this; linarith
  nlinarith [mul_le_mul_of_nonneg_left hG hC_B.le, mul_nonneg hP.le hbr]

private lemma fullyStratServeProb_poiss (M_A V_B : ℕ) {lamA mu : ℝ} (hlamA : 0 < lamA)
    (hmu : 0 < mu) {n : ℕ} (hn0 : 0 < n) (hn : n < M_A + V_B) :
    (priorityStepProb lamA mu hlamA hmu : ℝ) * fullyStratServeProb M_A V_B lamA mu (n + 1) +
        (1 - (priorityStepProb lamA mu hlamA hmu : ℝ)) *
          fullyStratServeProb M_A V_B lamA mu (n - 1) =
      fullyStratServeProb M_A V_B lamA mu n := by
  set k := M_A + V_B - n
  have hk1 : 1 ≤ k := by omega
  have hkm : M_A + V_B - (n + 1) = k - 1 := by omega
  have hkp : M_A + V_B - (n - 1) = k + 1 := by omega
  rw [fullyStratServeProb_def, fullyStratServeProb_def, fullyStratServeProb_def, hkm, hkp]
  by_cases hEq : lamA = mu
  · rw [ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq, priorityStepProb_coe, hEq]
    have hck : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have := Nat.cast_sub (R := ℝ) hk1; push_cast at this; exact this
    rw [hck, Nat.cast_add, Nat.cast_one]
    field_simp [hmu.ne', (show (M_A : ℝ) + 1 ≠ 0 by positivity)]; ring
  · rw [ite_eq_right hEq, ite_eq_right hEq, ite_eq_right hEq, priorityStepProb_coe]
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = lamA / mu := ⟨lamA / mu, rfl⟩
    have hρ_pos : 0 < ρ := by rw [hρ]; exact div_pos hlamA hmu
    have hlam : lamA = ρ * mu := by rw [hρ, div_mul_cancel₀ _ hmu.ne']
    have hk_pow : (lamA / mu) ^ k = ρ * ρ ^ (k - 1) := by
      rw [← hρ]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hk_p : (lamA / mu) ^ (k + 1) = ρ ^ 2 * ρ ^ (k - 1) := by
      rw [← hρ, show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
    have hρ_ne : ρ ≠ 1 := fun h ↦ hEq (by rw [hlam, h, one_mul])
    have hρ1 : 1 - ρ ^ (M_A + 1) ≠ 0 := by
      rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
      · exact sub_ne_zero.mpr (pow_lt_one₀ hρ_pos.le hlt (Nat.succ_ne_zero _)).ne'
      · exact sub_ne_zero.mpr (one_lt_pow₀ hgt (Nat.succ_ne_zero _)).ne
    have hρ_add : ρ + 1 ≠ 0 := by linarith
    rw [hk_p, hk_pow, ← hρ, hlam]
    field_simp [hmu.ne', hρ_add, hρ1]; ring

private lemma fullyStratExitTime_poiss (M_A V_B : ℕ) (hV : 1 ≤ V_B) {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) {n : ℕ} (hn1 : V_B ≤ n) (hn2 : n < M_A + V_B) :
    (priorityStepProb lamA mu hlamA hmu : ℝ) * fullyStratExitTime M_A V_B lamA mu (n + 1) +
        (1 - (priorityStepProb lamA mu hlamA hmu : ℝ)) *
          fullyStratExitTime M_A V_B lamA mu (n - 1) +
        1 / (lamA + mu) =
      fullyStratExitTime M_A V_B lamA mu n := by
  set k := M_A + V_B - n
  have hk1 : 1 ≤ k := by omega
  have h1 : ((n + 1 + 1 - V_B : ℕ) : ℝ) = (n : ℝ) + 1 - (V_B : ℝ) + 1 := by
    have h := Nat.cast_sub (R := ℝ) (by omega : V_B ≤ n + 1 + 1); push_cast at h ⊢; linarith
  have h1' : ((n + 1 - V_B : ℕ) : ℝ) = (n : ℝ) + 1 - (V_B : ℝ) := by
    have h := Nat.cast_sub (R := ℝ) (by omega : V_B ≤ n + 1); push_cast at h ⊢; linarith
  have h3 : ((n - 1 + 1 - V_B : ℕ) : ℝ) = (n : ℝ) + 1 - (V_B : ℝ) - 1 := by
    have h := Nat.cast_sub (R := ℝ) (by omega : V_B ≤ n - 1 + 1)
    have hn0 : 1 ≤ n := by omega
    have hns := Nat.cast_sub (R := ℝ) hn0
    push_cast at h hns ⊢; linarith
  have h2 : M_A + V_B - (n + 1) = k - 1 := by omega
  have h4 : M_A + V_B - (n - 1) = k + 1 := by omega
  rw [fullyStratExitTime_def, fullyStratExitTime_def, fullyStratExitTime_def,
    h1, h3, h1', h2, h4]
  have hck : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have := Nat.cast_sub (R := ℝ) hk1; push_cast at this; exact this
  by_cases hEq : lamA = mu
  · rw [ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq, priorityStepProb_coe,
      hEq, hck, Nat.cast_add, Nat.cast_one]
    field_simp [hmu.ne']; ring
  · rw [ite_eq_right hEq, ite_eq_right hEq, ite_eq_right hEq, priorityStepProb_coe]
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = lamA / mu := ⟨lamA / mu, rfl⟩
    have hρ_pos : 0 < ρ := by rw [hρ]; exact div_pos hlamA hmu
    have hlam : lamA = ρ * mu := by rw [hρ, div_mul_cancel₀ _ hmu.ne']
    have hk_pow : (lamA / mu) ^ k = ρ * ρ ^ (k - 1) := by
      rw [← hρ]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hk_p : (lamA / mu) ^ (k + 1) = ρ ^ 2 * ρ ^ (k - 1) := by
      rw [← hρ, show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
    have hρ_ne : ρ ≠ 1 := fun h ↦ hEq (by rw [hlam, h, one_mul])
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ_ne.symm
    have hρ_add : ρ + 1 ≠ 0 := by linarith
    have hpow : 1 - ρ ^ (M_A + 1) ≠ 0 := by
      rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
      · exact sub_ne_zero.mpr (pow_lt_one₀ hρ_pos.le hlt (Nat.succ_ne_zero _)).ne'
      · exact sub_ne_zero.mpr (one_lt_pow₀ hgt (Nat.succ_ne_zero _)).ne
    rw [hk_p, hk_pow, ← hρ, hlam]
    field_simp [hmu.ne', hρ_add, h1ρ, hpow]; ring

private lemma fullyStratServeProb_top_pred_eq (M_A V_B : ℕ) (hMA : 1 ≤ M_A) {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    fullyStratServeProb M_A V_B lamA mu (M_A + V_B - 1) = semiStratServeProb lamA mu M_A ∧
      fullyStratExitTime M_A V_B lamA mu (M_A + V_B - 1) =
        semiStratServeProb lamA mu M_A * uTimeClosedForm M_A lamA mu M_A := by
  have h1 : M_A + V_B - (M_A + V_B - 1) = 1 := by omega
  have h2 : M_A + V_B - 1 + 1 - V_B = M_A := by omega
  have hP : fullyStratServeProb M_A V_B lamA mu (M_A + V_B - 1) =
      semiStratServeProb lamA mu M_A := by
    rw [fullyStratServeProb_def, h1, semiStratServeProb_eq_inv_sum hmu.ne' M_A,
      show (M_A : ℝ) + 1 = ((M_A + 1 : ℕ) : ℝ) by push_cast; rfl]
    by_cases hEq : lamA = mu
    · rw [ite_eq_left hEq, hEq, div_self hmu.ne']
      simp [Finset.sum_const, Nat.cast_one]
    · rw [ite_eq_right hEq]
      set ρ := lamA / mu
      have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h.symm)
      have hρ1 : ρ - 1 ≠ 0 := fun h ↦ h1ρ (by linarith)
      have hsum : ∑ k ∈ Finset.range (M_A + 1), ρ ^ k = (1 - ρ ^ (M_A + 1)) / (1 - ρ) := by
        rw [eq_div_of_mul_eq hρ1 (geom_sum_mul ρ (M_A + 1))]; field_simp [h1ρ, hρ1]; ring
      rw [hsum, pow_one, one_div, inv_div]
  refine ⟨hP, ?_⟩
  by_cases hEq : lamA = mu
  · subst hEq
    have hP' : semiStratServeProb lamA lamA M_A = 1 / ((M_A : ℝ) + 1) := by
      rw [← hP, fullyStratServeProb_def, h1, ite_eq_left rfl]; simp
    rw [fullyStratExitTime_def, h2, h1, ite_eq_left rfl, hP', uTimeClosedForm_def, ite_eq_left rfl]
    field_simp [hlamA.ne', (show (M_A : ℝ) + 1 ≠ 0 by positivity)]; ring
  · rw [fullyStratExitTime_eq_mul_G M_A V_B hlamA hmu hEq (by omega), hP,
      fullyStratG_eq_fullyStratGReal M_A V_B lamA mu (by omega) (by omega)]
    congr 1
    rw [fullyStratGReal_def, uTimeClosedForm_max_eq_gamma_div M_A hlamA hmu]
    set ρ := lamA / mu
    have hρ_ne : ρ ≠ 1 := fun h ↦ hEq ((div_eq_one_iff_eq hmu.ne').mp h)
    have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ_ne.symm
    have hcast : ((M_A + V_B - 1 : ℕ) : ℝ) = (M_A : ℝ) + (V_B : ℝ) - 1 := by
      have h := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ M_A + V_B); push_cast at h; exact h
    rw [hcast, show (M_A : ℝ) + (V_B : ℝ) - ((M_A : ℝ) + (V_B : ℝ) - 1) = 1 by ring,
      Real.rpow_one, gamma_eq_of_ne_one hρ_ne, Real.rpow_natCast]
    field_simp [hmu.ne', h1ρ]; ring

private lemma mu_mul_semiStratServeProb_mul_rectUnitTime (M_A : ℕ) {lamA mu : ℝ}
    (hlamA : 0 < lamA) (hmu : 0 < mu) :
    mu * semiStratServeProb lamA mu M_A * rectUnitTime M_A lamA mu = 1 := by
  rw [semiStratServeProb_eq_inv_sum hmu.ne' M_A, rectUnitTime_eq_sum M_A hlamA hmu]
  have hpos : ∑ k ∈ Finset.range (M_A + 1), (lamA / mu) ^ k ≠ 0 := by
    have : 0 < ∑ k ∈ Finset.range (M_A + 1), (lamA / mu) ^ k := by
      rw [Finset.sum_range_succ']
      linarith [pow_zero (lamA / mu),
        Finset.sum_nonneg (s := Finset.range M_A) fun (k : ℕ) _ ↦
          pow_nonneg (div_pos hlamA hmu).le (k + 1)]
    exact this.ne'
  field_simp [hmu.ne', hpos]

private lemma regime2_U_data {M_A Hmax : ℕ} {R_B C_B lamA mu : ℝ} (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu)
    (hRegime2 : fullyStratNoRenegingTime M_A lamA mu M_A 0 ≤ R_B / C_B) :
    let V_B := fullyStratV M_A R_B C_B lamA mu
    let Bstar := M_A + V_B + 1
    let Φ : ℕ → ℝ := fun n ↦
      R_B * fullyStratServeProb M_A V_B lamA mu n - C_B * fullyStratExpectedTime M_A V_B lamA mu n
    let U : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ := fun q ↦
      if Bstar ≤ q.1.1 + q.2.1 then 0
      else if q.2.1 ≤ V_B then R_B - C_B * rectTimeClosedForm M_A lamA mu q.1.1 q.2.1
      else Φ (q.1.1 + q.2.1 - 1)
    U (0, 0) = R_B ∧ (∀ q, 0 ≤ U q) ∧
      ∀ q ∈ rectValidSet M_A Hmax \ {(0, 0)},
        let p := priorityStepProb lamA mu hlamA hmu
        let κ := rectangleWalkKernel M_A Hmax p
        ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * U y - C_B / (lamA + mu) ≤ U q ∧
          (q.1.1 + q.2.1 < Bstar →
            ∑ y : Fin (M_A + 1) × Fin (Hmax + 1),
              (κ q {y}).toReal * U y - C_B / (lamA + mu) = U q) ∧
          (Bstar ≤ q.1.1 + q.2.1 →
            ∑ y : Fin (M_A + 1) × Fin (Hmax + 1),
              (κ q {y}).toReal * U y - C_B / (lamA + mu) < U q) := by
  dsimp only
  set V_B := fullyStratV M_A R_B C_B lamA mu
  set T_B := M_A + V_B
  set Bstar := T_B + 1
  set p := priorityStepProb lamA mu hlamA hmu
  set κ := rectangleWalkKernel M_A Hmax p
  have hV := fullyStratV_spec hlamA hmu hRegime2
  let Φ : ℕ → ℝ := fun n ↦
    R_B * fullyStratServeProb M_A V_B lamA mu n - C_B * fullyStratExpectedTime M_A V_B lamA mu n
  let U : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ := fun q ↦
    if Bstar ≤ q.1.1 + q.2.1 then 0
    else if q.2.1 ≤ V_B then R_B - C_B * rectTimeClosedForm M_A lamA mu q.1.1 q.2.1
    else Φ (q.1.1 + q.2.1 - 1)
  have hΦ_pred : Φ (V_B - 1) = R_B - C_B * rectTimeClosedForm M_A lamA mu 0 V_B := by
    dsimp only [Φ]
    rw [fullyStratExpectedTime_def, fullyStratServeProb_pred M_A hV.1 hlamA hmu,
      fullyStratExitTime_pred M_A hV.1 lamA mu]
    ring
  have hΦ_top : Φ T_B = 0 := by
    dsimp only [Φ]
    rw [fullyStratExpectedTime_def, fullyStratServeProb_top, fullyStratExitTime_top]
    ring
  have hU0 : U (0, 0) = R_B := by
    change (if Bstar ≤ 0 + 0 then 0
      else if 0 ≤ V_B then R_B - C_B * rectTimeClosedForm M_A lamA mu 0 0
      else Φ (0 + 0 - 1)) = R_B
    rw [ite_eq_right (by omega), ite_eq_left (Nat.zero_le V_B),
      rectTimeClosedForm_eq_uTime_add, uTimeClosedForm_zero]
    simp
  have hUnn : ∀ q, 0 ≤ U q := fun q ↦ by
    dsimp only [U]
    split_ifs with h1 h2
    · exact le_rfl
    · have hmono : rectTimeClosedForm M_A lamA mu q.1.1 q.2.1 ≤
          uTimeClosedForm M_A lamA mu M_A + (V_B : ℝ) * rectUnitTime M_A lamA mu := by
        rw [rectTimeClosedForm_eq_uTime_add, ← rectUnitTime_def]
        exact add_le_add (uTimeClosedForm_mono M_A hlamA hmu (by omega) le_rfl)
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) (rectUnitTime_pos M_A hlamA hmu).le)
      have := mul_le_mul_of_nonneg_left (hmono.trans hV.2.1) hC_B.le
      rw [mul_div_cancel₀ _ hC_B.ne'] at this; linarith
    · exact fullyStratExpectedTime_payoff_nonneg hC_B hlamA hmu hRegime2 (by omega)
        (by rw [fullyStratT_def]; omega)
  refine ⟨hU0, hUnn, fun q ⟨hqS, hq0⟩ ↦ ?_⟩
  have hq2 : 1 ≤ q.2.1 := (mem_rectValidSet_iff.mp hqS).resolve_left hq0
  by_cases hqB : q.1.1 + q.2.1 < Bstar
  · have hstep : ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * U y -
        C_B / (lamA + mu) = U q := by
      by_cases hqj : q.2.1 ≤ V_B
      · have hW : ∀ z : Fin (M_A + 1) × Fin (Hmax + 1),
            (0 < κ q {z} → z.2.1 ≤ V_B ∧ z.1.1 + z.2.1 < Bstar) := fun z hz ↦ by
          have hz_lt : z.1.1 < M_A + 1 := z.1.2
          rw [rectangleWalkKernel_apply] at hz
          rcases eq_or_ne q.1.1 0 with hq1 | hq1
          · rw [ite_eq_left hq1, ite_eq_right (by omega : q.2.1 ≠ 0)] at hz
            let u : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨min 1 M_A, by omega⟩, q.2)
            let v : Fin (M_A + 1) × Fin (Hmax + 1) := (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
            by_cases hzu : z = u
            · rw [hzu]; dsimp [u]; omega
            · by_cases hzv : z = v
              · rw [hzv]; dsimp [v]; omega
              · rw [bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete
                  (by intro h; exact hzu h.symm) (by intro h; exact hzv h.symm)] at hz
                exact absurd hz (lt_irrefl 0)
          · rw [ite_eq_right hq1] at hz
            let u : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨min (q.1.1 + 1) M_A, by omega⟩, q.2)
            let v : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)
            by_cases hzu : z = u
            · rw [hzu]; dsimp [u]; omega
            · by_cases hzv : z = v
              · rw [hzv]; dsimp [v]; omega
              · rw [bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete
                  (by intro h; exact hzu h.symm) (by intro h; exact hzv h.symm)] at hz
                exact absurd hz (lt_irrefl 0)
        let W : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ := fun z ↦
          R_B - C_B * rectTimeClosedForm M_A lamA mu z.1.1 z.2.1
        have hsum_eq : ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * U y =
            ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * W y :=
          Finset.sum_congr rfl fun z _ ↦ by
            rcases eq_or_ne (κ q {z}) 0 with hz0 | hz0
            · rw [hz0, ENNReal.toReal_zero, zero_mul, zero_mul]
            · obtain ⟨hz1, hz2⟩ := hW z (pos_iff_ne_zero.mpr hz0)
              dsimp only [U, W]; rw [ite_eq_right (by omega), ite_eq_left hz1]
        have hUq : U q = W q := by
          dsimp only [U, W]; rw [ite_eq_right (by omega), ite_eq_left hqj]
        rw [hsum_eq, hUq]
        exact rectTimeClosedForm_payoff_poiss R_B C_B hlamA hmu hq0
      · have hMA : 1 ≤ M_A := by omega
        have hq1_lt : q.1.1 < M_A := by omega
        set n := q.1.1 + q.2.1 - 1
        have hn0 : 0 < n := by omega
        have hn1 : V_B ≤ n := by omega
        have hn2 : n < T_B := by omega
        have hUq : U q = Φ n := by
          dsimp only [U]; rw [ite_eq_right (by omega), ite_eq_right hqj]
        have hstep_Φ :
            ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * U y =
              (p : ℝ) * Φ (n + 1) + (1 - (p : ℝ)) * Φ (n - 1) := by
          rw [sum_rectWalk_valid p U hqS hq0]
          have hright : U (⟨min (q.1.1 + 1) M_A, by omega⟩, q.2) = Φ (n + 1) := by
            dsimp only [U]; split_ifs
            · rw [show n + 1 = T_B by dsimp [n]; omega, hΦ_top]
            · congr 1; dsimp [n]; omega
          have hleft : (if q.1.1 = 0 then U (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
              else U (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)) = Φ (n - 1) := by
            dsimp only [U]; split_ifs
            all_goals try (exfalso; dsimp at *; omega)
            · change R_B - C_B * rectTimeClosedForm M_A lamA mu 0 (q.2.1 - 1) = Φ (n - 1)
              rw [show q.2.1 - 1 = V_B by dsimp at *; omega,
                show n - 1 = V_B - 1 by dsimp [n] at *; omega, hΦ_pred]
            · congr 1; dsimp [n] at *; omega
            · congr 1; dsimp [n] at *; omega
          rw [hright, hleft]
        rw [hstep_Φ, hUq]
        have hP := fullyStratServeProb_poiss M_A V_B hlamA hmu hn0 hn2
        have hE := fullyStratExitTime_poiss M_A V_B hV.1 hlamA hmu hn1 hn2
        dsimp only [Φ] at hP hE ⊢
        simp only [fullyStratExpectedTime_def] at *
        linear_combination (R_B - C_B * rectTimeClosedForm M_A lamA mu 0 V_B) * hP - C_B * hE
    exact ⟨hstep.le, fun _ ↦ hstep, fun h ↦ absurd h (not_le_of_gt hqB)⟩
  · have hq_ge : Bstar ≤ q.1.1 + q.2.1 := not_lt.mp hqB
    have hUq : U q = 0 := by dsimp only [U]; rw [ite_eq_left hq_ge]
    have hsum_val := sum_rectWalk_valid p U hqS hq0
    have hright : U (⟨min (q.1.1 + 1) M_A, by omega⟩, q.2) = 0 := by
      dsimp only [U]; rw [ite_eq_left (by omega)]
    rw [hright, mul_zero, zero_add] at hsum_val
    have hstrict : (1 - (p : ℝ)) * (if q.1.1 = 0 then U (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
        else U (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)) - C_B / (lamA + mu) < 0 := by
      rcases eq_or_lt_of_le hq_ge with hq_eq | hq_gt
      · by_cases hMA0 : M_A = 0
        · have hq1 : q.1.1 = 0 := by omega
          have hU_left : (if q.1.1 = 0 then U (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
              else U (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)) =
              R_B - C_B * ((V_B : ℝ) * rectUnitTime 0 lamA mu) := by
            dsimp only [U]; split_ifs
            all_goals try (exfalso; dsimp at *; omega)
            change R_B - C_B * rectTimeClosedForm M_A lamA mu 0 (q.2.1 - 1) = _
            rw [show q.2.1 - 1 = V_B by dsimp at *; omega, rectTimeClosedForm_zero_eq, hMA0]
          rw [hU_left, one_sub_priorityStepProb_coe]
          have h1 := mu_mul_semiStratServeProb_mul_rectUnitTime 0 hlamA hmu
          have hP0 : semiStratServeProb lamA mu 0 = 1 := by
            rw [semiStratServeProb_eq_inv_sum hmu.ne' 0]; simp
          rw [hP0, mul_one] at h1
          have hV_eq0 : V_B = fullyStratV 0 R_B C_B lamA mu := by dsimp [V_B]; rw [hMA0]
          have hlt0 : R_B / C_B < ((V_B : ℝ) + 1) * rectUnitTime 0 lamA mu := by
            have hlt := hV.2.2
            simp_rw [hMA0] at hlt
            simpa [uTimeClosedForm_zero, ← hV_eq0] using hlt
          have hneg : R_B - C_B * (((V_B : ℝ) + 1) * rectUnitTime 0 lamA mu) < 0 := by
            have := mul_lt_mul_of_pos_left hlt0 hC_B
            rw [mul_div_cancel₀ _ hC_B.ne'] at this; linarith
          have hsum_pos : 0 < lamA + mu := add_pos hlamA hmu
          rw [show mu / (lamA + mu) * (R_B - C_B * ((V_B : ℝ) * rectUnitTime 0 lamA mu)) -
              C_B / (lamA + mu) =
              (mu * (R_B - C_B * ((V_B : ℝ) * rectUnitTime 0 lamA mu)) - C_B) / (lamA + mu) by ring]
          refine div_neg_of_neg_of_pos ?_ hsum_pos
          linear_combination mu * hneg + C_B * h1
        · have hMA : 1 ≤ M_A := Nat.pos_of_ne_zero hMA0
          have hU_left : (if q.1.1 = 0 then U (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
              else U (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)) = Φ (T_B - 1) := by
            dsimp only [U]; split_ifs
            all_goals try (exfalso; dsimp at *; omega)
            all_goals (congr 1; omega)
          rw [hU_left, one_sub_priorityStepProb_coe]
          obtain ⟨hP, hE⟩ := fullyStratServeProb_top_pred_eq M_A V_B hMA hlamA hmu
          have h1 := mu_mul_semiStratServeProb_mul_rectUnitTime M_A hlamA hmu
          have hlt := hV.2.2
          have hneg : R_B - C_B * (uTimeClosedForm M_A lamA mu M_A +
              ((V_B : ℝ) + 1) * rectUnitTime M_A lamA mu) < 0 := by
            have := mul_lt_mul_of_pos_left hlt hC_B
            rw [mul_div_cancel₀ _ hC_B.ne'] at this; linarith
          have hΦ_eq : Φ (T_B - 1) = semiStratServeProb lamA mu M_A * (R_B - C_B *
              (uTimeClosedForm M_A lamA mu M_A + (V_B : ℝ) * rectUnitTime M_A lamA mu)) := by
            dsimp only [Φ, T_B]
            rw [fullyStratExpectedTime_def, hP, hE, rectTimeClosedForm_zero_eq]; ring
          rw [hΦ_eq]
          have hsum_pos : 0 < lamA + mu := add_pos hlamA hmu
          have hP_pos := semiStratServeProb_pos hlamA hmu M_A
          rw [show mu / (lamA + mu) * (semiStratServeProb lamA mu M_A * (R_B - C_B *
                (uTimeClosedForm M_A lamA mu M_A + (V_B : ℝ) * rectUnitTime M_A lamA mu))) -
              C_B / (lamA + mu) =
              (mu * semiStratServeProb lamA mu M_A * (R_B - C_B *
                (uTimeClosedForm M_A lamA mu M_A + (V_B : ℝ) * rectUnitTime M_A lamA mu)) -
                C_B) / (lamA + mu) by ring]
          refine div_neg_of_neg_of_pos ?_ hsum_pos
          have hmul_neg : mu * semiStratServeProb lamA mu M_A * (R_B - C_B *
              (uTimeClosedForm M_A lamA mu M_A + ((V_B : ℝ) + 1) * rectUnitTime M_A lamA mu)) < 0 :=
            mul_neg_of_pos_of_neg (mul_pos hmu hP_pos) hneg
          have hC1 :
              C_B * (mu * semiStratServeProb lamA mu M_A * rectUnitTime M_A lamA mu - 1) = 0 := by
            rw [h1, sub_self, mul_zero]
          linarith [show mu * semiStratServeProb lamA mu M_A * (R_B - C_B *
              (uTimeClosedForm M_A lamA mu M_A + (V_B : ℝ) * rectUnitTime M_A lamA mu)) - C_B =
              mu * semiStratServeProb lamA mu M_A * (R_B - C_B *
                (uTimeClosedForm M_A lamA mu M_A + ((V_B : ℝ) + 1) * rectUnitTime M_A lamA mu)) +
                C_B * (mu * semiStratServeProb lamA mu M_A * rectUnitTime M_A lamA mu - 1) by ring]
      · have hU_left : (if q.1.1 = 0 then U (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
            else U (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)) = 0 := by
          dsimp only [U]; split_ifs
          all_goals try (exfalso; dsimp at *; omega)
          all_goals rfl
        rw [hU_left, mul_zero, zero_sub]
        exact neg_neg_of_pos (div_pos hC_B (add_pos hlamA hmu))
    have hlt_U : ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * U y -
        C_B / (lamA + mu) < U q := by rw [hsum_val, hUq]; exact hstrict
    exact ⟨hlt_U.le, fun h ↦ absurd h (not_lt_of_ge hq_ge), fun _ ↦ hlt_U⟩

/-- **2D rectangular walk identification for Regime 2.** At the Regime 2 equilibrium barrier
`B^* = T_B + 1 = M_A + V_B + 1`, the service probability, expected sojourn time, and barrier
payoff of `rectangleWalkKernel` agree identically with the closed-form Regime 2 formulas. -/
theorem rectWalk_regime2_formulas {M_A Hmax : ℕ} {R_B C_B lamA mu : ℝ} (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu)
    (hRegime2 : fullyStratNoRenegingTime M_A lamA mu M_A 0 ≤ R_B / C_B)
    {nA nB : ℕ} (hnA : nA ≤ M_A) (hnB : nA + nB + 1 ≤ Hmax) :
    let V_B := fullyStratV M_A R_B C_B lamA mu
    let Bstar := M_A + V_B + 1
    let κ := rectangleWalkKernel M_A Hmax (priorityStepProb lamA mu hlamA hmu)
    let q₀ : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨nA, by omega⟩, ⟨nB + 1, by omega⟩)
    let E := rectExitSet M_A Hmax Bstar
    (nB < V_B →
      κ.hitBeforeProb {(0, 0)} E q₀ = 1 ∧
      (κ.meanSetHittingTime ({(0, 0)} ∪ E) q₀).toReal / (lamA + mu) =
        fullyStratNoRenegingTime M_A lamA mu nA nB ∧
      rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) Bstar =
        R_B - C_B * fullyStratNoRenegingTime M_A lamA mu nA nB) ∧
    (V_B ≤ nB → nA + nB < M_A + V_B →
      κ.hitBeforeProb {(0, 0)} E q₀ = fullyStratServeProb M_A V_B lamA mu (nA + nB) ∧
      (κ.meanSetHittingTime ({(0, 0)} ∪ E) q₀).toReal / (lamA + mu) =
        fullyStratExpectedTime M_A V_B lamA mu (nA + nB) ∧
      rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) Bstar =
        R_B * fullyStratServeProb M_A V_B lamA mu (nA + nB) -
          C_B * fullyStratExpectedTime M_A V_B lamA mu (nA + nB)) := by
  dsimp only
  set V_B := fullyStratV M_A R_B C_B lamA mu
  set Bstar := M_A + V_B + 1
  set p := priorityStepProb lamA mu hlamA hmu
  set κ := rectangleWalkKernel M_A Hmax p
  let q₀ : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨nA, by omega⟩, ⟨nB + 1, by omega⟩)
  have hq₀S : q₀ ∈ rectValidSet M_A Hmax :=
    mem_rectValidSet_iff.mpr (Or.inr (by dsimp [q₀]; omega))
  have hpay : ∀ (R C : ℝ) (W : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ),
      W (0, 0) = R →
      (∀ q ∈ rectValidSet M_A Hmax ∩ rectExitSet M_A Hmax Bstar, W q = 0) →
      (∀ q ∈ rectValidSet M_A Hmax \ ({(0, 0)} ∪ rectExitSet M_A Hmax Bstar),
        ∑ y : Fin (M_A + 1) × Fin (Hmax + 1), (κ q {y}).toReal * W y - C / (lamA + mu) = W q) →
      rectWalkBarrierPayoff M_A Hmax R C lamA mu nA (nB + 1) Bstar = W q₀ :=
    fun R C W h0 hE hH ↦
      rect_bellman_eq_of_harmonic hlamA hmu (by omega : 1 ≤ Bstar) h0 hE hH hq₀S
  have hdata := regime2_U_data (Hmax := Hmax) hC_B hlamA hmu hRegime2
  set Φ := fun n ↦
    R_B * fullyStratServeProb M_A V_B lamA mu n - C_B * fullyStratExpectedTime M_A V_B lamA mu n
  let U : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ := fun q ↦
    if Bstar ≤ q.1.1 + q.2.1 then 0
    else if q.2.1 ≤ V_B then R_B - C_B * rectTimeClosedForm M_A lamA mu q.1.1 q.2.1
    else Φ (q.1.1 + q.2.1 - 1)
  have hU_eq : rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) Bstar = U q₀ :=
    hpay R_B C_B U hdata.1
      (fun q ⟨_, hqE⟩ ↦ by dsimp only [U]; exact ite_eq_left (mem_rectExitSet_iff.mp hqE))
      (fun q ⟨hqS, hqT⟩ ↦ (hdata.2.2 q ⟨hqS, fun h ↦ hqT (Or.inl h)⟩).2.1
        (by by_contra! hle; exact hqT (Or.inr (mem_rectExitSet_iff.mpr hle))))
  let P_fn : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ := fun q ↦
    if Bstar ≤ q.1.1 + q.2.1 then 0
    else if q.2.1 ≤ V_B then 1
    else fullyStratServeProb M_A V_B lamA mu (q.1.1 + q.2.1 - 1)
  let E_fn : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ := fun q ↦
    if Bstar ≤ q.1.1 + q.2.1 then 0
    else if q.2.1 ≤ V_B then rectTimeClosedForm M_A lamA mu q.1.1 q.2.1
    else fullyStratExpectedTime M_A V_B lamA mu (q.1.1 + q.2.1 - 1)
  have hV := fullyStratV_spec hlamA hmu hRegime2
  have hP_eq : κ.hitBeforeProb {(0, 0)} (rectExitSet M_A Hmax Bstar) q₀ = P_fn q₀ := by
    have h1 := hpay 1 0 P_fn
      (by
        change (if Bstar ≤ 0 + 0 then 0 else if 0 ≤ V_B then 1
          else fullyStratServeProb M_A V_B lamA mu (0 + 0 - 1)) = 1
        rw [ite_eq_right (by omega), ite_eq_left (Nat.zero_le V_B)])
      (fun q ⟨_, hqE⟩ ↦ by dsimp only [P_fn]; exact ite_eq_left (mem_rectExitSet_iff.mp hqE))
      (fun q ⟨hqS, hqT⟩ ↦ by
        have hq2 : 1 ≤ q.2.1 := (mem_rectValidSet_iff.mp hqS).resolve_left (fun h ↦ hqT (Or.inl h))
        have hqB : q.1.1 + q.2.1 < Bstar := by
          by_contra! hle; exact hqT (Or.inr (mem_rectExitSet_iff.mpr hle))
        rw [zero_div, sub_zero, sum_rectWalk_valid p P_fn hqS (fun h ↦ hqT (Or.inl h))]
        by_cases hqj : q.2.1 ≤ V_B
        · have hPr : P_fn (⟨min (q.1.1 + 1) M_A, by omega⟩, q.2) = 1 := by
            dsimp only [P_fn]; split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
          have hPl : (if q.1.1 = 0 then P_fn (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
              else P_fn (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)) = 1 := by
            dsimp only [P_fn]; split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
          have hPq : P_fn q = 1 := by
            dsimp only [P_fn]; rw [ite_eq_right (by omega), ite_eq_left hqj]
          rw [hPr, hPl, hPq]; ring
        · set n := q.1.1 + q.2.1 - 1
          have hn0 : 0 < n := by omega
          have hPr : P_fn (⟨min (q.1.1 + 1) M_A, by omega⟩, q.2) =
              fullyStratServeProb M_A V_B lamA mu (n + 1) := by
            dsimp only [P_fn]; split_ifs
            · rw [show n + 1 = M_A + V_B by dsimp [n]; omega, fullyStratServeProb_top]
            · congr 1; dsimp [n]; omega
          have hPl : (if q.1.1 = 0 then P_fn (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
              else P_fn (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)) =
              fullyStratServeProb M_A V_B lamA mu (n - 1) := by
            dsimp only [P_fn]; split_ifs
            all_goals try (exfalso; dsimp at *; omega)
            · rw [show n - 1 = V_B - 1 by dsimp [n] at *; omega,
                fullyStratServeProb_pred M_A hV.1 hlamA hmu]
            · congr 1; dsimp [n] at *; omega
            · congr 1; dsimp [n] at *; omega
          have hPq : P_fn q = fullyStratServeProb M_A V_B lamA mu n := by
            dsimp only [P_fn]; rw [ite_eq_right (by omega), ite_eq_right hqj]
          rw [hPr, hPl, hPq]
          exact fullyStratServeProb_poiss M_A V_B hlamA hmu hn0 (by omega))
    rw [rectWalkBarrierPayoff_of_pos 1 0 hlamA hmu (by omega) (by omega) Bstar] at h1
    simp only [one_mul, zero_mul, sub_zero] at h1
    exact h1
  have hE_eq : (κ.meanSetHittingTime ({(0, 0)} ∪ rectExitSet M_A Hmax Bstar) q₀).toReal /
      (lamA + mu) = E_fn q₀ := by
    have h1 := hpay 0 (-1) E_fn
      (by
        change (if Bstar ≤ 0 + 0 then 0 else if 0 ≤ V_B then rectTimeClosedForm M_A lamA mu 0 0
          else fullyStratExpectedTime M_A V_B lamA mu (0 + 0 - 1)) = 0
        rw [ite_eq_right (by omega), ite_eq_left (Nat.zero_le V_B),
          rectTimeClosedForm_eq_uTime_add, uTimeClosedForm_zero]
        simp)
      (fun q ⟨_, hqE⟩ ↦ by dsimp only [E_fn]; exact ite_eq_left (mem_rectExitSet_iff.mp hqE))
      (fun q ⟨hqS, hqT⟩ ↦ by
        have hq2 : 1 ≤ q.2.1 := (mem_rectValidSet_iff.mp hqS).resolve_left (fun h ↦ hqT (Or.inl h))
        have hqB : q.1.1 + q.2.1 < Bstar := by
          by_contra! hle; exact hqT (Or.inr (mem_rectExitSet_iff.mpr hle))
        rw [neg_div, sub_neg_eq_add]
        by_cases hqj : q.2.1 ≤ V_B
        · have hpoiss := rectTimeClosedForm_payoff_poiss 0 (-1) hlamA hmu (fun h ↦ hqT (Or.inl h))
          dsimp only at hpoiss
          simp only [zero_sub, neg_one_mul, neg_neg] at hpoiss
          rw [sum_rectWalk_valid p E_fn hqS (fun h ↦ hqT (Or.inl h))]
          have hEr : E_fn (⟨min (q.1.1 + 1) M_A, by omega⟩, q.2) =
              rectTimeClosedForm M_A lamA mu (min (q.1.1 + 1) M_A) q.2.1 := by
            dsimp only [E_fn]; split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
          have hEl : (if q.1.1 = 0 then E_fn (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
              else E_fn (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)) =
              if q.1.1 = 0 then rectTimeClosedForm M_A lamA mu 0 (q.2.1 - 1)
              else rectTimeClosedForm M_A lamA mu (q.1.1 - 1) q.2.1 := by
            dsimp only [E_fn]; split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
          have hEq : E_fn q = rectTimeClosedForm M_A lamA mu q.1.1 q.2.1 := by
            dsimp only [E_fn]; rw [ite_eq_right (by omega), ite_eq_left hqj]
          rw [hEr, hEl, hEq]
          rw [sum_rectWalk_valid p (fun z ↦ rectTimeClosedForm M_A lamA mu z.1.1 z.2.1) hqS
            (fun h ↦ hqT (Or.inl h)), Fin.val_zero] at hpoiss
          dsimp only at hpoiss
          rw [neg_div, sub_neg_eq_add] at hpoiss
          exact hpoiss
        · set n := q.1.1 + q.2.1 - 1
          have hn0 : 0 < n := by omega
          rw [sum_rectWalk_valid p E_fn hqS (fun h ↦ hqT (Or.inl h))]
          have hEr : E_fn (⟨min (q.1.1 + 1) M_A, by omega⟩, q.2) =
              fullyStratExpectedTime M_A V_B lamA mu (n + 1) := by
            dsimp only [E_fn]; split_ifs
            · rw [show n + 1 = M_A + V_B by dsimp [n]; omega, fullyStratExpectedTime_def,
                fullyStratExitTime_top, fullyStratServeProb_top, zero_mul, add_zero]
            · congr 1; dsimp [n]; omega
          have hEl : (if q.1.1 = 0 then E_fn (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
              else E_fn (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)) =
              fullyStratExpectedTime M_A V_B lamA mu (n - 1) := by
            dsimp only [E_fn]; split_ifs
            all_goals try (exfalso; dsimp at *; omega)
            · change rectTimeClosedForm M_A lamA mu 0 (q.2.1 - 1) =
                fullyStratExpectedTime M_A V_B lamA mu (n - 1)
              rw [show q.2.1 - 1 = V_B by dsimp at *; omega,
                show n - 1 = V_B - 1 by dsimp [n] at *; omega, fullyStratExpectedTime_def,
                fullyStratExitTime_pred M_A hV.1 lamA mu,
                fullyStratServeProb_pred M_A hV.1 hlamA hmu, zero_add, one_mul]
            · congr 1; dsimp [n] at *; omega
            · congr 1; dsimp [n] at *; omega
          have hEq : E_fn q = fullyStratExpectedTime M_A V_B lamA mu n := by
            dsimp only [E_fn]; rw [ite_eq_right (by omega), ite_eq_right hqj]
          rw [hEr, hEl, hEq]
          have hP := fullyStratServeProb_poiss M_A V_B hlamA hmu hn0 (by omega : n < M_A + V_B)
          have hE := fullyStratExitTime_poiss M_A V_B hV.1 hlamA hmu (by omega : V_B ≤ n) (by omega)
          simp only [fullyStratExpectedTime_def] at *
          linear_combination hE + rectTimeClosedForm M_A lamA mu 0 V_B * hP)
    rw [rectWalkBarrierPayoff_of_pos 0 (-1) hlamA hmu (by omega) (by omega) Bstar] at h1
    dsimp only at h1
    simp only [zero_mul, zero_sub, neg_mul, neg_neg, one_mul] at h1
    exact h1
  refine ⟨fun hlt ↦ ?_, fun hge hsum ↦ ?_⟩
  · have hP1 : P_fn q₀ = 1 := by
      dsimp only [P_fn, q₀]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have hE1 : E_fn q₀ = fullyStratNoRenegingTime M_A lamA mu nA nB := by
      dsimp only [E_fn, q₀]; rw [fullyStratNoRenegingTime_def, ite_eq_right (by omega),
        ite_eq_left (by omega)]
    have hU1 : U q₀ = R_B - C_B * fullyStratNoRenegingTime M_A lamA mu nA nB := by
      dsimp only [U, q₀]; rw [fullyStratNoRenegingTime_def, ite_eq_right (by omega),
        ite_eq_left (by omega)]
    exact ⟨hP_eq.trans hP1, hE_eq.trans hE1, hU_eq.trans hU1⟩
  · have hP2 : P_fn q₀ = fullyStratServeProb M_A V_B lamA mu (nA + nB) := by
      dsimp only [P_fn, q₀]
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show nA + (nB + 1) - 1 = nA + nB by omega]
    have hE2 : E_fn q₀ = fullyStratExpectedTime M_A V_B lamA mu (nA + nB) := by
      dsimp only [E_fn, q₀]
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show nA + (nB + 1) - 1 = nA + nB by omega]
    have hU2 : U q₀ = R_B * fullyStratServeProb M_A V_B lamA mu (nA + nB) -
        C_B * fullyStratExpectedTime M_A V_B lamA mu (nA + nB) := by
      dsimp only [U, q₀, Φ]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 2
    exact ⟨hP_eq.trans hP2, hE_eq.trans hE2, hU_eq.trans hU2⟩

/-- **Regime 2 global 2D Bellman optimality (`\label{theo:OptThresholdB-customers}`).** Under
`0 < C_B`, `0 < λ_A, μ`, and `E(M_A, 0) ≤ R_B / C_B` (including `M_A = 0`), let
`T_B = fullyStratT M_A R_B C_B lamA mu = M_A + fullyStratV M_A R_B C_B lamA mu` and
`B^* = T_B + 1`. For any state `(n_A, n_B)` with `n_A ≤ M_A` and `n_A + n_B + 1 ≤ Hmax`:
- if `n_A + n_B < T_B`, then `B^*` yields nonnegative payoff and maximizes
  `rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu n_A (n_B + 1) B` over ALL barriers
  `n_A + n_B + 1 ≤ B`;
- if `T_B ≤ n_A + n_B`, then every barrier `n_A + n_B + 1 ≤ B` yields payoff `≤ 0` (and strictly
  `< 0` whenever `n_A + n_B + 1 < B`). -/
theorem theoOptThresholdB_optimal {M_A Hmax : ℕ} {R_B C_B lamA mu : ℝ} (hC_B : 0 < C_B)
    (hlamA : 0 < lamA) (hmu : 0 < mu)
    (hRegime2 : fullyStratNoRenegingTime M_A lamA mu M_A 0 ≤ R_B / C_B)
    {nA nB : ℕ} (hnA : nA ≤ M_A) (hnB : nA + nB + 1 ≤ Hmax) :
    let T_B := fullyStratT M_A R_B C_B lamA mu
    let Bstar := T_B + 1
    1 ≤ fullyStratV M_A R_B C_B lamA mu ∧
      (nA + nB < T_B →
        0 ≤ rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) Bstar ∧
          ∀ B : ℕ, nA + nB + 1 ≤ B →
            rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) B ≤
              rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) Bstar) ∧
      (T_B ≤ nA + nB →
        (∀ B : ℕ, nA + nB + 1 ≤ B →
          rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) B ≤ 0) ∧
        (∀ B : ℕ, nA + nB + 1 < B →
          rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) B < 0)) := by
  dsimp only
  set V_B := fullyStratV M_A R_B C_B lamA mu
  set T_B := fullyStratT M_A R_B C_B lamA mu
  set Bstar := T_B + 1
  have hV := fullyStratV_spec hlamA hmu hRegime2
  have hT_eq : T_B = M_A + V_B := fullyStratT_def M_A R_B C_B lamA mu
  have hBstar_eq : Bstar = M_A + V_B + 1 := by omega
  have hdata := regime2_U_data (Hmax := Hmax) hC_B hlamA hmu hRegime2
  set Φ := fun n ↦
    R_B * fullyStratServeProb M_A V_B lamA mu n - C_B * fullyStratExpectedTime M_A V_B lamA mu n
  let U : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ := fun q ↦
    if M_A + V_B + 1 ≤ q.1.1 + q.2.1 then 0
    else if q.2.1 ≤ V_B then R_B - C_B * rectTimeClosedForm M_A lamA mu q.1.1 q.2.1
    else Φ (q.1.1 + q.2.1 - 1)
  let q₀ : Fin (M_A + 1) × Fin (Hmax + 1) := (⟨nA, by omega⟩, ⟨nB + 1, by omega⟩)
  have hq₀S : q₀ ∈ rectValidSet M_A Hmax :=
    mem_rectValidSet_iff.mpr (Or.inr (by dsimp [q₀]; omega))
  have hU_eq : rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) Bstar = U q₀ := by
    rw [hBstar_eq]
    exact rect_bellman_eq_of_harmonic hlamA hmu (by omega : 1 ≤ M_A + V_B + 1) hdata.1
      (fun q ⟨_, hqE⟩ ↦ by dsimp only [U]; exact ite_eq_left (mem_rectExitSet_iff.mp hqE))
      (fun q ⟨hqS, hqT⟩ ↦ (hdata.2.2 q ⟨hqS, fun h ↦ hqT (Or.inl h)⟩).2.1
        (by by_contra! hle; exact hqT (Or.inr (mem_rectExitSet_iff.mpr hle))))
      hq₀S
  have hU_le_B : ∀ B : ℕ, nA + nB + 1 ≤ B →
      rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) B ≤ U q₀ := fun B hB ↦
    rect_bellman_upper_bound hlamA hmu (by omega : 1 ≤ B) hdata.1.symm.le
      (fun q _ ↦ hdata.2.1 q)
      (fun q ⟨hqS, hqT⟩ ↦ (hdata.2.2 q ⟨hqS, fun h ↦ hqT (Or.inl h)⟩).1)
      hq₀S
  refine ⟨hV.1, fun hlt ↦ ?_, fun hge ↦ ⟨fun B hB ↦ ?_, fun B hB ↦ ?_⟩⟩
  · rw [hU_eq]; exact ⟨hdata.2.1 q₀, fun B hB ↦ hU_le_B B hB⟩
  · have hUq0 : U q₀ = 0 := by dsimp only [U, q₀]; exact ite_eq_left (by omega)
    exact (hU_le_B B hB).trans hUq0.le
  · have hq₀T :
        q₀ ∉ ({(0, 0)} : Set (Fin (M_A + 1) × Fin (Hmax + 1))) ∪ rectExitSet M_A Hmax B := by
      simp only [Set.mem_union, Set.mem_singleton_iff, mem_rectExitSet_iff, q₀]
      rintro (h0 | hE)
      · have hv := congrArg (fun z : Fin (M_A + 1) × Fin (Hmax + 1) ↦ z.2.1) h0; simp at hv
      · omega
    exact rect_bellman_strict_neg hlamA hmu (by omega : 1 ≤ B) hdata.1.symm.le
      (fun q _ ↦ hdata.2.1 q)
      (fun q ⟨hqS, hqT'⟩ ↦ (hdata.2.2 q ⟨hqS, fun h ↦ hqT' (Or.inl h)⟩).1)
      hq₀S hq₀T (by dsimp only [U, q₀]; exact ite_eq_left (by omega))
      ((hdata.2.2 q₀ ⟨hq₀S, fun h ↦ hq₀T (Or.inl h)⟩).2.2 (by dsimp [q₀]; omega))

end Regime2

/-! ### 5. Observable Sufficient Statistics (`\label{re:observanle-n}`) and Regime Witnesses -/

section SufficientStatisticsAndWitnesses

/-- **Observable sufficient statistics (`\label{re:observanle-n}`).** In equilibrium:
- `A`-customers base their balking decision solely on `n_A` (`n_A < M_A`, invariant across `n_B`);
- `B`-customers in Regime 1 base continuation on `n_A + n_B ≤ M_1`, and both their decision and
  optimal payoff at barrier `M_1 + 2` agree across any two states with the same total occupancy;
- `B`-customers in Regime 2 base continuation solely on `n_A + n_B < T_B`, and in the reneging
  region `V_B ≤ n_B` their optimal payoff at barrier `T_B + 1` depends only on `n_A + n_B`. -/
theorem fullyStrat_observable_sufficient_stats {R_A C_A R_B C_B lamA mu : ℝ}
    (hC_B : 0 < C_B) (hlamA : 0 < lamA) (hmu : 0 < mu) (Hmax : ℕ) :
    let M_A := naorEquilibriumThreshold R_A mu C_A
    (∀ nA nB₁ nB₂ : ℕ, (nA < M_A ↔ nA < M_A) ∧ (nB₁ = nB₂ → True)) ∧
      (C_B ≤ R_B * mu → R_B / C_B < fullyStratNoRenegingTime M_A lamA mu M_A 0 →
        ∀ nA₁ nB₁ nA₂ nB₂ : ℕ,
          nA₁ ≤ M_A → nA₂ ≤ M_A → nA₁ + nB₁ + 1 ≤ Hmax → nA₂ + nB₂ + 1 ≤ Hmax →
          nA₁ + nB₁ = nA₂ + nB₂ →
          (nA₁ + nB₁ ≤ fullyStratThreshold1 R_B C_B lamA mu ↔
            nA₂ + nB₂ ≤ fullyStratThreshold1 R_B C_B lamA mu) ∧
          (nA₁ + nB₁ ≤ fullyStratThreshold1 R_B C_B lamA mu →
            rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA₁ (nB₁ + 1)
                (fullyStratThreshold1 R_B C_B lamA mu + 2) =
              rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA₂ (nB₂ + 1)
                (fullyStratThreshold1 R_B C_B lamA mu + 2))) ∧
      (fullyStratNoRenegingTime M_A lamA mu M_A 0 ≤ R_B / C_B →
        ∀ nA₁ nB₁ nA₂ nB₂ : ℕ,
          nA₁ ≤ M_A → nA₂ ≤ M_A → nA₁ + nB₁ + 1 ≤ Hmax → nA₂ + nB₂ + 1 ≤ Hmax →
          nA₁ + nB₁ = nA₂ + nB₂ →
          (nA₁ + nB₁ < fullyStratT M_A R_B C_B lamA mu ↔
            nA₂ + nB₂ < fullyStratT M_A R_B C_B lamA mu) ∧
          (fullyStratV M_A R_B C_B lamA mu ≤ nB₁ →
            fullyStratV M_A R_B C_B lamA mu ≤ nB₂ →
            nA₁ + nB₁ < fullyStratT M_A R_B C_B lamA mu →
            rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA₁ (nB₁ + 1)
                (fullyStratT M_A R_B C_B lamA mu + 1) =
              rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA₂ (nB₂ + 1)
                (fullyStratT M_A R_B C_B lamA mu + 1))) := by
  dsimp only
  set M_A := naorEquilibriumThreshold R_A mu C_A
  refine ⟨fun _ _ _ ↦ ⟨Iff.rfl, fun _ ↦ trivial⟩, ?_, ?_⟩
  · intro hRC hReg1 nA₁ nB₁ nA₂ nB₂ hnA₁ hnA₂ hH₁ hH₂ hsum
    refine ⟨by omega, fun _ ↦ ?_⟩
    set Bstar := fullyStratThreshold1 R_B C_B lamA mu + 2
    have hlt := theoThresholdFS1_lt_naor hC_B hRC hlamA hmu hReg1
    set p := priorityStepProb lamA mu hlamA hmu
    set Meq := semiStratEquilibriumThreshold R_B C_B lamA mu
    have hB_eq : Bstar = Meq + 1 := by omega
    have hB_le : Bstar ≤ M_A + 1 := by omega
    let U : Fin (M_A + 1) × Fin (Hmax + 1) → ℝ := fun q ↦
      if Bstar ≤ q.1.1 + q.2.1 then 0
      else semiStratBarrierPayoff R_B C_B lamA mu (q.1.1 + q.2.1) Bstar
    have hU_val : ∀ (nA nB : ℕ) (hnA : nA ≤ M_A) (hH : nA + nB + 1 ≤ Hmax),
        rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1) Bstar =
          U (⟨nA, by omega⟩, ⟨nB + 1, by omega⟩) := fun nA nB hnA hH ↦ by
      refine rect_bellman_eq_of_harmonic (M_A := M_A) (Hmax := Hmax)
        (q₀ := (⟨nA, by omega⟩, ⟨nB + 1, by omega⟩)) hlamA hmu
        (by omega : 1 ≤ Bstar) ?_
        (fun q ⟨_, hqE⟩ ↦ by dsimp only [U]; exact ite_eq_left (mem_rectExitSet_iff.mp hqE))
        (fun q ⟨hqS, hqT⟩ ↦ ?_)
        (mem_rectValidSet_iff.mpr (Or.inr (Nat.le_add_left 1 nB)))
      · have h0_eq : semiStratBarrierPayoff R_B C_B lamA mu 0 Bstar = R_B := by
          rw [semiStratBarrierPayoff_of_pos R_B C_B hlamA hmu 0 Bstar, Nat.cast_zero,
            (integerWalk p).hitBeforeProb_of_mem_left MeasurableSet.of_discrete
              MeasurableSet.of_discrete (Set.mem_singleton 0)
              (by simp only [Set.mem_singleton_iff]; omega),
            (integerWalk p).meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete (by simp)]
          simp
        simp only [U, Fin.val_zero, zero_add, ite_eq_right (by omega : ¬ Bstar ≤ 0), h0_eq]
      · have hq0 : q ≠ (0, 0) := fun h ↦ hqT (Or.inl h)
        have hkB : q.1.1 + q.2.1 < Bstar := by
          by_contra! hle'; exact hqT (Or.inr (mem_rectExitSet_iff.mpr hle'))
        have hq2 : 1 ≤ q.2.1 := (mem_rectValidSet_iff.mp hqS).resolve_left hq0
        rw [sum_rectWalk_valid p U hqS hq0]
        have hUr : U (⟨min (q.1.1 + 1) M_A, by omega⟩, q.2) =
            (if Bstar ≤ q.1.1 + q.2.1 + 1 then 0
              else semiStratBarrierPayoff R_B C_B lamA mu (q.1.1 + q.2.1 + 1) Bstar) := by
          dsimp only [U]
          split_ifs <;> first | rfl | (exfalso; dsimp at *; omega) | (congr 1; omega)
        have hUl : (if q.1.1 = 0 then U (0, ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
            else U (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2)) =
            (if Bstar ≤ q.1.1 + q.2.1 - 1 then 0
              else semiStratBarrierPayoff R_B C_B lamA mu (q.1.1 + q.2.1 - 1) Bstar) := by
          dsimp only [U]
          rw [Fin.val_zero]
          split_ifs
          · rfl
          · exfalso; dsimp at *; omega
          · exfalso; dsimp at *; omega
          · congr 1; dsimp at *; omega
          · rfl
          · exfalso; dsimp at *; omega
          · exfalso; dsimp at *; omega
          · congr 1; dsimp at *; omega
        have hUq : U q = semiStratBarrierPayoff R_B C_B lamA mu (q.1.1 + q.2.1) Bstar := by
          dsimp only [U]; exact ite_eq_right (by omega)
        rw [hUr, hUl, hUq]
        exact (semiStratBarrierPayoff_poiss R_B C_B hlamA hmu (by omega) hkB).symm
    rw [hU_val nA₁ nB₁ hnA₁ hH₁, hU_val nA₂ nB₂ hnA₂ hH₂]
    dsimp only [U]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
  · intro hReg2 nA₁ nB₁ nA₂ nB₂ hnA₁ hnA₂ hH₁ hH₂ hsum
    refine ⟨by omega, fun hV₁ hV₂ hlt ↦ ?_⟩
    rw [fullyStratT_def] at hlt ⊢
    have hf₁ := (rectWalk_regime2_formulas hC_B hlamA hmu hReg2 hnA₁ hH₁).2 hV₁ hlt
    have hf₂ := (rectWalk_regime2_formulas hC_B hlamA hmu hReg2 hnA₂ hH₂).2 hV₂ (by omega)
    rw [hf₁.2.2, hf₂.2.2, hsum]

/-- Concrete non-degenerate parameter witness inhabiting Regime 1 (`R_A = 6, C_A = 1, R_B = 5,
C_B = 2, λ_A = 1, μ = 2`, giving `M_A = 12`, `M_1 = 2 < M_A`, and `Hmax = 15`). -/
theorem fullyStrat_regime1_witness :
    let R_A : ℝ := 6; let C_A : ℝ := 1; let R_B : ℝ := 5; let C_B : ℝ := 2
    let lamA : ℝ := 1; let mu : ℝ := 2; let Hmax : ℕ := 15
    let M_A := naorEquilibriumThreshold R_A mu C_A
    0 < R_A ∧ 0 < C_A ∧ 0 < R_B ∧ 0 < C_B ∧ 0 < lamA ∧ 0 < mu ∧
      C_B ≤ R_B * mu ∧ R_B / C_B < fullyStratNoRenegingTime M_A lamA mu M_A 0 ∧
      2 ≤ M_A ∧ fullyStratThreshold1 R_B C_B lamA mu < M_A ∧
      (∀ nA nB : ℕ, nA ≤ M_A → nA + nB + 1 ≤ Hmax →
        nA + nB ≤ fullyStratThreshold1 R_B C_B lamA mu →
        0 ≤ rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu nA (nB + 1)
          (fullyStratThreshold1 R_B C_B lamA mu + 2)) := by
  dsimp only
  have hMA : naorEquilibriumThreshold 6 2 1 = 12 := by
    rw [naorEquilibriumThreshold_def]; norm_num
  have hgam4 : gamma ((1 : ℝ) / 2) (4 : ℕ) = 49 / 8 := by
    rw [gamma_natCast_eq_sum]
    norm_num [Finset.sum_range_succ]
  have hE_gt : (5 : ℝ) / 2 <
      fullyStratNoRenegingTime (naorEquilibriumThreshold 6 2 1) 1 2
        (naorEquilibriumThreshold 6 2 1) 0 := by
    rw [hMA, fullyStratNoRenegingTime_max_zero_eq _ (by norm_num) (by norm_num)]
    have hle := (strictMonoOn_gamma (by norm_num : (0 : ℝ) < 1 / 2)).monotoneOn
      (by norm_num : (0 : ℝ) ≤ (4 : ℕ)) (Nat.cast_nonneg _)
      (by exact_mod_cast (by omega : (4 : ℕ) ≤ 12 + 1))
    push_cast at hle hgam4
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hE_gt, by omega, ?_, fun nA nB hnA hH hle ↦ ?_⟩
  · exact (theoThresholdFS1_lt_naor (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_gt).1
  · exact ((theoThresholdFS1_optimal (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hE_gt hnA hH).2.1 hle).1

/-- Concrete non-degenerate parameter witness inhabiting Regime 2 (`R_A = 3/2, C_A = 1, R_B = 10,
C_B = 1, λ_A = 1, μ = 2`, giving `M_A = 3`, `E(M_A, 0) ≤ R_B / C_B`, `1 ≤ V_B ≤ 8`, and
`T_B = M_A + V_B`). -/
theorem fullyStrat_regime2_witness :
    let R_A : ℝ := 3 / 2; let C_A : ℝ := 1; let R_B : ℝ := 10; let C_B : ℝ := 1
    let lamA : ℝ := 1; let mu : ℝ := 2; let Hmax : ℕ := 20
    let M_A := naorEquilibriumThreshold R_A mu C_A
    0 < R_A ∧ 0 < C_A ∧ 0 < R_B ∧ 0 < C_B ∧ 0 < lamA ∧ 0 < mu ∧ lamA ≠ mu ∧
      1 ≤ M_A ∧ fullyStratNoRenegingTime M_A lamA mu M_A 0 ≤ R_B / C_B ∧
      1 ≤ fullyStratV M_A R_B C_B lamA mu ∧
      fullyStratV M_A R_B C_B lamA mu < fullyStratT M_A R_B C_B lamA mu ∧
      0 ≤ rectWalkBarrierPayoff M_A Hmax R_B C_B lamA mu 1
        (fullyStratV M_A R_B C_B lamA mu + 1) (fullyStratT M_A R_B C_B lamA mu + 1) := by
  dsimp only
  have hMA : naorEquilibriumThreshold (3 / 2) 2 1 = 3 := by
    rw [naorEquilibriumThreshold_def]; norm_num
  rw [hMA]
  have hReg2 : fullyStratNoRenegingTime 3 1 2 3 0 ≤ 10 / 1 := by
    rw [fullyStratNoRenegingTime_max_zero_eq 3 (by norm_num) (by norm_num),
      gamma_eq_of_ne_one (by norm_num : (1 : ℝ) / 2 ≠ 1)]
    norm_num
  have hV : 1 ≤ fullyStratV 3 10 1 1 2 :=
    (fullyStratV_spec (by norm_num) (by norm_num) hReg2).1
  have hV_lt : fullyStratV 3 10 1 1 2 < fullyStratT 3 10 1 1 2 := by
    rw [fullyStratT_def]; omega
  have hV_le : fullyStratV 3 10 1 1 2 ≤ 8 := by
    have := (fullyStratV_spec (by norm_num) (by norm_num) hReg2).2.1
    rw [uTimeClosedForm_max_eq_gamma_div 3 (by norm_num) (by norm_num),
      gamma_eq_of_ne_one (by norm_num : (1 : ℝ) / 2 ≠ 1), Real.rpow_natCast,
      rectUnitTime_eq_piecewise 3 (by norm_num) (by norm_num), ite_eq_right (by norm_num)] at this
    norm_num at this
    have hnum : (fullyStratV 3 10 1 1 2 : ℝ) < 9 := by linarith
    have hnat : fullyStratV 3 10 1 1 2 < 9 := by exact_mod_cast hnum
    omega
  have hpay : 0 ≤ rectWalkBarrierPayoff 3 20 10 1 1 2 1 (fullyStratV 3 10 1 1 2 + 1)
      (fullyStratT 3 10 1 1 2 + 1) :=
    ((theoOptThresholdB_optimal (by norm_num) (by norm_num) (by norm_num) hReg2
      (by omega : 1 ≤ 3) (by omega : 1 + fullyStratV 3 10 1 1 2 + 1 ≤ 20)).2.1
      (by rw [fullyStratT_def]; omega)).1
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by omega, hReg2, hV, hV_lt, hpay⟩

end SufficientStatisticsAndWitnesses

end Papers.arxiv_2502_05906

end
