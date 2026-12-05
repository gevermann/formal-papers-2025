module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eléa Prat, Richard Martin Lusby, and Pierre
Pinson, "Sufficient A Priori Conditions for the Linear Relaxation of the Energy Storage Scheduling
Problem", arXiv:2508.12999 (v1), https://arxiv.org/abs/2508.12999v1. Original paper copyright
(c) 2025 Eléa Prat, Richard Martin Lusby, and Pierre Pinson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2508_12999.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Period Storage Trajectory Dynamics and Feasibility Witnesses

This module formalizes finite geometric sums, the one-period maximum-charging affine operator and
its multi-step iterates, the multi-period state-of-energy telescoping formulas, trajectory upper
bounds and strict discharge comparisons, and explicit LP-feasibility witnesses from Section 2.1 of
Eléa Prat, Richard Martin Lusby, and Pierre Pinson (`arXiv:2508.12999v1`).

## Main declarations

- **Geometric sums and affine charging iterates**:
  `Papers.arxiv_2508_12999.EnergyStorage.geomSum`,
  `Papers.arxiv_2508_12999.EnergyStorage.chargeAffineStep`,
  `Papers.arxiv_2508_12999.EnergyStorage.iterate_chargeAffineStep_eq`,
  `Papers.arxiv_2508_12999.EnergyStorage.iterate_chargeAffineStep_le_of_le_sMax`,
  `Papers.arxiv_2508_12999.EnergyStorage.iterate_chargeAffineStep_lt_of_lt_sMax`, and
  `Papers.arxiv_2508_12999.EnergyStorage.iterate_chargeAffineStep_le_of_le`.
- **Multi-period state telescoping and trajectory bounds**:
  `Papers.arxiv_2508_12999.EnergyStorage.IsLPFeasible.stateAt_eq_of_le`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsLPFeasible.state_Icc_eq`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsLPFeasible.prevState_eq`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsLPFeasible.stateAt_add_le_iterate`,
  `Papers.arxiv_2508_12999.EnergyStorage.IsLPFeasible.stateAt_add_lt_iterate_of_discharge_pos`,
  and `Papers.arxiv_2508_12999.EnergyStorage.IsLPFeasible.stateAt_add_eq_of_maxDischarge`.
- **LP feasibility witnesses**:
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isLPFeasible_of_isLeakageRecoverable` and
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isLPFeasible_of_sMin_eq_zero`.

## Source correspondence

Anchored to `sections/sections.tex` (`arXiv:2508.12999v1`),
Subsection 2.1: Equation `\eqref{eq:s_calc}` and
Assumption `\label{ass3}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_12999.EnergyStorage

/-! ### Finite geometric sums and maximum-charge affine iterates -/

/-- Finite geometric sum `∑_{t=1}^{n} r^(n - t) = ∑_{k=0}^{n-1} r^(n - 1 - k)`. -/
def geomSum (r : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, r ^ (n - 1 - k)

lemma geomSum_def (r : ℝ) (n : ℕ) :
    geomSum r n = ∑ k ∈ Finset.range n, r ^ (n - 1 - k) := by rfl

@[simp, grind =] lemma geomSum_zero (r : ℝ) : geomSum r 0 = 0 := by
  simp [geomSum]

@[simp, grind =] lemma geomSum_one (r : ℝ) : geomSum r 1 = 1 := by
  simp [geomSum]

/-- Reverse-index identity `geomSum r n = ∑ k ∈ Finset.range n, r ^ k`. -/
theorem geomSum_eq_sum_range (r : ℝ) (n : ℕ) :
    geomSum r n = ∑ k ∈ Finset.range n, r ^ k := by
  rw [geomSum]
  refine Finset.sum_bij (fun k _ ↦ n - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨n - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rfl

/-- `Fin n`-indexed representation of `geomSum r n`. -/
theorem geomSum_eq_sum_fin (r : ℝ) (n : ℕ) :
    geomSum r n = ∑ i : Fin n, r ^ (n - 1 - i.1) := by
  rw [geomSum, ← Fin.sum_univ_eq_sum_range]

/-- Forward recurrence `geomSum r (n + 1) = r * geomSum r n + 1`. -/
theorem geomSum_succ_mul (r : ℝ) (n : ℕ) :
    geomSum r (n + 1) = r * geomSum r n + 1 := by
  rw [geomSum_eq_sum_range, geomSum_eq_sum_range, Finset.sum_range_succ', pow_zero,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ']

/-- Leading-term recurrence `geomSum r (n + 1) = r ^ n + geomSum r n`. -/
theorem geomSum_succ_add (r : ℝ) (n : ℕ) :
    geomSum r (n + 1) = r ^ n + geomSum r n := by
  rw [geomSum_eq_sum_range, geomSum_eq_sum_range, Finset.sum_range_succ, add_comm]

@[simp] lemma geomSum_one_base (n : ℕ) : geomSum 1 n = (n : ℝ) := by
  simp [geomSum_eq_sum_range]

/-- Nonnegativity of `geomSum r n` for `0 ≤ r`. -/
theorem geomSum_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ geomSum r n := by
  rw [geomSum]
  exact Finset.sum_nonneg fun k _ ↦ pow_nonneg hr _

/-- Strict positivity of `geomSum r n` for `0 ≤ r` and `0 < n`. -/
theorem geomSum_pos {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) : 0 < geomSum r n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    rw [geomSum_succ_mul]
    have hm := geomSum_nonneg hr m
    linarith [mul_nonneg hr hm]

/-- Telescoping polynomial identity `(1 - r) * geomSum r n = 1 - r ^ n`. -/
theorem one_sub_mul_geomSum (r : ℝ) (n : ℕ) :
    (1 - r) * geomSum r n = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geomSum_succ_mul]
    calc
      (1 - r) * (r * geomSum r n + 1) = r * ((1 - r) * geomSum r n) + (1 - r) := by ring
      _ = r * (1 - r ^ n) + (1 - r) := by rw [ih]
      _ = 1 - r ^ (n + 1) := by ring

/-- Sum of `r ^ (τ₂ - t)` over a discrete interval `Icc τ₁ τ₂` equals `geomSum r (τ₂ - τ₁ + 1)`. -/
theorem sum_Icc_pow_eq_geomSum {T : ℕ} (r : ℝ) {τ₁ τ₂ : Fin T} (h : τ₁ ≤ τ₂) :
    (∑ t ∈ Finset.Icc τ₁ τ₂, r ^ (τ₂.1 - t.1)) = geomSum r (τ₂.1 - τ₁.1 + 1) := by
  rw [geomSum]
  refine Finset.sum_bij (fun t _ ↦ t.1 - τ₁.1) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at ht
    rw [Finset.mem_range]
    omega
  · intro a ha b hb hab
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at ha hb
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_range] at hk
    have hle : τ₁.1 ≤ τ₂.1 := h
    refine ⟨⟨τ₁.1 + k, by omega⟩, ?_, by simp⟩
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
    simp only
    omega
  · intro t ht
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at ht
    have hexp : τ₂.1 - t.1 = τ₂.1 - τ₁.1 + 1 - 1 - (t.1 - τ₁.1) := by omega
    rw [hexp]

section AffineIterates

variable {T : ℕ} (S : EnergyStorage T)

/-- Single-period maximum-charging affine step `s ↦ ρ * s + Δt * η^C * P̄^C`. -/
def chargeAffineStep (s : ℝ) : ℝ := S.rho * s + S.maxNetChargeStep

lemma chargeAffineStep_def (s : ℝ) :
    S.chargeAffineStep s = S.rho * s + S.maxNetChargeStep := by rfl

@[simp, grind =] lemma chargeAffineStep_apply (s : ℝ) :
    S.chargeAffineStep s = S.rho * s + S.dt * S.etaC * S.pCMax := by
  rw [chargeAffineStep_def, maxNetChargeStep_def]

/-- Weak monotonicity of `chargeAffineStep`. -/
theorem monotone_chargeAffineStep : Monotone S.chargeAffineStep := fun _ _ h ↦ by
  rw [chargeAffineStep_def, chargeAffineStep_def]
  linarith [mul_le_mul_of_nonneg_left h S.rho_nonneg]

/-- Strict monotonicity of `chargeAffineStep`. -/
theorem strictMono_chargeAffineStep : StrictMono S.chargeAffineStep := fun _ _ h ↦ by
  rw [chargeAffineStep_def, chargeAffineStep_def]
  linarith [mul_lt_mul_of_pos_left h S.rho_pos]

/-- Strict monotonicity of the `n`-fold iterate `chargeAffineStep^[n]`. -/
theorem strictMono_iterate_chargeAffineStep (n : ℕ) :
    StrictMono (S.chargeAffineStep^[n]) :=
  (S.strictMono_chargeAffineStep).iterate n

/-- Weak monotonicity of the `n`-fold iterate `chargeAffineStep^[n]`. -/
theorem monotone_iterate_chargeAffineStep (n : ℕ) :
    Monotone (S.chargeAffineStep^[n]) :=
  (S.monotone_chargeAffineStep).iterate n

/-- Closed form of the `n`-fold iterate of `chargeAffineStep`. -/
theorem iterate_chargeAffineStep_eq (n : ℕ) (s : ℝ) :
    S.chargeAffineStep^[n] s = S.rho ^ n * s + S.maxNetChargeStep * geomSum S.rho n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, chargeAffineStep_def, geomSum_succ_mul]
    ring

/-- Under `IsLeakageRecoverable`, `chargeAffineStep` is nondecreasing on `(-∞, S̄]`. -/
theorem le_chargeAffineStep_of_le_sMax {S : EnergyStorage T} (hrec : S.IsLeakageRecoverable)
    {s : ℝ} (hs : s ≤ S.sMax) : s ≤ S.chargeAffineStep s := by
  rw [chargeAffineStep_def]
  rw [isLeakageRecoverable_def] at hrec
  have h1 : (1 - S.rho) * s ≤ (1 - S.rho) * S.sMax :=
    mul_le_mul_of_nonneg_left hs S.one_sub_rho_nonneg
  linarith

/-- Under `IsLeakageRecoverable`, `sMin ≤ chargeAffineStep^[n] s` whenever `sMin ≤ s`. -/
theorem sMin_le_iterate_chargeAffineStep {S : EnergyStorage T} (hrec : S.IsLeakageRecoverable)
    (n : ℕ) {s : ℝ} (hs : S.sMin ≤ s) : S.sMin ≤ S.chargeAffineStep^[n] s := by
  have hsMin_step : S.sMin ≤ S.chargeAffineStep S.sMin :=
    le_chargeAffineStep_of_le_sMax hrec (le_of_lt S.sMin_lt_sMax)
  have hind : ∀ k : ℕ, S.sMin ≤ S.chargeAffineStep^[k] S.sMin := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hsMin_step.trans (S.monotone_chargeAffineStep ih)
  exact (hind n).trans (S.monotone_iterate_chargeAffineStep n hs)

/-- Under `IsLeakageRecoverable`, `chargeAffineStep s ≤ S̄` implies `s ≤ S̄`. -/
theorem le_sMax_of_chargeAffineStep_le {S : EnergyStorage T} (hrec : S.IsLeakageRecoverable)
    {s : ℝ} (hstep : S.chargeAffineStep s ≤ S.sMax) : s ≤ S.sMax := by
  have hsmax : S.sMax ≤ S.chargeAffineStep S.sMax := le_chargeAffineStep_of_le_sMax hrec le_rfl
  have hmul : S.rho * s ≤ S.rho * S.sMax := by
    rw [chargeAffineStep_def] at hstep hsmax
    linarith
  exact le_of_mul_le_mul_left hmul S.rho_pos

/-- Under `IsLeakageRecoverable`, `chargeAffineStep s < S̄` implies `s < S̄`. -/
theorem lt_sMax_of_chargeAffineStep_lt {S : EnergyStorage T} (hrec : S.IsLeakageRecoverable)
    {s : ℝ} (hstep : S.chargeAffineStep s < S.sMax) : s < S.sMax := by
  have hsmax : S.sMax ≤ S.chargeAffineStep S.sMax := le_chargeAffineStep_of_le_sMax hrec le_rfl
  have hmul : S.rho * s < S.rho * S.sMax := by
    rw [chargeAffineStep_def] at hstep hsmax
    linarith
  exact lt_of_mul_lt_mul_left hmul S.rho_nonneg

/-- Backward preservation of `≤ S̄` along `chargeAffineStep` iterates under
`IsLeakageRecoverable`. -/
theorem iterate_chargeAffineStep_le_of_le_sMax {S : EnergyStorage T}
    (hrec : S.IsLeakageRecoverable) {m n : ℕ} (hmn : m ≤ n) {s : ℝ}
    (hn : S.chargeAffineStep^[n] s ≤ S.sMax) :
    S.chargeAffineStep^[m] s ≤ S.sMax := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simpa using hn
  | succ d ih =>
    apply ih (by omega)
    rw [← Nat.add_assoc, Function.iterate_succ_apply'] at hn
    exact le_sMax_of_chargeAffineStep_le hrec hn

/-- Backward preservation of `< S̄` along `chargeAffineStep` iterates under
`IsLeakageRecoverable`. -/
theorem iterate_chargeAffineStep_lt_of_lt_sMax {S : EnergyStorage T}
    (hrec : S.IsLeakageRecoverable) {m n : ℕ} (hmn : m ≤ n) {s : ℝ}
    (hn : S.chargeAffineStep^[n] s < S.sMax) :
    S.chargeAffineStep^[m] s < S.sMax := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simpa using hn
  | succ d ih =>
    apply ih (by omega)
    rw [← Nat.add_assoc, Function.iterate_succ_apply'] at hn
    exact lt_sMax_of_chargeAffineStep_lt hrec hn

/-- Step-index monotonicity `chargeAffineStep^[m] s ≤ chargeAffineStep^[n] s` for `m ≤ n` whenever
`chargeAffineStep^[n] s ≤ S̄` and `IsLeakageRecoverable` holds. -/
theorem iterate_chargeAffineStep_le_of_le {S : EnergyStorage T} (hrec : S.IsLeakageRecoverable)
    {m n : ℕ} (hmn : m ≤ n) {s : ℝ} (hn : S.chargeAffineStep^[n] s ≤ S.sMax) :
    S.chargeAffineStep^[m] s ≤ S.chargeAffineStep^[n] s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : S.chargeAffineStep^[m + d] s ≤ S.sMax :=
      iterate_chargeAffineStep_le_of_le_sMax hrec (by omega) hn
    have h1 := ih (by omega) hstep
    have h2 : S.chargeAffineStep^[m + d] s ≤ S.chargeAffineStep^[m + d + 1] s := by
      rw [Function.iterate_succ_apply']
      exact le_chargeAffineStep_of_le_sMax hrec hstep
    exact h1.trans h2

end AffineIterates

/-! ### Multi-period telescoping equations and trajectory bounds -/

namespace IsLPFeasible

section

variable {T : ℕ} {S : EnergyStorage T} {x : StorageSchedule T}

/-- Multi-period state telescoping identity over `Fin (T + 1)` expressing `stateAt S x j` in terms
of `stateAt S x i` for any `i ≤ j`. -/
theorem stateAt_eq_of_le (hx : IsLPFeasible S x) {i j : Fin (T + 1)} (hij : i ≤ j) :
    stateAt S x j =
      S.rho ^ (j.1 - i.1) * stateAt S x i +
        S.dt * ∑ k : Fin T,
          if i.1 ≤ k.1 ∧ k.1 < j.1 then
            S.rho ^ (j.1 - 1 - k.1) * (S.etaC * x.charge k - (1 / S.etaD) * x.discharge k)
          else 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have hji : j = i := Fin.ext (by omega)
    rw [hji]
    have hzero :
        (∑ k : Fin T,
          if i.1 ≤ k.1 ∧ k.1 < i.1 then
            S.rho ^ (i.1 - 1 - k.1) * (S.etaC * x.charge k - (1 / S.etaD) * x.discharge k)
          else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        split_ifs with hc
        · omega
        · rfl
    rw [Nat.sub_self, pow_zero, one_mul, hzero, mul_zero, add_zero]
  | succ d ih =>
    have hj_pos : 0 < j.1 := by omega
    let prev : Fin (T + 1) := ⟨j.1 - 1, by omega⟩
    let stepT : Fin T := ⟨j.1 - 1, by omega⟩
    have hprev_le : i ≤ prev := Fin.mk_le_mk.mpr (show i.1 ≤ j.1 - 1 by omega)
    have hih := ih hprev_le (show prev.1 = i.1 + d by change j.1 - 1 = i.1 + d; omega)
    have hstep : stateAt S x j = S.rho * stateAt S x prev +
        S.dt * (S.etaC * x.charge stepT - (1 / S.etaD) * x.discharge stepT) := by
      have hj_eq : j = stepT.succ := Fin.ext (by simp [stepT]; omega)
      have hp_eq : prev = stepT.castSucc := Fin.ext (by simp [prev, stepT])
      rw [hj_eq, hp_eq]
      exact hx.stateAt_succ_eq stepT
    let term : Fin T → ℝ := fun k ↦ S.etaC * x.charge k - (1 / S.etaD) * x.discharge k
    have hsum :
        (∑ k : Fin T, if i.1 ≤ k.1 ∧ k.1 < j.1 then S.rho ^ (j.1 - 1 - k.1) * term k else 0) =
        S.rho *
          (∑ k : Fin T,
            if i.1 ≤ k.1 ∧ k.1 < prev.1 then S.rho ^ (prev.1 - 1 - k.1) * term k else 0) +
          term stepT := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ stepT), Finset.mul_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ stepT)]
      have hstep_in : i.1 ≤ stepT.1 ∧ stepT.1 < j.1 := by
        change i.1 ≤ j.1 - 1 ∧ j.1 - 1 < j.1
        omega
      have hprev_out : ¬ (i.1 ≤ stepT.1 ∧ stepT.1 < prev.1) := by
        change ¬ (i.1 ≤ j.1 - 1 ∧ j.1 - 1 < j.1 - 1)
        omega
      have hpow0 : j.1 - 1 - stepT.1 = 0 := by
        change j.1 - 1 - (j.1 - 1) = 0
        omega
      have hite1 : (if i.1 ≤ stepT.1 ∧ stepT.1 < j.1 then S.rho ^ (j.1 - 1 - stepT.1) * term stepT
          else 0) = term stepT := by
        simp [hstep_in, hpow0]
      have hite2 : (if i.1 ≤ stepT.1 ∧ stepT.1 < prev.1 then
          S.rho ^ (prev.1 - 1 - stepT.1) * term stepT else 0) = 0 := by
        simp [hprev_out]
      rw [hite1, hite2, mul_zero, zero_add]
      have herase :
          ∑ k ∈ Finset.univ.erase stepT,
            (if i.1 ≤ k.1 ∧ k.1 < j.1 then S.rho ^ (j.1 - 1 - k.1) * term k else 0) =
          ∑ k ∈ Finset.univ.erase stepT,
            S.rho *
              (if i.1 ≤ k.1 ∧ k.1 < prev.1 then S.rho ^ (prev.1 - 1 - k.1) * term k
               else 0) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : k.1 ≠ stepT.1 := fun heq ↦ (Finset.mem_erase.mp hk).1 (Fin.ext heq)
        have hiff : (i.1 ≤ k.1 ∧ k.1 < j.1) ↔ (i.1 ≤ k.1 ∧ k.1 < prev.1) := by
          simp only [prev, stepT] at hkne ⊢
          omega
        by_cases hc : i.1 ≤ k.1 ∧ k.1 < prev.1
        · have hc' := hiff.mpr hc
          have hsucc : j.1 - 1 - k.1 = (prev.1 - 1 - k.1) + 1 := by
            simp only [prev] at hc ⊢
            omega
          simp [hc, hc', hsucc, pow_succ', mul_assoc]
        · have hc' : ¬ (i.1 ≤ k.1 ∧ k.1 < j.1) := fun h ↦ hc (hiff.mp h)
          simp [hc, hc']
      rw [herase, ← Finset.mul_sum]
      ring
    have hexp : j.1 - i.1 = (prev.1 - i.1) + 1 := by simp [prev]; omega
    rw [hstep, hih]
    dsimp only [term] at hsum
    rw [hsum, hexp, pow_succ']
    ring

/-- Interval state telescoping equation expressing `x.state t₂` in terms of `prevState S x t₁` and
net power flows across `Finset.Icc t₁ t₂`. -/
theorem state_Icc_eq (hx : IsLPFeasible S x) {t₁ t₂ : Fin T} (h : t₁ ≤ t₂) :
    x.state t₂ =
      S.rho ^ (t₂.1 - t₁.1 + 1) * prevState S x t₁ +
        S.dt * ∑ k ∈ Finset.Icc t₁ t₂,
          S.rho ^ (t₂.1 - k.1) * (S.etaC * x.charge k - (1 / S.etaD) * x.discharge k) := by
  have hle : t₁.castSucc ≤ t₂.succ := by
    rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    exact Nat.le_succ_of_le h
  have heq := hx.stateAt_eq_of_le hle
  rw [stateAt_succ, stateAt_castSucc] at heq
  have hdiff : t₂.succ.1 - t₁.castSucc.1 = t₂.1 - t₁.1 + 1 := by simp; omega
  rw [hdiff] at heq
  rw [heq]
  congr 2
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun k _ ↦ ?_
  · ext k
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Fin.val_castSucc, Fin.val_succ]
    omega
  · have hpow : t₂.succ.1 - 1 - k.1 = t₂.1 - k.1 := by simp
    rw [hpow]

/-- Prefix telescoping equation expressing `prevState S x t` from `S.sInit` across all periods
strictly preceding `t`. -/
theorem prevState_eq (hx : IsLPFeasible S x) (t : Fin T) :
    prevState S x t =
      S.rho ^ t.1 * S.sInit +
        S.dt * ∑ k ∈ Finset.univ.filter (· < t),
          S.rho ^ (t.1 - 1 - k.1) * (S.etaC * x.charge k - (1 / S.etaD) * x.discharge k) := by
  have hle : (0 : Fin (T + 1)) ≤ t.castSucc := Fin.zero_le _
  have heq := hx.stateAt_eq_of_le hle
  rw [stateAt_castSucc, stateAt_zero] at heq
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_castSucc, zero_le, true_and] at heq
  rw [heq]
  congr 2
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp

/-- Upper bound on the state trajectory after `n` periods via `chargeAffineStep^[n]`. -/
theorem stateAt_add_le_iterate (hx : IsLPFeasible S x) {i n : ℕ} (hin : i + n ≤ T) :
    stateAt S x ⟨i + n, Nat.lt_succ_of_le hin⟩ ≤
      S.chargeAffineStep^[n] (stateAt S x ⟨i, by omega⟩) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let k : Fin T := ⟨i + n, by omega⟩
    have hk_succ : (⟨i + (n + 1), Nat.lt_succ_of_le hin⟩ : Fin (T + 1)) = k.succ :=
      Fin.ext (by simp [k]; omega)
    have hk_cast : (⟨i + n, by omega⟩ : Fin (T + 1)) = k.castSucc :=
      Fin.ext (by simp [k])
    rw [hk_succ, hx.stateAt_succ_eq k, ← hk_cast, Function.iterate_succ_apply',
      chargeAffineStep_def, maxNetChargeStep_def]
    have ih' := ih (by omega)
    have hrho : S.rho * stateAt S x ⟨i + n, by omega⟩ ≤
        S.rho * S.chargeAffineStep^[n] (stateAt S x ⟨i, by omega⟩) :=
      mul_le_mul_of_nonneg_left ih' S.rho_nonneg
    have hcharge : S.dt * (S.etaC * x.charge k - (1 / S.etaD) * x.discharge k) ≤
        S.dt * S.etaC * S.pCMax := by
      have h1 : S.etaC * x.charge k - (1 / S.etaD) * x.discharge k ≤ S.etaC * S.pCMax := by
        have hc := mul_le_mul_of_nonneg_left (hx.charge_le k) (le_of_lt S.etaC_pos)
        have hd : 0 ≤ (1 / S.etaD) * x.discharge k := by
          have := hx.discharge_nonneg k
          have := S.etaD_pos
          positivity
        linarith
      calc
        S.dt * (S.etaC * x.charge k - (1 / S.etaD) * x.discharge k)
          ≤ S.dt * (S.etaC * S.pCMax) := mul_le_mul_of_nonneg_left h1 (le_of_lt S.dt_pos)
        _ = S.dt * S.etaC * S.pCMax := by ring
    linarith

/-- Strict upper bound relative to `chargeAffineStep^[n]` whenever at least one intermediate period
in `[i, i + n)` exhibits strictly positive discharging power. -/
theorem stateAt_add_lt_iterate_of_discharge_pos (hx : IsLPFeasible S x) {i n : ℕ}
    (hin : i + n ≤ T) (hdis : ∃ k : Fin T, i ≤ k.1 ∧ k.1 < i + n ∧ 0 < x.discharge k) :
    stateAt S x ⟨i + n, Nat.lt_succ_of_le hin⟩ <
      S.chargeAffineStep^[n] (stateAt S x ⟨i, by omega⟩) := by
  induction n with
  | zero =>
    obtain ⟨k, hk1, hk2, _⟩ := hdis
    omega
  | succ n ih =>
    let lastT : Fin T := ⟨i + n, by omega⟩
    have hl_succ : (⟨i + (n + 1), Nat.lt_succ_of_le hin⟩ : Fin (T + 1)) = lastT.succ :=
      Fin.ext (by simp [lastT]; omega)
    have hl_cast : (⟨i + n, by omega⟩ : Fin (T + 1)) = lastT.castSucc :=
      Fin.ext (by simp [lastT])
    rw [hl_succ, hx.stateAt_succ_eq lastT, ← hl_cast, Function.iterate_succ_apply',
      chargeAffineStep_def, maxNetChargeStep_def]
    by_cases hlast : 0 < x.discharge lastT
    · have hle := hx.stateAt_add_le_iterate (by omega : i + n ≤ T)
      have hrho : S.rho * stateAt S x ⟨i + n, by omega⟩ ≤
          S.rho * S.chargeAffineStep^[n] (stateAt S x ⟨i, by omega⟩) :=
        mul_le_mul_of_nonneg_left hle S.rho_nonneg
      have hstrict : S.dt * (S.etaC * x.charge lastT - (1 / S.etaD) * x.discharge lastT) <
          S.dt * S.etaC * S.pCMax := by
        have hc := mul_le_mul_of_nonneg_left (hx.charge_le lastT) (le_of_lt S.etaC_pos)
        have hd : 0 < (1 / S.etaD) * x.discharge lastT :=
          mul_pos (one_div_pos.mpr S.etaD_pos) hlast
        have hsub : S.etaC * x.charge lastT - (1 / S.etaD) * x.discharge lastT <
            S.etaC * S.pCMax := by linarith
        calc
          S.dt * (S.etaC * x.charge lastT - (1 / S.etaD) * x.discharge lastT)
            < S.dt * (S.etaC * S.pCMax) := mul_lt_mul_of_pos_left hsub S.dt_pos
          _ = S.dt * S.etaC * S.pCMax := by ring
      linarith
    · have hlt_prev : ∃ k : Fin T, i ≤ k.1 ∧ k.1 < i + n ∧ 0 < x.discharge k := by
        obtain ⟨k, hk1, hk2, hkd⟩ := hdis
        refine ⟨k, hk1, ?_, hkd⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk2) with hlt | heq
        · exact hlt
        · have hkl : k = lastT := Fin.ext heq
          rw [hkl] at hkd
          exact absurd hkd hlast
      have hlt := ih (by omega) hlt_prev
      have hrho : S.rho * stateAt S x ⟨i + n, by omega⟩ <
          S.rho * S.chargeAffineStep^[n] (stateAt S x ⟨i, by omega⟩) :=
        mul_lt_mul_of_pos_left hlt S.rho_pos
      have hcharge : S.dt * (S.etaC * x.charge lastT - (1 / S.etaD) * x.discharge lastT) ≤
          S.dt * S.etaC * S.pCMax := by
        have hc := mul_le_mul_of_nonneg_left (hx.charge_le lastT) (le_of_lt S.etaC_pos)
        have hd : 0 ≤ (1 / S.etaD) * x.discharge lastT :=
          mul_nonneg (one_div_pos.mpr S.etaD_pos).le (hx.discharge_nonneg lastT)
        have hsub : S.etaC * x.charge lastT - (1 / S.etaD) * x.discharge lastT ≤
            S.etaC * S.pCMax := by linarith
        calc
          S.dt * (S.etaC * x.charge lastT - (1 / S.etaD) * x.discharge lastT)
            ≤ S.dt * (S.etaC * S.pCMax) := mul_le_mul_of_nonneg_left hsub (le_of_lt S.dt_pos)
          _ = S.dt * S.etaC * S.pCMax := by ring
      linarith

/-- Closed-form state after `n` consecutive periods of maximum discharge with zero charging. -/
theorem stateAt_add_eq_of_maxDischarge (hx : IsLPFeasible S x) {i n : ℕ} (hin : i + n ≤ T)
    (hmax : ∀ k : Fin T, i ≤ k.1 → k.1 < i + n → x.charge k = 0 ∧ x.discharge k = S.pDMax) :
    stateAt S x ⟨i + n, Nat.lt_succ_of_le hin⟩ =
      S.rho ^ n * stateAt S x ⟨i, by omega⟩ - S.maxNetDischargeStep * geomSum S.rho n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let lastT : Fin T := ⟨i + n, by omega⟩
    have hl_succ : (⟨i + (n + 1), Nat.lt_succ_of_le hin⟩ : Fin (T + 1)) = lastT.succ :=
      Fin.ext (by simp [lastT]; omega)
    have hl_cast : (⟨i + n, by omega⟩ : Fin (T + 1)) = lastT.castSucc :=
      Fin.ext (by simp [lastT])
    have ih' := ih (by omega) fun k hk1 hk2 ↦ hmax k hk1 (by omega)
    obtain ⟨hc0, hdmax⟩ := hmax lastT (by simp [lastT]) (by simp [lastT])
    rw [hl_succ, hx.stateAt_succ_eq lastT, ← hl_cast, ih', hc0, hdmax,
      maxNetDischargeStep_def, geomSum_succ_mul, pow_succ']
    ring

end

end IsLPFeasible

/-! ### Explicit LP-feasibility witnesses -/

section FeasibilityWitnesses

variable {T : ℕ} (S : EnergyStorage T)

/-- Under `IsLeakageRecoverable`, maintaining constant state `S.sInit` by charging just enough to
offset self-discharge with zero discharging is LP-feasible. -/
theorem exists_isLPFeasible_of_isLeakageRecoverable (hrec : S.IsLeakageRecoverable) :
    ∃ x : StorageSchedule T, IsLPFeasible S x := by
  let pC : ℝ := (1 - S.rho) * S.sInit / (S.dt * S.etaC)
  let x : StorageSchedule T :=
    { state := fun _ ↦ S.sInit
      charge := fun _ ↦ pC
      discharge := fun _ ↦ 0 }
  refine ⟨x, ?_⟩
  rw [isLPFeasible_iff]
  refine ⟨fun t ↦ ?_, fun _ ↦ ⟨S.sMin_le_sInit, S.sInit_le_sMax⟩,
    fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ ⟨le_rfl, le_of_lt S.pDMax_pos⟩⟩
  · have hprev : prevState S x t = S.sInit := by
      rw [prevState_def]
      split_ifs <;> rfl
    rw [hprev]
    dsimp [x, pC]
    have hdt : S.dt ≠ 0 := S.dt_ne_zero
    have heta : S.etaC ≠ 0 := S.etaC_ne_zero
    field_simp
    ring
  · exact div_nonneg (mul_nonneg S.one_sub_rho_nonneg S.sInit_nonneg)
      (mul_pos S.dt_pos S.etaC_pos).le
  · rw [isLeakageRecoverable_iff] at hrec
    have hnum : (1 - S.rho) * S.sInit ≤ (1 - S.rho) * S.sMax :=
      mul_le_mul_of_nonneg_left S.sInit_le_sMax S.one_sub_rho_nonneg
    have hden : 0 < S.dt * S.etaC := mul_pos S.dt_pos S.etaC_pos
    change (1 - S.rho) * S.sInit / (S.dt * S.etaC) ≤ S.pCMax
    rw [div_le_iff₀ hden]
    linarith

/-- Whenever `S.sMin = 0`, passive self-discharge (`p^C = 0`, `p^D = 0`) is LP-feasible without
requiring `IsLeakageRecoverable`. -/
theorem exists_isLPFeasible_of_sMin_eq_zero (hsmin : S.sMin = 0) :
    ∃ x : StorageSchedule T, IsLPFeasible S x := by
  let x : StorageSchedule T :=
    { state := fun t ↦ S.rho ^ (t.1 + 1) * S.sInit
      charge := fun _ ↦ 0
      discharge := fun _ ↦ 0 }
  refine ⟨x, ?_⟩
  rw [isLPFeasible_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun _ ↦ ⟨le_rfl, le_of_lt S.pCMax_pos⟩,
    fun _ ↦ ⟨le_rfl, le_of_lt S.pDMax_pos⟩⟩
  · have hprev : prevState S x t = S.rho ^ t.1 * S.sInit := by
      rw [prevState_def]
      split_ifs with h0
      · simp [h0]
      · have hk : t.1 - 1 + 1 = t.1 := by omega
        simp [x, hk]
    rw [hprev]
    simp [x, pow_succ']
    ring
  · refine ⟨?_, ?_⟩
    · rw [hsmin]
      exact mul_nonneg (pow_nonneg S.rho_nonneg _) S.sInit_nonneg
    · calc
        S.rho ^ (t.1 + 1) * S.sInit ≤ 1 * S.sInit :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ S.rho_nonneg S.rho_le_one) S.sInit_nonneg
        _ ≤ S.sMax := by simpa using S.sInit_le_sMax

end FeasibilityWitnesses

end Papers.arxiv_2508_12999.EnergyStorage
