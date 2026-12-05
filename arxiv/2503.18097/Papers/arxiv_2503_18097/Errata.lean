/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Blanco, Miguel A. Pozo, Justo
   Puerto, Alberto Torrejon, "Linear, nested, and quadratic ordered measures: Computation and
   incorporation into optimization problems", arXiv:2503.18097,
   https://arxiv.org/abs/2503.18097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2503_18097.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Statement Discrepancies and Concrete Counterexamples for `arXiv:2503.18097`

Formalization notes and verified counterexamples on `Fin n → ℝ` and `Matrix (Fin n) (Fin n) ℝ`
documenting statement discrepancies in `arXiv:2503.18097`.

## Main declarations

- **Quantile LP (`\label{theo:L_q}`, `\label{form:L_3}`) & `c_3`**: `IsL3PaperFeasible`,
  `l3PaperObj`, `l3PaperConst`, `c3Paper`, `erratum_theo_L_q_mean_fin2`,
  `erratum_theo_L_q_max_fin2`, `erratum_alpha_bounds_fin3`, `erratum_c3_paper_fin2`.
- **Nested `k`-sum LP (`\label{thr:nested-1}`, `\label{form:N_1}`)**: `IsN1PaperFeasible`,
  `erratum_thr_nested1_empty_fin2`.
- **Nested quantile LP (`\label{thr:nested-2}`, `\label{form:N_2}`)**: `IsN2PaperFeasible`,
  `IsN2SignOnlyFeasible`, `erratum_thr_nested2_paper_fin2`, `erratum_thr_nested2_sign_flip_fin3`.
- **Quadratic measure convexity (`\label{sec:4}`)**: `erratum_qMeasure_posDef_not_convex`.
- **Winsorized variance (`\label{eq:win-variance}`)**: `winsorizedVariancePaperMatrix`,
  `winsorizedVarianceFormula`, `erratum_winsorizedVariance_fin6`.
- **`MeanAD` normalization & Tables 1–2**: `erratum_meanAD_missing_inv_n_fin2`,
  `erratum_weightedMean_unsorted_fin2`, `erratum_table2_iqr_sign_fin2`,
  `erratum_table1_midMean_fin3`.

## Source correspondence

Formalized from Blanco, Pozo, Puerto, Torrejon, *Linear, nested, and quadratic ordered measures:
Computation and incorporation into optimization problems* (`arXiv:2503.18097`), inside
`namespace Papers.«arxiv-2503.18097»`: Section 2 (`\label{table:location_lambdas}`,
`\label{table:dispersion_lambdas}`), Section 3.1 (`\label{theo:L_q}`, `\label{form:L_3}`),
Section 3.2 (`\label{thr:nested-1}`, `\label{thr:nested-2}`, `\label{form:bilevel_2}`), and
Section 4 (`\label{eq:QO_M}`, `\label{eq:win-variance}`).
-/

@[expose] public section

namespace Papers.arxiv_2503_18097

open Finset

/-! ### Private Helpers -/

section Helpers

private lemma monotone_fin2 {a b : ℝ} (hab : a ≤ b) : Monotone ![a, b] :=
  Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; exact hab

private lemma lMeasure_fin2_of_monotone {a b c d : ℝ} (hab : a ≤ b) :
    lMeasure ![a, b] ![c, d] = c * a + d * b := by
  rw [lMeasure_of_monotone (monotone_fin2 hab), Fin.sum_univ_two]; rfl

private lemma lMeasure_fin3_of_monotone {a b c d e f : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    lMeasure ![a, b, c] ![d, e, f] = d * a + e * b + f * c := by
  have hm : Monotone ![a, b, c] :=
    Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> assumption
  rw [lMeasure_of_monotone hm, Fin.sum_univ_three]; rfl

private lemma posDeltaFinset_eq_singleton {n : ℕ} {lam : Fin n → ℝ} {k₀ : Fin n}
    (h0 : 0 < lDelta lam k₀) (hne : ∀ k, k ≠ k₀ → ¬ 0 < lDelta lam k) :
    posDeltaFinset lam = {k₀} := by
  ext k; rw [mem_posDeltaFinset_iff, Finset.mem_singleton]
  exact ⟨fun hk ↦ by_contra fun h ↦ hne k h hk, fun hk ↦ hk ▸ h0⟩

private lemma negDeltaFinset_eq_singleton {n : ℕ} {lam : Fin n → ℝ} {k₀ : Fin n}
    (h0 : lDelta lam k₀ < 0) (hne : ∀ k, k ≠ k₀ → ¬ lDelta lam k < 0) :
    negDeltaFinset lam = {k₀} := by
  ext k; rw [mem_negDeltaFinset_iff, Finset.mem_singleton]
  exact ⟨fun hk ↦ by_contra fun h ↦ hne k h hk, fun hk ↦ hk ▸ h0⟩

private lemma negDeltaFinset_eq_empty {n : ℕ} {lam : Fin n → ℝ}
    (hall : ∀ k, ¬ lDelta lam k < 0) : negDeltaFinset lam = ∅ := by
  ext k; simp [mem_negDeltaFinset_iff, hall k]

private lemma delta_mean_fin2 (lam : Fin 2 → ℝ) (h : lam = ![1 / 2, 1 / 2]) :
    lDelta lam 0 = 1 / 2 ∧ lDelta lam 1 = 0 ∧
      posDeltaFinset lam = {0} ∧ negDeltaFinset lam = ∅ := by
  subst h
  have h0 : lDelta (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 = 1 / 2 := by rw [lDelta_def]; norm_num
  have h1 : lDelta (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 = 0 := by rw [lDelta_def]; norm_num
  exact ⟨h0, h1, posDeltaFinset_eq_singleton (by linarith) (Fin.forall_fin_two.mpr
    ⟨fun h ↦ (h rfl).elim, fun _ ↦ by linarith⟩),
    negDeltaFinset_eq_empty (Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩)⟩

private lemma delta_max_fin2 (lam : Fin 2 → ℝ) (h : lam = ![0, 1]) :
    lDelta lam 0 = 0 ∧ lDelta lam 1 = 1 ∧
      posDeltaFinset lam = {1} ∧ negDeltaFinset lam = ∅ := by
  subst h
  have h0 : lDelta (![0, 1] : Fin 2 → ℝ) 0 = 0 := by rw [lDelta_def]; norm_num
  have h1 : lDelta (![0, 1] : Fin 2 → ℝ) 1 = 1 := by rw [lDelta_def]; norm_num
  exact ⟨h0, h1, posDeltaFinset_eq_singleton (by linarith) (Fin.forall_fin_two.mpr
    ⟨fun _ ↦ by linarith, fun h ↦ (h rfl).elim⟩),
    negDeltaFinset_eq_empty (Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩)⟩

private lemma delta_one_zero_fin2 (lam : Fin 2 → ℝ) (h : lam = ![1, 0]) :
    lDelta lam 0 = 1 ∧ lDelta lam 1 = -1 ∧
      posDeltaFinset lam = {0} ∧ negDeltaFinset lam = {1} := by
  subst h
  have h0 : lDelta (![1, 0] : Fin 2 → ℝ) 0 = 1 := by rw [lDelta_def]; norm_num
  have h1 : lDelta (![1, 0] : Fin 2 → ℝ) 1 = -1 := by rw [lDelta_def]; norm_num
  exact ⟨h0, h1, posDeltaFinset_eq_singleton (by linarith) (Fin.forall_fin_two.mpr
    ⟨fun h ↦ (h rfl).elim, fun _ ↦ by linarith⟩),
    negDeltaFinset_eq_singleton (by linarith) (Fin.forall_fin_two.mpr
      ⟨fun _ ↦ by linarith, fun h ↦ (h rfl).elim⟩)⟩

private lemma delta_last_fin3 (lam : Fin 3 → ℝ) (h : lam = ![0, 0, 1]) :
    lDelta lam 0 = 0 ∧ lDelta lam 1 = 0 ∧ lDelta lam 2 = 1 ∧
      posDeltaFinset lam = {2} ∧ negDeltaFinset lam = ∅ := by
  subst h
  have h0 : lDelta (![0, 0, 1] : Fin 3 → ℝ) 0 = 0 := by rw [lDelta_def]; norm_num
  have h1 : lDelta (![0, 0, 1] : Fin 3 → ℝ) 1 = 0 := by rw [lDelta_def]; norm_num
  have h2 : lDelta (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := by rw [lDelta_def]; norm_num
  refine ⟨h0, h1, h2, posDeltaFinset_eq_singleton (by linarith) fun k hk ↦ ?_,
    negDeltaFinset_eq_empty fun k ↦ ?_⟩
  · fin_cases k <;> dsimp <;> [linarith; linarith; exact (hk rfl).elim]
  · fin_cases k <;> dsimp <;> linarith

end Helpers

/-! ### 1. Quantile-Based LP Formulation (`\label{theo:L_q}`, `\label{form:L_3}`) and `c_3` -/

section L3Paper

/-- Feasibility predicate for the literal quantile LP formulation (`\label{form:L_3}`,
`\label{cons:L_3_1}`–`\label{cons:L_3_4}`) using 1-indexed quantile levels `(k.val + 1 : ℝ) / n`
and dual bounds `-(k.val + 1 : ℝ) / n ≤ α i k ≤ 1 - (k.val + 1 : ℝ) / n`. -/
def IsL3PaperFeasible {n : ℕ} (x lam : Fin n → ℝ) (u v α : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) : Prop :=
  (∀ k ∈ posDeltaFinset lam, ∀ i : Fin n, u i k - v i k + γ k = x i) ∧
    (∀ k ∈ negDeltaFinset lam, ∑ i : Fin n, α i k = 0) ∧
    (∀ k ∈ posDeltaFinset lam, ∀ i : Fin n, 0 ≤ u i k ∧ 0 ≤ v i k) ∧
    (∀ k ∈ negDeltaFinset lam, ∀ i : Fin n,
      -((k.val + 1 : ℝ) / n) ≤ α i k ∧ α i k ≤ 1 - (k.val + 1 : ℝ) / n)

theorem isL3PaperFeasible_def {n : ℕ} (x lam : Fin n → ℝ) (u v α : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) :
    IsL3PaperFeasible x lam u v α γ =
      ((∀ k ∈ posDeltaFinset lam, ∀ i : Fin n, u i k - v i k + γ k = x i) ∧
        (∀ k ∈ negDeltaFinset lam, ∑ i : Fin n, α i k = 0) ∧
        (∀ k ∈ posDeltaFinset lam, ∀ i : Fin n, 0 ≤ u i k ∧ 0 ≤ v i k) ∧
        (∀ k ∈ negDeltaFinset lam, ∀ i : Fin n,
          -((k.val + 1 : ℝ) / n) ≤ α i k ∧ α i k ≤ 1 - (k.val + 1 : ℝ) / n)) := rfl

@[simp, grind =]
theorem isL3PaperFeasible_iff {n : ℕ} (x lam : Fin n → ℝ) (u v α : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) :
    IsL3PaperFeasible x lam u v α γ ↔
      (∀ k ∈ posDeltaFinset lam, ∀ i : Fin n, u i k - v i k + γ k = x i) ∧
        (∀ k ∈ negDeltaFinset lam, ∑ i : Fin n, α i k = 0) ∧
        (∀ k ∈ posDeltaFinset lam, ∀ i : Fin n, 0 ≤ u i k ∧ 0 ≤ v i k) ∧
        (∀ k ∈ negDeltaFinset lam, ∀ i : Fin n,
          -((k.val + 1 : ℝ) / n) ≤ α i k ∧ α i k ≤ 1 - (k.val + 1 : ℝ) / n) := Iff.rfl

/-- Objective function of the literal quantile LP formulation (`\label{cons:L_3_0}`) using
1-indexed quantile levels `(k.val + 1 : ℝ) / n`. -/
noncomputable def l3PaperObj {n : ℕ} (x lam : Fin n → ℝ) (u v α : Fin n → Fin n → ℝ) : ℝ :=
  (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n,
    lDelta lam k * (((k.val + 1 : ℝ) / n) * u i k + (1 - (k.val + 1 : ℝ) / n) * v i k)) +
    (∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, lDelta lam k * α i k * x i) +
    (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val + 1 : ℝ) / n) * x i)

theorem l3PaperObj_def {n : ℕ} (x lam : Fin n → ℝ) (u v α : Fin n → Fin n → ℝ) :
    l3PaperObj x lam u v α =
      (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n,
        lDelta lam k * (((k.val + 1 : ℝ) / n) * u i k + (1 - (k.val + 1 : ℝ) / n) * v i k)) +
        (∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, lDelta lam k * α i k * x i) +
        (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val + 1 : ℝ) / n) * x i) := rfl

/-- Constant term appearing in the objective `\label{cons:L_3_0}` with 1-indexed quantile levels
`(k.val + 1 : ℝ) / n`. -/
noncomputable def l3PaperConst {n : ℕ} (x lam : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val + 1 : ℝ) / n) * x i

theorem l3PaperConst_def {n : ℕ} (x lam : Fin n → ℝ) :
    l3PaperConst x lam =
      ∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val + 1 : ℝ) / n) * x i := rfl

/-- Constant term `c_3` stated in the decomposition remark following `\label{form:L_3}`:
`∑_{k ∈ Δ⁺} ∑_i Δ_k (1 - (k + 1) / n) x_i - ∑_{k ∈ Δ⁻} ∑_i Δ_k x_i`. -/
noncomputable def c3Paper {n : ℕ} (x lam : Fin n → ℝ) : ℝ :=
  (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, lDelta lam k * (1 - (k.val + 1 : ℝ) / n) * x i) -
    ∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, lDelta lam k * x i

theorem c3Paper_def {n : ℕ} (x lam : Fin n → ℝ) :
    c3Paper x lam =
      (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, lDelta lam k * (1 - (k.val + 1 : ℝ) / n) * x i) -
        ∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, lDelta lam k * x i := rfl

/-- On `x = ![1, 1]` and `lam = ![1 / 2, 1 / 2]`, `lMeasure x lam = 1`, whereas every feasible
point of `\label{form:L_3}` has objective `≥ 1 / 2` and attains `1 / 2`, so `lMeasure x lam` is
not the minimum of `l3PaperObj`. -/
theorem erratum_theo_L_q_mean_fin2 :
    let x : Fin 2 → ℝ := ![1, 1]
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    lMeasure x lam = 1 ∧
      (∀ u v α γ, IsL3PaperFeasible x lam u v α γ → 1 / 2 ≤ l3PaperObj x lam u v α) ∧
      (∃ u v α γ, IsL3PaperFeasible x lam u v α γ ∧ l3PaperObj x lam u v α = 1 / 2) ∧
      ¬ IsLeast {r | ∃ u v γ α, IsL3PaperFeasible x lam u v α γ ∧ r = l3PaperObj x lam u v α}
        (lMeasure x lam) := by
  intro x lam
  have hl : lMeasure x lam = 1 := by rw [lMeasure_fin2_of_monotone (by norm_num)]; norm_num
  rcases delta_mean_fin2 lam rfl with ⟨hd0, hd1, hpos, hneg⟩
  have hlb : ∀ u v α γ, IsL3PaperFeasible x lam u v α γ → 1 / 2 ≤ l3PaperObj x lam u v α := by
    intro u v α γ hfeas
    have huv := (isL3PaperFeasible_iff x lam u v α γ).mp hfeas |>.2.2.1 0 (by rw [hpos]; simp)
    rw [l3PaperObj_def, hpos, hneg, Finset.sum_singleton, Finset.sum_empty]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hd0, hd1]
    norm_num [x]; linarith [(huv 0).1, (huv 0).2, (huv 1).1, (huv 1).2]
  have hex : ∃ u v α γ, IsL3PaperFeasible x lam u v α γ ∧ l3PaperObj x lam u v α = 1 / 2 := by
    refine ⟨0, 0, 0, fun _ ↦ 1, ?_, ?_⟩
    · rw [isL3PaperFeasible_iff, hpos, hneg]
      refine ⟨fun k hk i ↦ ?_, fun k hk ↦ by simp at hk, fun _ _ _ ↦ by simp,
        fun k hk ↦ by simp at hk⟩
      rw [Finset.mem_singleton] at hk; subst hk; fin_cases i <;> norm_num [x]
    · rw [l3PaperObj_def, hpos, hneg, Finset.sum_singleton, Finset.sum_empty]
      simp only [Fin.sum_univ_two, Pi.zero_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, hd0, hd1]; norm_num [x]
  exact ⟨hl, hlb, hex, fun ⟨_, hmin⟩ ↦ by
    obtain ⟨u, v, α, γ, hfeas, hval⟩ := hex
    have hle : lMeasure x lam ≤ 1 / 2 := hmin ⟨u, v, γ, α, hfeas, hval.symm⟩; linarith⟩

/-- On `x = ![1, 10]` and `lam = ![0, 1]`, `lMeasure x lam = 10`, whereas `\label{form:L_3}`
attains objective `0` and has minimum `0`. -/
theorem erratum_theo_L_q_max_fin2 :
    let x : Fin 2 → ℝ := ![1, 10]
    let lam : Fin 2 → ℝ := ![0, 1]
    lMeasure x lam = 10 ∧
      (∀ u v α γ, IsL3PaperFeasible x lam u v α γ → 0 ≤ l3PaperObj x lam u v α) ∧
      (∃ u v α γ, IsL3PaperFeasible x lam u v α γ ∧ l3PaperObj x lam u v α = 0) ∧
      ¬ IsLeast {r | ∃ u v γ α, IsL3PaperFeasible x lam u v α γ ∧ r = l3PaperObj x lam u v α}
        (lMeasure x lam) := by
  intro x lam
  have hl : lMeasure x lam = 10 := by rw [lMeasure_fin2_of_monotone (by norm_num)]; norm_num
  rcases delta_max_fin2 lam rfl with ⟨hd0, hd1, hpos, hneg⟩
  have hlb : ∀ u v α γ, IsL3PaperFeasible x lam u v α γ → 0 ≤ l3PaperObj x lam u v α := by
    intro u v α γ hfeas
    have huv := (isL3PaperFeasible_iff x lam u v α γ).mp hfeas |>.2.2.1 1 (by rw [hpos]; simp)
    rw [l3PaperObj_def, hpos, hneg, Finset.sum_singleton, Finset.sum_empty]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hd0, hd1]
    norm_num [x]; linarith [(huv 0).1, (huv 1).1]
  have hex : ∃ u v α γ, IsL3PaperFeasible x lam u v α γ ∧ l3PaperObj x lam u v α = 0 := by
    let v0 : Fin 2 → Fin 2 → ℝ := fun i _ ↦ 10 - x i
    refine ⟨0, v0, 0, fun _ ↦ 10, ?_, ?_⟩
    · rw [isL3PaperFeasible_iff, hpos, hneg]
      refine ⟨fun _ _ i ↦ by fin_cases i <;> simp [v0, x], fun k hk ↦ by simp at hk,
        fun _ _ i ↦ by fin_cases i <;> simp [v0, x], fun k hk ↦ by simp at hk⟩
    · rw [l3PaperObj_def, hpos, hneg, Finset.sum_singleton, Finset.sum_empty]
      simp only [Fin.sum_univ_two, Pi.zero_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, hd0, hd1, v0]; norm_num [x]
  exact ⟨hl, hlb, hex, fun ⟨_, hmin⟩ ↦ by
    obtain ⟨u, v, α, γ, hfeas, hval⟩ := hex
    have hle : lMeasure x lam ≤ 0 := hmin ⟨u, v, γ, α, hfeas, hval.symm⟩; linarith⟩

/-- On `n = 3`, `x = ![0, 0, 3]`, and `k = 2`, even with `(k.val : ℝ) / 3 = 2 / 3`, the dual
bounds `-(k.val : ℝ) / 3 ≤ α i ≤ 1 - (k.val : ℝ) / 3` yield maximum `1`, whereas the true dual
bounds `(k.val : ℝ) / 3 - 1 ≤ α i ≤ (k.val : ℝ) / 3` yield maximum `2`. -/
theorem erratum_alpha_bounds_fin3 :
    let x : Fin 3 → ℝ := ![0, 0, 3]
    let k : Fin 3 := 2
    let τ : ℝ := (k.val : ℝ) / 3
    IsGreatest
        {r | ∃ α : Fin 3 → ℝ, (∑ i : Fin 3, α i = 0) ∧
          (∀ i : Fin 3, -τ ≤ α i ∧ α i ≤ 1 - τ) ∧ r = ∑ i : Fin 3, α i * x i} 1 ∧
      IsGreatest
        {r | ∃ α : Fin 3 → ℝ, (∑ i : Fin 3, α i = 0) ∧
          (∀ i : Fin 3, τ - 1 ≤ α i ∧ α i ≤ τ) ∧ r = ∑ i : Fin 3, α i * x i} 2 ∧
      (1 : ℝ) ≠ 2 := by
  intro x k τ
  have hτ : τ = 2 / 3 := by simp [τ, k]
  refine ⟨⟨⟨![0, -(1 / 3), 1 / 3], by rw [Fin.sum_univ_three]; norm_num,
    fun i ↦ by rw [hτ]; fin_cases i <;> norm_num, by rw [Fin.sum_univ_three]; norm_num [x]⟩, ?_⟩,
    ⟨⟨![-(1 / 3), -(1 / 3), 2 / 3], by rw [Fin.sum_univ_three]; norm_num,
      fun i ↦ by rw [hτ]; fin_cases i <;> norm_num,
      by rw [Fin.sum_univ_three]; norm_num [x]⟩, ?_⟩, by norm_num⟩
  · rintro r ⟨α, _, hb, rfl⟩
    have h2 := (hb 2).2; rw [hτ] at h2; rw [Fin.sum_univ_three]; norm_num [x]; linarith
  · rintro r ⟨α, _, hb, rfl⟩
    have h2 := (hb 2).2; rw [hτ] at h2; rw [Fin.sum_univ_three]; norm_num [x]; linarith

/-- On `x = ![1, 10]` and `lam = ![1, 0]`, the constant term `l3PaperConst` in `\label{cons:L_3_0}`
equals `11 / 2`, whereas the decomposition constant `c3Paper` equals `33 / 2`. -/
theorem erratum_c3_paper_fin2 :
    let x : Fin 2 → ℝ := ![1, 10]
    let lam : Fin 2 → ℝ := ![1, 0]
    l3PaperConst x lam = 11 / 2 ∧ c3Paper x lam = 33 / 2 ∧ c3Paper x lam ≠ l3PaperConst x lam := by
  intro x lam
  rcases delta_one_zero_fin2 lam rfl with ⟨hd0, hd1, hpos, hneg⟩
  have hc1 : l3PaperConst x lam = 11 / 2 := by
    rw [l3PaperConst_def]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hd0, hd1]; norm_num [x]
  have hc2 : c3Paper x lam = 33 / 2 := by
    rw [c3Paper_def, hpos, hneg, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Fin.sum_univ_two, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, hd0, hd1]
    norm_num [x]
  exact ⟨hc1, hc2, by rw [hc1, hc2]; norm_num⟩

end L3Paper

/-! ### 2. Nested `k`-Sum Reformulation (`\label{thr:nested-1}`, `\label{form:N_1}`) -/

section N1Paper

/-- Feasibility predicate for the single-level KKT reformulation via `k`-sums (`\label{form:N_1}`,
`\label{cons:N_1_1}`–`\label{cons:N_1_7}`), including the nonnegativity constraint `0 ≤ θ`. -/
def IsN1PaperFeasible {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (t : Fin n → ℝ)
    (v d : Fin n → Fin n → ℝ) : Prop :=
  θ = (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * (((n : ℝ) - k.val) * t k + ∑ i, v i k)) -
      (∑ k ∈ negDeltaFinset lam, |lDelta lam k| * ∑ i : Fin n, d i k * x i) ∧
    θ = -(∑ k ∈ negDeltaFinset lam, |lDelta lam k| * (((n : ℝ) - k.val) * t k + ∑ i, v i k)) +
        (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * ∑ i : Fin n, d i k * x i) ∧
    (∀ i k : Fin n, x i ≤ t k + v i k) ∧ (∀ k : Fin n, ∑ i : Fin n, d i k = (n : ℝ) - k.val) ∧
    (∀ i k : Fin n, 0 ≤ v i k) ∧ (∀ i k : Fin n, 0 ≤ d i k ∧ d i k ≤ 1) ∧ 0 ≤ θ

theorem isN1PaperFeasible_def {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (t : Fin n → ℝ)
    (v d : Fin n → Fin n → ℝ) :
    IsN1PaperFeasible x lam θ t v d =
      (θ = (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * (((n : ℝ) - k.val) * t k + ∑ i, v i k)) -
          (∑ k ∈ negDeltaFinset lam, |lDelta lam k| * ∑ i : Fin n, d i k * x i) ∧
        θ = -(∑ k ∈ negDeltaFinset lam, |lDelta lam k| *
              (((n : ℝ) - k.val) * t k + ∑ i, v i k)) +
            (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * ∑ i : Fin n, d i k * x i) ∧
        (∀ i k : Fin n, x i ≤ t k + v i k) ∧ (∀ k : Fin n, ∑ i, d i k = (n : ℝ) - k.val) ∧
        (∀ i k : Fin n, 0 ≤ v i k) ∧ (∀ i k : Fin n, 0 ≤ d i k ∧ d i k ≤ 1) ∧ 0 ≤ θ) := rfl

@[simp, grind =]
theorem isN1PaperFeasible_iff {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (t : Fin n → ℝ)
    (v d : Fin n → Fin n → ℝ) :
    IsN1PaperFeasible x lam θ t v d ↔
      θ = (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * (((n : ℝ) - k.val) * t k + ∑ i, v i k)) -
          (∑ k ∈ negDeltaFinset lam, |lDelta lam k| * ∑ i : Fin n, d i k * x i) ∧
        θ = -(∑ k ∈ negDeltaFinset lam, |lDelta lam k| *
              (((n : ℝ) - k.val) * t k + ∑ i, v i k)) +
            (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * ∑ i : Fin n, d i k * x i) ∧
        (∀ i k : Fin n, x i ≤ t k + v i k) ∧ (∀ k : Fin n, ∑ i, d i k = (n : ℝ) - k.val) ∧
        (∀ i k : Fin n, 0 ≤ v i k) ∧ (∀ i k : Fin n, 0 ≤ d i k ∧ d i k ≤ 1) ∧ 0 ≤ θ := Iff.rfl

/-- On `x = ![-1, -1]` and `lam = ![1 / 2, 1 / 2]`, `lMeasure x lam = -1 < 0`, and the feasible
set of `\label{form:N_1}` is empty due to `0 ≤ θ` (`\label{cons:N_1_7}`). -/
theorem erratum_thr_nested1_empty_fin2 :
    let x : Fin 2 → ℝ := ![-1, -1]
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    lMeasure x lam = -1 ∧ ¬ ∃ θ t v d, IsN1PaperFeasible x lam θ t v d := by
  intro x lam
  have hl : lMeasure x lam = -1 := by rw [lMeasure_fin2_of_monotone (by norm_num)]; norm_num
  refine ⟨hl, fun ⟨θ, t, v, d, hfeas⟩ ↦ ?_⟩
  rcases (isN1PaperFeasible_iff x lam θ t v d).mp hfeas with ⟨_, hθ2, _, hd_sum, _, _, hθ_nonneg⟩
  rcases delta_mean_fin2 lam rfl with ⟨hd0, _, hpos, hneg⟩
  rw [hpos, hneg, Finset.sum_empty, Finset.sum_singleton, Fin.sum_univ_two] at hθ2
  have hsum0 := hd_sum 0
  rw [Fin.sum_univ_two] at hsum0
  simp only [hd0, x, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Nat.cast_zero,
    Nat.cast_ofNat] at hθ2 hsum0
  norm_num at hθ2 hsum0; linarith

end N1Paper

/-! ### 3. Nested Quantile Reformulation (`\label{thr:nested-2}`, `\label{form:N_2}`) -/

section N2Paper

/-- Feasibility predicate for the literal quantile-based single-level reformulation
(`\label{form:N_2}`, `\label{cons:N_2_1}`–`\label{cons:N_2_7}`). -/
def IsN2PaperFeasible {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (u v : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) (α : Fin n → Fin n → ℝ) : Prop :=
  θ = (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * (((k.val + 1 : ℝ) / n) *
        u i k + (1 - (k.val + 1 : ℝ) / n) * v i k)) +
      (∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * α i k * x i) +
      (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val + 1 : ℝ) / n) * x i) ∧
    θ = -(∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * (((k.val + 1 : ℝ) / n) *
          u i k + (1 - (k.val + 1 : ℝ) / n) * v i k)) -
        (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * α i k * x i) +
        (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val + 1 : ℝ) / n) * x i) ∧
    (∀ i k : Fin n, u i k - v i k + γ k = x i) ∧ (∀ k : Fin n, ∑ i : Fin n, α i k = 0) ∧
    (∀ i k : Fin n, 0 ≤ u i k ∧ 0 ≤ v i k) ∧
    (∀ i k : Fin n, -((k.val + 1 : ℝ) / n) ≤ α i k ∧ α i k ≤ 1 - (k.val + 1 : ℝ) / n) ∧ 0 ≤ θ

theorem isN2PaperFeasible_def {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (u v : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) (α : Fin n → Fin n → ℝ) : IsN2PaperFeasible x lam θ u v γ α =
      (θ = (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * (((k.val + 1 : ℝ) / n) *
            u i k + (1 - (k.val + 1 : ℝ) / n) * v i k)) +
          (∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * α i k * x i) +
          (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val + 1 : ℝ) / n) * x i) ∧
        θ = -(∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * (((k.val + 1 : ℝ) / n) *
              u i k + (1 - (k.val + 1 : ℝ) / n) * v i k)) -
            (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * α i k * x i) +
            (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val + 1 : ℝ) / n) * x i) ∧
        (∀ i k : Fin n, u i k - v i k + γ k = x i) ∧ (∀ k : Fin n, ∑ i : Fin n, α i k = 0) ∧
        (∀ i k : Fin n, 0 ≤ u i k ∧ 0 ≤ v i k) ∧
        (∀ i k : Fin n, -((k.val + 1 : ℝ) / n) ≤ α i k ∧ α i k ≤ 1 - (k.val + 1 : ℝ) / n) ∧
        0 ≤ θ) := rfl

@[simp, grind =]
theorem isN2PaperFeasible_iff {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (u v : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) (α : Fin n → Fin n → ℝ) : IsN2PaperFeasible x lam θ u v γ α ↔
      θ = (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * (((k.val + 1 : ℝ) / n) *
            u i k + (1 - (k.val + 1 : ℝ) / n) * v i k)) +
          (∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * α i k * x i) +
          (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val + 1 : ℝ) / n) * x i) ∧
        θ = -(∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * (((k.val + 1 : ℝ) / n) *
              u i k + (1 - (k.val + 1 : ℝ) / n) * v i k)) -
            (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * α i k * x i) +
            (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val + 1 : ℝ) / n) * x i) ∧
        (∀ i k : Fin n, u i k - v i k + γ k = x i) ∧ (∀ k : Fin n, ∑ i : Fin n, α i k = 0) ∧
        (∀ i k : Fin n, 0 ≤ u i k ∧ 0 ≤ v i k) ∧
        (∀ i k : Fin n, -((k.val + 1 : ℝ) / n) ≤ α i k ∧ α i k ≤ 1 - (k.val + 1 : ℝ) / n) ∧ 0 ≤ θ :=
  Iff.rfl

/-- Variant of `\label{form:N_2}` using repaired quantile levels `(k.val : ℝ) / n` and dual bounds
`(k.val : ℝ) / n - 1 ≤ α i k ≤ (k.val : ℝ) / n` with `0 ≤ θ`, isolating only the sign flips
`+ ∑_{Δ⁻}` in `\label{cons:N_2_1}` and `- ∑_{Δ⁺}` in `\label{cons:N_2_2}`. -/
def IsN2SignOnlyFeasible {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (u v : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) (α : Fin n → Fin n → ℝ) : Prop :=
  θ = (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * (((k.val : ℝ) / n) *
        u i k + (1 - (k.val : ℝ) / n) * v i k)) +
      (∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * α i k * x i) +
      (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * x i) ∧
    θ = -(∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * (((k.val : ℝ) / n) *
          u i k + (1 - (k.val : ℝ) / n) * v i k)) -
        (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * α i k * x i) +
        (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * x i) ∧
    (∀ i k : Fin n, u i k - v i k + γ k = x i) ∧ (∀ k : Fin n, ∑ i : Fin n, α i k = 0) ∧
    (∀ i k : Fin n, 0 ≤ u i k ∧ 0 ≤ v i k) ∧
    (∀ i k : Fin n, (k.val : ℝ) / n - 1 ≤ α i k ∧ α i k ≤ (k.val : ℝ) / n) ∧ 0 ≤ θ

theorem isN2SignOnlyFeasible_def {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (u v : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) (α : Fin n → Fin n → ℝ) : IsN2SignOnlyFeasible x lam θ u v γ α =
      (θ = (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * (((k.val : ℝ) / n) *
            u i k + (1 - (k.val : ℝ) / n) * v i k)) +
          (∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * α i k * x i) +
          (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * x i) ∧
        θ = -(∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * (((k.val : ℝ) / n) *
              u i k + (1 - (k.val : ℝ) / n) * v i k)) -
            (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * α i k * x i) +
            (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * x i) ∧
        (∀ i k : Fin n, u i k - v i k + γ k = x i) ∧ (∀ k : Fin n, ∑ i : Fin n, α i k = 0) ∧
        (∀ i k : Fin n, 0 ≤ u i k ∧ 0 ≤ v i k) ∧
        (∀ i k : Fin n, (k.val : ℝ) / n - 1 ≤ α i k ∧ α i k ≤ (k.val : ℝ) / n) ∧ 0 ≤ θ) := rfl

@[simp, grind =]
theorem isN2SignOnlyFeasible_iff {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (u v : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) (α : Fin n → Fin n → ℝ) : IsN2SignOnlyFeasible x lam θ u v γ α ↔
      θ = (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * (((k.val : ℝ) / n) *
            u i k + (1 - (k.val : ℝ) / n) * v i k)) +
          (∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * α i k * x i) +
          (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * x i) ∧
        θ = -(∑ k ∈ negDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * (((k.val : ℝ) / n) *
              u i k + (1 - (k.val : ℝ) / n) * v i k)) -
            (∑ k ∈ posDeltaFinset lam, ∑ i : Fin n, |lDelta lam k| * α i k * x i) +
            (∑ k : Fin n, ∑ i : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * x i) ∧
        (∀ i k : Fin n, u i k - v i k + γ k = x i) ∧ (∀ k : Fin n, ∑ i : Fin n, α i k = 0) ∧
        (∀ i k : Fin n, 0 ≤ u i k ∧ 0 ≤ v i k) ∧
        (∀ i k : Fin n, (k.val : ℝ) / n - 1 ≤ α i k ∧ α i k ≤ (k.val : ℝ) / n) ∧ 0 ≤ θ := Iff.rfl

/-- On `x = ![1, 1]` and `lam = ![1 / 2, 1 / 2]`, every feasible `θ` under `IsN2PaperFeasible`
equals `1 / 2`, which is attained and differs from `lMeasure x lam = 1`. -/
theorem erratum_thr_nested2_paper_fin2 :
    let x : Fin 2 → ℝ := ![1, 1]
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    lMeasure x lam = 1 ∧
      (∀ θ u v γ α, IsN2PaperFeasible x lam θ u v γ α → θ = 1 / 2) ∧
      (∃ u v γ α, IsN2PaperFeasible x lam (1 / 2) u v γ α) ∧
      (1 / 2 : ℝ) ≠ lMeasure x lam := by
  intro x lam
  have hl : lMeasure x lam = 1 := by rw [lMeasure_fin2_of_monotone (by norm_num)]; norm_num
  rcases delta_mean_fin2 lam rfl with ⟨hd0, hd1, hpos, hneg⟩
  have hpin : ∀ θ u v γ α, IsN2PaperFeasible x lam θ u v γ α → θ = 1 / 2 := by
    intro θ u v γ α hfeas
    rcases (isN2PaperFeasible_iff x lam θ u v γ α).mp hfeas with ⟨_, hθ2, _, hα_sum, _, _, _⟩
    have hα0 := hα_sum 0; rw [Fin.sum_univ_two] at hα0
    rw [hpos, hneg, Finset.sum_empty, Finset.sum_singleton] at hθ2
    simp only [Fin.sum_univ_two, hd0, hd1, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat] at hθ2
    norm_num [x] at hθ2; linarith
  have hex : ∃ u v γ α, IsN2PaperFeasible x lam (1 / 2) u v γ α := by
    refine ⟨0, 0, fun _ ↦ 1, 0, ?_⟩
    rw [isN2PaperFeasible_iff, hpos, hneg]
    refine ⟨?_, ?_, fun i _ ↦ by fin_cases i <;> norm_num [x], fun _ ↦ by simp,
      fun _ _ ↦ by simp, fun _ k ↦ by fin_cases k <;> norm_num, by norm_num⟩
    · rw [Finset.sum_singleton, Finset.sum_empty]
      simp only [Fin.sum_univ_two, Pi.zero_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, hd0, hd1]; norm_num [x]
    · rw [Finset.sum_empty, Finset.sum_singleton]
      simp only [Fin.sum_univ_two, Pi.zero_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, hd0, hd1]; norm_num [x]
  exact ⟨hl, hpin, hex, by rw [hl]; norm_num⟩

/-- On `x = ![0, 3, 3]` and `lam = ![0, 0, 1]` (`lMeasure x lam = 3 ≥ 0`), isolating only the
`α`-sign flips in `IsN2SignOnlyFeasible` permits `θ = 4`, so minimizing `ρ x θ = -θ` attains
`-4 < -3 = nestedMeasure x lam ρ`. -/
theorem erratum_thr_nested2_sign_flip_fin3 :
    let x : Fin 3 → ℝ := ![0, 3, 3]
    let lam : Fin 3 → ℝ := ![0, 0, 1]
    let ρ : (Fin 3 → ℝ) → ℝ → ℝ := fun _ θ ↦ -θ
    lMeasure x lam = 3 ∧
      (∃ θ u v γ α, IsN2SignOnlyFeasible x lam θ u v γ α ∧ θ = 4 ∧
        ρ x θ < nestedMeasure x lam ρ) := by
  intro x lam ρ
  have hl : lMeasure x lam = 3 := by
    rw [lMeasure_fin3_of_monotone (by norm_num) (by norm_num)]; norm_num
  rcases delta_last_fin3 lam rfl with ⟨hd0, hd1, hd2, hpos, hneg⟩
  let u : Fin 3 → Fin 3 → ℝ := fun i k ↦ if k = 2 then (if i = 0 then 0 else 1) else x i
  let v : Fin 3 → Fin 3 → ℝ := fun i k ↦ if k = 2 then (if i = 0 then 2 else 0) else 0
  let γ : Fin 3 → ℝ := ![0, 0, 2]
  let α : Fin 3 → Fin 3 → ℝ := fun i k ↦ if k = 2 then (if i = 0 then 2 / 3 else -(1 / 3)) else 0
  refine ⟨hl, ⟨4, u, v, γ, α, ?_, rfl, ?_⟩⟩
  · rw [isN2SignOnlyFeasible_iff, hpos, hneg]
    refine ⟨?_, ?_, fun i k ↦ ?_, fun k ↦ ?_, fun i k ↦ ?_, fun i k ↦ ?_, by norm_num⟩
    · rw [Finset.sum_singleton, Finset.sum_empty]
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, hd0, hd1, hd2]; norm_num [u, v, x]
    · rw [Finset.sum_empty, Finset.sum_singleton]
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, hd0, hd1, hd2]; norm_num [α, x]
    · fin_cases i <;> fin_cases k <;> norm_num [u, v, γ, x]
    · (fin_cases k <;> simp [Fin.sum_univ_three, α]); norm_num
    · fin_cases i <;> fin_cases k <;> norm_num [u, v, x]
    · fin_cases i <;> fin_cases k <;> norm_num [α]
  · rw [nestedMeasure_def, hl]; dsimp [ρ]; norm_num

end N2Paper

/-! ### 4. Quadratic Measure Convexity Claim (`\label{sec:4}`) -/

section QConvexity

/-- `M = Matrix.diagonal ![4, 1]` is Hermitian and strictly positive definite, yet
`fun x : Fin 2 → ℝ ↦ qMeasure x M` is not convex on `Set.univ`: `qMeasure ![0, 2] M = 4`,
`qMeasure ![2, 0] M = 4`, and `qMeasure ![1, 1] M = 5`. -/
theorem erratum_qMeasure_posDef_not_convex :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    M.IsHermitian ∧ M.PosDef ∧
      qMeasure (![0, 2] : Fin 2 → ℝ) M = 4 ∧ qMeasure (![2, 0] : Fin 2 → ℝ) M = 4 ∧
      qMeasure (![1, 1] : Fin 2 → ℝ) M = 5 ∧
      ¬ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ qMeasure x M) := by
  intro M
  have hPosDef : M.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have h02 : qMeasure (![0, 2] : Fin 2 → ℝ) M = 4 := by
    rw [qMeasure_of_monotone (monotone_fin2 (by norm_num))]
    simp only [Fin.sum_univ_two, M, Matrix.diagonal_apply]; norm_num
  have h20 : qMeasure (![2, 0] : Fin 2 → ℝ) M = 4 := by
    rw [← show (![0, 2] : Fin 2 → ℝ) ∘ Equiv.swap 0 1 = ![2, 0] from by ext i; fin_cases i <;> simp,
      qMeasure_comp_perm, h02]
  have h11 : qMeasure (![1, 1] : Fin 2 → ℝ) M = 5 := by
    rw [qMeasure_of_monotone (monotone_fin2 (by norm_num))]
    simp only [Fin.sum_univ_two, M, Matrix.diagonal_apply]; norm_num
  refine ⟨hPosDef.isHermitian, hPosDef, h02, h20, h11, fun hconv ↦ ?_⟩
  have hmid : (1 / 2 : ℝ) • (![0, 2] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![2, 0] = ![1, 1] := by
    ext i; fin_cases i <;> norm_num
  have hjensen := hconv.2 (Set.mem_univ (![0, 2] : Fin 2 → ℝ)) (Set.mem_univ (![2, 0] : Fin 2 → ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hjensen; rw [hmid, h11, h02, h20] at hjensen; norm_num at hjensen

end QConvexity

/-! ### 5. Winsorized Variance Matrix (`\label{eq:win-variance}`) -/

section WinsorizedVariance

/-- Matrix `M` specified in the `(r, s)`-winsorized variance specification
(`\label{eq:win-variance}`), matching the printed `j = n - 1` off-diagonal case in 1-based
indexing. -/
noncomputable def winsorizedVariancePaperMatrix (n r s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    let i1 : ℤ := i.val + 1; let j1 : ℤ := j.val + 1
    let r1 : ℤ := (r : ℤ) + 1; let ns : ℤ := (n : ℤ) - s; let n1 : ℤ := (n : ℤ) - 1
    if i1 = r1 ∧ j1 = r1 then 1 + (r : ℝ) - ((r : ℝ) + 1) ^ 2 / n
    else if i1 = ns ∧ j1 = ns then 1 + (s : ℝ) - ((s : ℝ) + 1) ^ 2 / n
    else if r1 < i1 ∧ i1 = j1 ∧ j1 < ns then 1 - 1 / (n : ℝ)
    else if (i1 = r1 ∧ j1 = n1) ∨ (j1 = r1 ∧ i1 = n1) then -(((r : ℝ) * s + r + s + 1) / n)
    else if (i1 = r1 ∧ r1 < j1 ∧ j1 < ns) ∨ (j1 = r1 ∧ r1 < i1 ∧ i1 < ns) then -((r : ℝ) + 1) / n
    else if (i1 = ns ∧ r1 < j1 ∧ j1 < ns) ∨ (j1 = ns ∧ r1 < i1 ∧ i1 < ns) then -((s : ℝ) + 1) / n
    else if r1 < i1 ∧ i1 < ns ∧ r1 < j1 ∧ j1 < ns ∧ i1 ≠ j1 then -(1 / (n : ℝ)) else 0

theorem winsorizedVariancePaperMatrix_def (n r s : ℕ) :
    winsorizedVariancePaperMatrix n r s = Matrix.of (fun i j ↦
      let i1 : ℤ := i.val + 1; let j1 : ℤ := j.val + 1
      let r1 : ℤ := (r : ℤ) + 1; let ns : ℤ := (n : ℤ) - s; let n1 : ℤ := (n : ℤ) - 1
      if i1 = r1 ∧ j1 = r1 then 1 + (r : ℝ) - ((r : ℝ) + 1) ^ 2 / n
      else if i1 = ns ∧ j1 = ns then 1 + (s : ℝ) - ((s : ℝ) + 1) ^ 2 / n
      else if r1 < i1 ∧ i1 = j1 ∧ j1 < ns then 1 - 1 / (n : ℝ)
      else if (i1 = r1 ∧ j1 = n1) ∨ (j1 = r1 ∧ i1 = n1) then -(((r : ℝ) * s + r + s + 1) / n)
      else if (i1 = r1 ∧ r1 < j1 ∧ j1 < ns) ∨ (j1 = r1 ∧ r1 < i1 ∧ i1 < ns) then -((r : ℝ) + 1) / n
      else if (i1 = ns ∧ r1 < j1 ∧ j1 < ns) ∨ (j1 = ns ∧ r1 < i1 ∧ i1 < ns) then -((s : ℝ) + 1) / n
      else if r1 < i1 ∧ i1 < ns ∧ r1 < j1 ∧ j1 < ns ∧ i1 ≠ j1 then -(1 / (n : ℝ)) else 0) := rfl

@[simp, grind =]
theorem winsorizedVariancePaperMatrix_apply (n r s : ℕ) (i j : Fin n) :
    winsorizedVariancePaperMatrix n r s i j =
      let i1 : ℤ := i.val + 1; let j1 : ℤ := j.val + 1
      let r1 : ℤ := (r : ℤ) + 1; let ns : ℤ := (n : ℤ) - s; let n1 : ℤ := (n : ℤ) - 1
      if i1 = r1 ∧ j1 = r1 then 1 + (r : ℝ) - ((r : ℝ) + 1) ^ 2 / n
      else if i1 = ns ∧ j1 = ns then 1 + (s : ℝ) - ((s : ℝ) + 1) ^ 2 / n
      else if r1 < i1 ∧ i1 = j1 ∧ j1 < ns then 1 - 1 / (n : ℝ)
      else if (i1 = r1 ∧ j1 = n1) ∨ (j1 = r1 ∧ i1 = n1) then -(((r : ℝ) * s + r + s + 1) / n)
      else if (i1 = r1 ∧ r1 < j1 ∧ j1 < ns) ∨ (j1 = r1 ∧ r1 < i1 ∧ i1 < ns) then -((r : ℝ) + 1) / n
      else if (i1 = ns ∧ r1 < j1 ∧ j1 < ns) ∨ (j1 = ns ∧ r1 < i1 ∧ i1 < ns) then -((s : ℝ) + 1) / n
      else if r1 < i1 ∧ i1 < ns ∧ r1 < j1 ∧ j1 < ns ∧ i1 ≠ j1 then -(1 / (n : ℝ)) else 0 := rfl

/-- Target `(r, s)`-winsorized variance expression (`\label{eq:win-variance}`):
`r (x_{(r+1)} - W)^2 + ∑_{i=r+1}^{n-s} (x_{(i)} - W)^2 + s (x_{(n-s)} - W)^2`,
where `W = lMeasure x (winsorizedMeanWeights n r s)`. -/
noncomputable def winsorizedVarianceFormula {n : ℕ} (r s : ℕ) (x : Fin n → ℝ) : ℝ :=
  let w := lMeasure x (winsorizedMeanWeights n r s)
  (∑ k : Fin n with k.val = r, (r : ℝ) * (TauCeti.orderStatistic k x - w) ^ 2) +
    (∑ k : Fin n with r ≤ k.val ∧ k.val < n - s, (TauCeti.orderStatistic k x - w) ^ 2) +
    (∑ k : Fin n with k.val + 1 + s = n, (s : ℝ) * (TauCeti.orderStatistic k x - w) ^ 2)

theorem winsorizedVarianceFormula_def {n : ℕ} (r s : ℕ) (x : Fin n → ℝ) :
    winsorizedVarianceFormula r s x =
      let w := lMeasure x (winsorizedMeanWeights n r s)
      (∑ k : Fin n with k.val = r, (r : ℝ) * (TauCeti.orderStatistic k x - w) ^ 2) +
        (∑ k : Fin n with r ≤ k.val ∧ k.val < n - s, (TauCeti.orderStatistic k x - w) ^ 2) +
        (∑ k : Fin n with k.val + 1 + s = n, (s : ℝ) * (TauCeti.orderStatistic k x - w) ^ 2) :=
  rfl

/-- On `n = 6`, `r = 1`, `s = 2` (`r + s + 1 < 6`), and `x = ![0, 1, 2, 3, 4, 5]`,
`qMeasure x (winsorizedVariancePaperMatrix 6 1 2) = 17 / 6 ≠ 29 / 6`, where `29 / 6` is the
value of `winsorizedVarianceFormula 1 2 x`. -/
theorem erratum_winsorizedVariance_fin6 :
    let x : Fin 6 → ℝ := ![0, 1, 2, 3, 4, 5]
    qMeasure x (winsorizedVariancePaperMatrix 6 1 2) = 17 / 6 ∧
      winsorizedVarianceFormula 1 2 x = 29 / 6 ∧
      qMeasure x (winsorizedVariancePaperMatrix 6 1 2) ≠ winsorizedVarianceFormula 1 2 x := by
  intro x
  have hx : Monotone x := Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [x]
  have hos : ∀ k : Fin 6, TauCeti.orderStatistic k x = x k := orderStatistic_eq_of_monotone hx
  have hw : lMeasure x (winsorizedMeanWeights 6 1 2) = 13 / 6 := by
    rw [lMeasure_winsorizedMeanWeights (by omega), hos, hos, Finset.sum_filter]
    simp only [Fin.sum_univ_six, hos, x]; norm_num
  have hq : qMeasure x (winsorizedVariancePaperMatrix 6 1 2) = 17 / 6 := by
    rw [qMeasure_of_monotone hx]
    simp only [Fin.sum_univ_six, winsorizedVariancePaperMatrix_apply, x]; norm_num
  have hf : winsorizedVarianceFormula 1 2 x = 29 / 6 := by
    rw [winsorizedVarianceFormula_def]; dsimp only
    rw [hw, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    simp only [Fin.sum_univ_six, hos, x]; norm_num
  exact ⟨hq, hf, by rw [hq, hf]; norm_num⟩

end WinsorizedVariance

/-! ### 6. Mean Absolute Deviation Normalization and Table 1–2 Discrepancies -/

section TableAndMeanAD

/-- On `x = ![0, 2]` and `lam = ![1 / 2, 1 / 2]`, the mean absolute deviation around
`lMeasure x lam = 1` is `1`, whereas omitting the `1 / n` factor (`\label{cons:BL_2_0}`)
yields `2`. -/
theorem erratum_meanAD_missing_inv_n_fin2 :
    let x : Fin 2 → ℝ := ![0, 2]
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∑ i : Fin 2, |x i - lMeasure x lam|) / 2 = 1 ∧
      (∑ i : Fin 2, |x i - lMeasure x lam|) = 2 ∧
      (∑ i : Fin 2, |x i - lMeasure x lam|) / 2 ≠ ∑ i : Fin 2, |x i - lMeasure x lam| := by
  intro x lam
  have hl : lMeasure x lam = 1 := by rw [lMeasure_fin2_of_monotone (by norm_num)]; norm_num
  rw [hl, Fin.sum_univ_two]; norm_num [x]

/-- On `w = ![1, 0]` (`0 ≤ w i`, `∑ i, w i = 1`) and unsorted `x = ![10, 0]`,
`lMeasure x (weightedMeanWeights w) = 0 ≠ 10 = (∑ i, w i * x i) / (∑ i, w i)`. -/
theorem erratum_weightedMean_unsorted_fin2 :
    let w : Fin 2 → ℝ := ![1, 0]
    let x : Fin 2 → ℝ := ![10, 0]
    (∀ i : Fin 2, 0 ≤ w i) ∧ ∑ i : Fin 2, w i = 1 ∧
      lMeasure x (weightedMeanWeights w) = 0 ∧
      (∑ i : Fin 2, w i * x i) / (∑ i : Fin 2, w i) = 10 ∧
      lMeasure x (weightedMeanWeights w) ≠ (∑ i : Fin 2, w i * x i) / (∑ i : Fin 2, w i) := by
  intro w x
  have hperm : (![0, 10] : Fin 2 → ℝ) ∘ Equiv.swap 0 1 = x := by
    ext i; fin_cases i <;> simp [x]
  have hw0 : (∀ i : Fin 2, 0 ≤ w i) := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw1 : ∑ i : Fin 2, w i = 1 := by rw [Fin.sum_univ_two]; norm_num [w]
  have hl : lMeasure x (weightedMeanWeights w) = 0 := by
    rw [← hperm, lMeasure_comp_perm, lMeasure_of_monotone (monotone_fin2 (by norm_num)),
      Fin.sum_univ_two]
    simp only [weightedMeanWeights_apply, hw1, div_one, w]; norm_num
  have hwm : (∑ i : Fin 2, w i * x i) / (∑ i : Fin 2, w i) = 10 := by
    rw [hw1, div_one, Fin.sum_univ_two]; norm_num [w, x]
  exact ⟨hw0, hw1, hl, hwm, by rw [hl, hwm]; norm_num⟩

/-- On `x = ![1, 5]` with `r = 0 < 1 = s`, the literal expression `x_{(r)} - x_{(s)}` in
`\label{table:dispersion_lambdas}` evaluates to `-4`, whereas `lMeasure` with
`interquantileRangeWeights 2 r s` evaluates to `4`. -/
theorem erratum_table2_iqr_sign_fin2 :
    let x : Fin 2 → ℝ := ![1, 5]
    let r : Fin 2 := 0
    let s : Fin 2 := 1
    r < s ∧
      TauCeti.orderStatistic r x - TauCeti.orderStatistic s x = -4 ∧
      lMeasure x (interquantileRangeWeights 2 r s) = 4 ∧
      TauCeti.orderStatistic r x - TauCeti.orderStatistic s x ≠
        lMeasure x (interquantileRangeWeights 2 r s) := by
  intro x r s
  have hx : Monotone x := monotone_fin2 (by norm_num)
  have hrs : r < s := by decide
  have hdiff : TauCeti.orderStatistic r x - TauCeti.orderStatistic s x = -4 := by
    rw [orderStatistic_eq_of_monotone hx r, orderStatistic_eq_of_monotone hx s]; norm_num [x, r, s]
  have hl : lMeasure x (interquantileRangeWeights 2 r s) = 4 := by
    rw [lMeasure_interquantileRangeWeights hrs, orderStatistic_eq_of_monotone hx s,
      orderStatistic_eq_of_monotone hx r]; norm_num [x, r, s]
  exact ⟨hrs, hdiff, hl, by rw [hdiff, hl]; norm_num⟩

/-- On `n = 3`, `r = 1`, `s = 1`, and `x = ![1, 2, 10]`, the Table 1 expression
`(1 / r) ∑_{i=1}^r x_{(i)} + (1 / s) ∑_{i=n-s}^n x_{(i)}` includes `x_{(2)} = 2` (yielding `13`),
whereas `lMeasure x (midMeanWeights 3 1 1) = 11`. -/
theorem erratum_table1_midMean_fin3 :
    let x : Fin 3 → ℝ := ![1, 2, 10]
    (∑ k : Fin 3 with k.val + 1 ≤ 1, TauCeti.orderStatistic k x) / 1 +
      (∑ k : Fin 3 with 3 - 1 ≤ k.val + 1, TauCeti.orderStatistic k x) / 1 = 13 ∧
      lMeasure x (midMeanWeights 3 1 1) = 11 ∧
      (∑ k : Fin 3 with k.val + 1 ≤ 1, TauCeti.orderStatistic k x) / 1 +
        (∑ k : Fin 3 with 3 - 1 ≤ k.val + 1, TauCeti.orderStatistic k x) / 1 ≠
        lMeasure x (midMeanWeights 3 1 1) := by
  intro x
  have hx : Monotone x := Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [x]
  have hos : ∀ k : Fin 3, TauCeti.orderStatistic k x = x k := orderStatistic_eq_of_monotone hx
  have hlhs : (∑ k : Fin 3 with k.val + 1 ≤ 1, TauCeti.orderStatistic k x) / 1 +
      (∑ k : Fin 3 with 3 - 1 ≤ k.val + 1, TauCeti.orderStatistic k x) / 1 = 13 := by
    simp only [Finset.sum_filter, Fin.sum_univ_three, hos]; norm_num [x]
  have hrhs : lMeasure x (midMeanWeights 3 1 1) = 11 := by
    rw [lMeasure_midMeanWeights (by omega) (by omega) (by omega)]
    simp only [Finset.sum_filter, Fin.sum_univ_three, hos]; norm_num [x]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end TableAndMeanAD

end Papers.arxiv_2503_18097
