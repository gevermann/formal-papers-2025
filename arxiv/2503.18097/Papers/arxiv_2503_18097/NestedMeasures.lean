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

public import Papers.arxiv_2503_18097.LinearMeasures

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nested Ordered Measures: Single-Level KKT Reformulations and `MeanAD` Formulations

Formalization of Section 3.2 of `arXiv:2503.18097`: single-level KKT reformulations of
`nestedMeasure x lam ρ` via the `k`-sum primal-dual system (`IsN1RepairedFeasible`,
`\label{thr:nested-1}`, `\label{form:N_1}`) and the repaired 0-indexed `τ`-quantile primal-dual
system (`IsN2RepairedFeasible`, `\label{thr:nested-2}`, `\label{form:N_2}`), together with the
Special Ordered Set of type 1 (`IsSOS1Pair`) bilevel and single-level characterizations of mean
absolute deviation around a nested `lMeasure` (`meanAD`, `\label{form:bilevel_2}`), median
absolute deviation around a nested `lMeasure` (`medianAD`), and non-vacuity benchmarks on `Fin 3`.

## Main declarations

- **Single-level `k`-sum KKT formulation (`\label{thr:nested-1}`, `\label{form:N_1}`)**:
  `IsN1RepairedFeasible`, `isN1RepairedFeasible_def`, `isN1RepairedFeasible_iff`,
  `IsN1RepairedFeasible.theta_eq_lMeasure`, `exists_isN1RepairedFeasible`, `isLeast_n1Repaired`,
  `isLeast_n1Repaired_nonneg`.
- **Single-level quantile KKT formulation (`\label{thr:nested-2}`, `\label{form:N_2}`)**:
  `IsN2RepairedFeasible`, `isN2RepairedFeasible_def`, `isN2RepairedFeasible_iff`,
  `IsN2RepairedFeasible.theta_eq_lMeasure`, `exists_isN2RepairedFeasible`, `isLeast_n2Repaired`,
  `isLeast_n2Repaired_nonneg`.
- **Mean & median absolute deviation (`Example 1`, `\label{form:bilevel_2}`)**: `meanAD`,
  `meanAD_def`, `meanAD_nonneg`, `meanAD_comp_perm`, `meanAD_eq_nestedMeasure`,
  `meanAD_meanWeights`, `sumAbsDevLoss`, `meanAbsDevLoss`, `medianAD`, `medianAD_def`,
  `medianAD_nonneg`, `medianAD_comp_perm`, `medianAD_eq_nestedMeasure`, `medianAD_meanWeights`,
  `IsSOS1Pair`, `IsMeanADSOS1Feasible`, `meanADSOS1Obj`, `isLeast_meanADSOS1_bilevel`,
  `isLeast_meanADSOS1_n1`, `isLeast_meanADSOS1_n2`.
- **Generic embedded-measure lifting**: `isLeast_embedded_measure_iff`,
  `isLeast_embedded_measure_iff₂`.
- **Non-vacuity benchmark on `Fin 3`**: `nested_fin3_benchmark`.

## Source correspondence

Formalized from Victor Blanco, Miguel A. Pozo, Justo Puerto, Alberto Torrejon,
*Linear, nested, and quadratic ordered measures: Computation and incorporation into optimization
problems* (`arXiv:2503.18097`), inside `namespace Papers.«arxiv-2503.18097»`:
- Section 2 (`\label{table:dispersion_lambdas}`): `meanAD`, `medianAD`, `meanAD_meanWeights`,
  `medianAD_meanWeights`.
- Section 3.2 (`\label{thr:nested-1}`, `\label{form:N_1}`, `\label{thr:nested-2}`,
  `\label{form:N_2}`, `Example 1`, `\label{form:bilevel_2}`): `IsN1RepairedFeasible`,
  `isLeast_n1Repaired`, `IsN2RepairedFeasible`, `isLeast_n2Repaired`, `IsSOS1Pair`,
  `IsMeanADSOS1Feasible`, `isLeast_meanADSOS1_bilevel`, `isLeast_meanADSOS1_n1`,
  `isLeast_meanADSOS1_n2`.
-/

@[expose] public section

namespace Papers.arxiv_2503_18097

open Finset

/-! ### 0. Shared Weight-Splitting Helpers -/

section Helpers

private lemma sum_lDelta_mul_eq_pos_neg {n : ℕ} (lam f : Fin n → ℝ) :
    ∑ k : Fin n, lDelta lam k * f k =
      ∑ k ∈ posDeltaFinset lam, lDelta lam k * f k +
        ∑ k ∈ negDeltaFinset lam, lDelta lam k * f k := by
  rw [← Finset.sum_union (disjoint_posDeltaFinset_negDeltaFinset lam)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
  simp only [Finset.mem_union, mem_posDeltaFinset_iff, mem_negDeltaFinset_iff, not_or, not_lt]
    at hk
  rw [le_antisymm hk.1 hk.2, zero_mul]

private lemma sum_posDelta_abs_mul {n : ℕ} (lam f : Fin n → ℝ) :
    ∑ k ∈ posDeltaFinset lam, |lDelta lam k| * f k =
      ∑ k ∈ posDeltaFinset lam, lDelta lam k * f k :=
  Finset.sum_congr rfl fun k hk ↦ by rw [abs_of_pos (mem_posDeltaFinset_iff.mp hk)]

private lemma sum_negDelta_abs_mul' {n : ℕ} (lam f : Fin n → ℝ) :
    ∑ k ∈ negDeltaFinset lam, |lDelta lam k| * f k =
      -∑ k ∈ negDeltaFinset lam, lDelta lam k * f k := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [abs_of_neg (mem_negDeltaFinset_iff.mp hk)]; ring

private lemma lMeasure_eq_pos_sub_neg_abs {n : ℕ} (x lam : Fin n → ℝ) :
    lMeasure x lam =
      (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * kSum k x) -
        ∑ k ∈ negDeltaFinset lam, |lDelta lam k| * kSum k x := by
  rw [lMeasure_eq_sum_lDelta_mul_kSum, sum_lDelta_mul_eq_pos_neg, sum_posDelta_abs_mul,
    sum_negDelta_abs_mul', sub_eq_add_neg, neg_neg]

private lemma lMeasure_eq_quantile_abs_split {n : ℕ} (x lam : Fin n → ℝ) :
    lMeasure x lam =
      (∑ k ∈ posDeltaFinset lam,
          |lDelta lam k| * (kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i)) -
        (∑ k ∈ negDeltaFinset lam,
          |lDelta lam k| * (kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i)) +
        l3ConstRepaired x lam := by
  have hconst : l3ConstRepaired x lam =
      (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * ((1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i)) -
        ∑ k ∈ negDeltaFinset lam, |lDelta lam k| * ((1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i) := by
    rw [l3ConstRepaired_def]
    calc ∑ k : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i
        = ∑ k : Fin n, lDelta lam k * ((1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i) :=
          Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
      _ = (∑ k ∈ posDeltaFinset lam,
            lDelta lam k * ((1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i)) +
          ∑ k ∈ negDeltaFinset lam,
            lDelta lam k * ((1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i) :=
          sum_lDelta_mul_eq_pos_neg _ _
      _ = _ := by rw [← sum_posDelta_abs_mul, sum_negDelta_abs_mul', sub_eq_add_neg, neg_neg]
  rw [lMeasure_eq_pos_sub_neg_abs, hconst]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

end Helpers

/-! ### 1. Single-Level `k`-Sum KKT Reformulation (`\label{thr:nested-1}`, `\label{form:N_1}`) -/

section NestedKSumFormulation

/-- Feasibility predicate for the repaired single-level KKT reformulation (`\label{form:N_1}`,
`\label{cons:N_1_1}`–`\label{cons:N_1_6}` without restricting `0 ≤ θ`): equates `θ` simultaneously
to the primal-dual `Δ⁺`/`Δ⁻` `k`-sum upper and lower bounds over `IsKSumPrimalFeasible` and
`IsKSumDualFeasible` across all `k : Fin n`. -/
def IsN1RepairedFeasible {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (t : Fin n → ℝ)
    (v d : Fin n → Fin n → ℝ) : Prop :=
  θ = (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * kSumPrimalObj k (t k) (fun i ↦ v i k)) -
        (∑ k ∈ negDeltaFinset lam, |lDelta lam k| * kSumDualObj x (fun i ↦ d i k)) ∧
    θ = -(∑ k ∈ negDeltaFinset lam, |lDelta lam k| * kSumPrimalObj k (t k) (fun i ↦ v i k)) +
        (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * kSumDualObj x (fun i ↦ d i k)) ∧
    (∀ k : Fin n, IsKSumPrimalFeasible x (t k) (fun i ↦ v i k)) ∧
    (∀ k : Fin n, IsKSumDualFeasible k (fun i ↦ d i k))

theorem isN1RepairedFeasible_def {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (t : Fin n → ℝ)
    (v d : Fin n → Fin n → ℝ) :
    IsN1RepairedFeasible x lam θ t v d =
      (θ = (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * kSumPrimalObj k (t k) (fun i ↦ v i k)) -
            (∑ k ∈ negDeltaFinset lam, |lDelta lam k| * kSumDualObj x (fun i ↦ d i k)) ∧
        θ = -(∑ k ∈ negDeltaFinset lam, |lDelta lam k| * kSumPrimalObj k (t k) (fun i ↦ v i k)) +
            (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * kSumDualObj x (fun i ↦ d i k)) ∧
        (∀ k : Fin n, IsKSumPrimalFeasible x (t k) (fun i ↦ v i k)) ∧
        (∀ k : Fin n, IsKSumDualFeasible k (fun i ↦ d i k))) :=
  rfl

@[simp, grind =]
theorem isN1RepairedFeasible_iff {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (t : Fin n → ℝ)
    (v d : Fin n → Fin n → ℝ) :
    IsN1RepairedFeasible x lam θ t v d ↔
      θ = (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * kSumPrimalObj k (t k) (fun i ↦ v i k)) -
            (∑ k ∈ negDeltaFinset lam, |lDelta lam k| * kSumDualObj x (fun i ↦ d i k)) ∧
        θ = -(∑ k ∈ negDeltaFinset lam, |lDelta lam k| * kSumPrimalObj k (t k) (fun i ↦ v i k)) +
            (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * kSumDualObj x (fun i ↦ d i k)) ∧
        (∀ k : Fin n, IsKSumPrimalFeasible x (t k) (fun i ↦ v i k)) ∧
        (∀ k : Fin n, IsKSumDualFeasible k (fun i ↦ d i k)) :=
  Iff.rfl

/-- Every feasible tuple `(θ, t, v, d)` for `IsN1RepairedFeasible x lam` pins `θ` to
`lMeasure x lam`. -/
theorem IsN1RepairedFeasible.theta_eq_lMeasure {n : ℕ} {x lam : Fin n → ℝ} {θ : ℝ}
    {t : Fin n → ℝ} {v d : Fin n → Fin n → ℝ} (h : IsN1RepairedFeasible x lam θ t v d) :
    θ = lMeasure x lam := by
  rcases h with ⟨hθ1, hθ2, hp, hd⟩
  have hprimal : ∀ k : Fin n, kSum k x ≤ kSumPrimalObj k (t k) (fun i ↦ v i k) :=
    fun k ↦ (isLeast_kSumPrimalObj k x).2 ⟨t k, fun i ↦ v i k, hp k, rfl⟩
  have hdual : ∀ k : Fin n, kSumDualObj x (fun i ↦ d i k) ≤ kSum k x :=
    fun k ↦ (isGreatest_kSumDualObj k x).2 ⟨fun i ↦ d i k, hd k, rfl⟩
  have hle1 : lMeasure x lam ≤ θ := by
    rw [lMeasure_eq_pos_sub_neg_abs, hθ1]
    exact sub_le_sub
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hprimal k) (abs_nonneg _))
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hdual k) (abs_nonneg _))
  have hle2 : θ ≤ lMeasure x lam := by
    rw [lMeasure_eq_pos_sub_neg_abs, hθ2, sub_eq_add_neg, add_comm]
    exact add_le_add
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hdual k) (abs_nonneg _))
      (neg_le_neg (Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hprimal k) (abs_nonneg _)))
  exact le_antisymm hle2 hle1

/-- Explicit feasible witness for `IsN1RepairedFeasible x lam` achieving `θ = lMeasure x lam`. -/
theorem exists_isN1RepairedFeasible {n : ℕ} (x lam : Fin n → ℝ) :
    ∃ t v d, IsN1RepairedFeasible x lam (lMeasure x lam) t v d := by
  classical
  choose t v hp_feas hp_eq using fun k : Fin n ↦
    ((isLeast_kSumPrimalObj k x).1 :
      ∃ t' v', IsKSumPrimalFeasible x t' v' ∧ kSum k x = kSumPrimalObj k t' v')
  choose d hd_feas hd_eq using fun k : Fin n ↦
    ((isGreatest_kSumDualObj k x).1 :
      ∃ d', IsKSumDualFeasible k d' ∧ kSum k x = kSumDualObj x d')
  refine ⟨t, fun i k ↦ v k i, fun i k ↦ d k i, ?_, ?_, hp_feas, hd_feas⟩
  · rw [lMeasure_eq_pos_sub_neg_abs]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← hp_eq k]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← hd_eq k]
  · rw [lMeasure_eq_pos_sub_neg_abs, sub_eq_add_neg, add_comm]
    congr 1
    · exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by rw [← hp_eq k])
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← hd_eq k]

/-- Single-level `k`-sum KKT characterization of `nestedMeasure x lam ρ`
(`\label{thr:nested-1}`, `\label{form:N_1}` repaired without `0 ≤ θ`). -/
theorem isLeast_n1Repaired {n : ℕ} (x lam : Fin n → ℝ) (ρ : (Fin n → ℝ) → ℝ → ℝ) :
    IsLeast {r | ∃ θ t v d, IsN1RepairedFeasible x lam θ t v d ∧ r = ρ x θ}
      (nestedMeasure x lam ρ) := by
  obtain ⟨t, v, d, hfeas⟩ := exists_isN1RepairedFeasible x lam
  refine ⟨⟨lMeasure x lam, t, v, d, hfeas, rfl⟩, ?_⟩
  rintro r ⟨θ, t', v', d', hfeas', rfl⟩
  rw [hfeas'.theta_eq_lMeasure, nestedMeasure_def]

/-- When `0 ≤ lMeasure x lam`, imposing the additional nonnegativity constraint `0 ≤ θ`
(`\label{cons:N_1_7}`) preserves exact attainment of `nestedMeasure x lam ρ`. -/
theorem isLeast_n1Repaired_nonneg {n : ℕ} {x lam : Fin n → ℝ} (hx : 0 ≤ lMeasure x lam)
    (ρ : (Fin n → ℝ) → ℝ → ℝ) :
    IsLeast {r | ∃ θ t v d, 0 ≤ θ ∧ IsN1RepairedFeasible x lam θ t v d ∧ r = ρ x θ}
      (nestedMeasure x lam ρ) := by
  obtain ⟨t, v, d, hfeas⟩ := exists_isN1RepairedFeasible x lam
  refine ⟨⟨lMeasure x lam, t, v, d, hx, hfeas, rfl⟩, ?_⟩
  rintro r ⟨θ, t', v', d', _, hfeas', rfl⟩
  rw [hfeas'.theta_eq_lMeasure, nestedMeasure_def]

end NestedKSumFormulation

/-! ### 2. Single-Level Quantile KKT Reformulation (`\label{thr:nested-2}`, `\label{form:N_2}`) -/

section NestedQuantileFormulation

/-- Feasibility predicate for the repaired single-level KKT reformulation via 0-indexed
`τ_k = k.val / n` quantiles (`\label{form:N_2}` repaired with `τ_k = k.val / n`,
`τ_k - 1 ≤ α i k ≤ τ_k`, corrected `α`-signs, and unrestricted `θ : ℝ`). -/
def IsN2RepairedFeasible {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (u v : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) (α : Fin n → Fin n → ℝ) : Prop :=
  θ = (∑ k ∈ posDeltaFinset lam,
          |lDelta lam k| * quantilePrimalObj ((k.val : ℝ) / n) (fun i ↦ u i k) (fun i ↦ v i k)) -
        (∑ k ∈ negDeltaFinset lam, |lDelta lam k| * quantileDualObj x (fun i ↦ α i k)) +
        l3ConstRepaired x lam ∧
    θ = -(∑ k ∈ negDeltaFinset lam,
          |lDelta lam k| * quantilePrimalObj ((k.val : ℝ) / n) (fun i ↦ u i k) (fun i ↦ v i k)) +
        (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * quantileDualObj x (fun i ↦ α i k)) +
        l3ConstRepaired x lam ∧
    (∀ k : Fin n, IsQuantilePrimalFeasible x (fun i ↦ u i k) (fun i ↦ v i k) (γ k)) ∧
    (∀ k : Fin n, IsQuantileDualFeasible ((k.val : ℝ) / n) (fun i ↦ α i k))

theorem isN2RepairedFeasible_def {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (u v : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) (α : Fin n → Fin n → ℝ) :
    IsN2RepairedFeasible x lam θ u v γ α =
      (θ = (∑ k ∈ posDeltaFinset lam,
              |lDelta lam k| *
                quantilePrimalObj ((k.val : ℝ) / n) (fun i ↦ u i k) (fun i ↦ v i k)) -
            (∑ k ∈ negDeltaFinset lam, |lDelta lam k| * quantileDualObj x (fun i ↦ α i k)) +
            l3ConstRepaired x lam ∧
        θ = -(∑ k ∈ negDeltaFinset lam,
              |lDelta lam k| *
                quantilePrimalObj ((k.val : ℝ) / n) (fun i ↦ u i k) (fun i ↦ v i k)) +
            (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * quantileDualObj x (fun i ↦ α i k)) +
            l3ConstRepaired x lam ∧
        (∀ k : Fin n, IsQuantilePrimalFeasible x (fun i ↦ u i k) (fun i ↦ v i k) (γ k)) ∧
        (∀ k : Fin n, IsQuantileDualFeasible ((k.val : ℝ) / n) (fun i ↦ α i k))) :=
  rfl

@[simp, grind =]
theorem isN2RepairedFeasible_iff {n : ℕ} (x lam : Fin n → ℝ) (θ : ℝ) (u v : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) (α : Fin n → Fin n → ℝ) :
    IsN2RepairedFeasible x lam θ u v γ α ↔
      θ = (∑ k ∈ posDeltaFinset lam,
              |lDelta lam k| *
                quantilePrimalObj ((k.val : ℝ) / n) (fun i ↦ u i k) (fun i ↦ v i k)) -
            (∑ k ∈ negDeltaFinset lam, |lDelta lam k| * quantileDualObj x (fun i ↦ α i k)) +
            l3ConstRepaired x lam ∧
        θ = -(∑ k ∈ negDeltaFinset lam,
              |lDelta lam k| *
                quantilePrimalObj ((k.val : ℝ) / n) (fun i ↦ u i k) (fun i ↦ v i k)) +
            (∑ k ∈ posDeltaFinset lam, |lDelta lam k| * quantileDualObj x (fun i ↦ α i k)) +
            l3ConstRepaired x lam ∧
        (∀ k : Fin n, IsQuantilePrimalFeasible x (fun i ↦ u i k) (fun i ↦ v i k) (γ k)) ∧
        (∀ k : Fin n, IsQuantileDualFeasible ((k.val : ℝ) / n) (fun i ↦ α i k)) :=
  Iff.rfl

/-- Every feasible tuple `(θ, u, v, γ, α)` for `IsN2RepairedFeasible x lam` pins `θ` to
`lMeasure x lam`. -/
theorem IsN2RepairedFeasible.theta_eq_lMeasure {n : ℕ} {x lam : Fin n → ℝ} {θ : ℝ}
    {u v : Fin n → Fin n → ℝ} {γ : Fin n → ℝ} {α : Fin n → Fin n → ℝ}
    (h : IsN2RepairedFeasible x lam θ u v γ α) : θ = lMeasure x lam := by
  rcases h with ⟨hθ1, hθ2, hp, hd⟩
  have hprimal : ∀ k : Fin n,
      kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i ≤
        quantilePrimalObj ((k.val : ℝ) / n) (fun i ↦ u i k) (fun i ↦ v i k) :=
    fun k ↦ (isLeast_quantilePrimalObj_k k x).2
      ⟨fun i ↦ u i k, fun i ↦ v i k, γ k, hp k, rfl⟩
  have hdual : ∀ k : Fin n,
      quantileDualObj x (fun i ↦ α i k) ≤
        kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i :=
    fun k ↦ (isGreatest_quantileDualObj_k k x).2 ⟨fun i ↦ α i k, hd k, rfl⟩
  have hle1 : lMeasure x lam ≤ θ := by
    rw [lMeasure_eq_quantile_abs_split, hθ1]
    exact add_le_add (sub_le_sub
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hprimal k) (abs_nonneg _))
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hdual k) (abs_nonneg _))) le_rfl
  have hle2 : θ ≤ lMeasure x lam := by
    rw [lMeasure_eq_quantile_abs_split, hθ2]
    have h1 : ∑ k ∈ posDeltaFinset lam, |lDelta lam k| * quantileDualObj x (fun i ↦ α i k) ≤
        ∑ k ∈ posDeltaFinset lam,
          |lDelta lam k| * (kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hdual k) (abs_nonneg _)
    have h2 : ∑ k ∈ negDeltaFinset lam,
          |lDelta lam k| * (kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i) ≤
        ∑ k ∈ negDeltaFinset lam,
          |lDelta lam k| * quantilePrimalObj ((k.val : ℝ) / n) (fun i ↦ u i k) (fun i ↦ v i k) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hprimal k) (abs_nonneg _)
    linarith
  exact le_antisymm hle2 hle1

/-- Explicit feasible witness for `IsN2RepairedFeasible x lam` achieving `θ = lMeasure x lam`. -/
theorem exists_isN2RepairedFeasible {n : ℕ} (x lam : Fin n → ℝ) :
    ∃ u v γ α, IsN2RepairedFeasible x lam (lMeasure x lam) u v γ α := by
  classical
  choose u v γ hp_feas hp_eq using fun k : Fin n ↦
    ((isLeast_quantilePrimalObj_k k x).1 :
      ∃ u' v' γ', IsQuantilePrimalFeasible x u' v' γ' ∧
        kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i =
          quantilePrimalObj ((k.val : ℝ) / n) u' v')
  choose α hd_feas hd_eq using fun k : Fin n ↦
    ((isGreatest_quantileDualObj_k k x).1 :
      ∃ α', IsQuantileDualFeasible ((k.val : ℝ) / n) α' ∧
        kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i = quantileDualObj x α')
  refine ⟨fun i k ↦ u k i, fun i k ↦ v k i, γ, fun i k ↦ α k i, ?_, ?_, hp_feas, hd_feas⟩
  · rw [lMeasure_eq_quantile_abs_split]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← hp_eq k]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← hd_eq k]
  · rw [lMeasure_eq_quantile_abs_split, sub_eq_add_neg]
    congr 1; rw [add_comm]; congr 1
    · exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by rw [← hp_eq k])
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← hd_eq k]

/-- Single-level quantile KKT characterization of `nestedMeasure x lam ρ`
(`\label{thr:nested-2}`, `\label{form:N_2}` repaired). -/
theorem isLeast_n2Repaired {n : ℕ} (x lam : Fin n → ℝ) (ρ : (Fin n → ℝ) → ℝ → ℝ) :
    IsLeast {r | ∃ θ u v γ α, IsN2RepairedFeasible x lam θ u v γ α ∧ r = ρ x θ}
      (nestedMeasure x lam ρ) := by
  obtain ⟨u, v, γ, α, hfeas⟩ := exists_isN2RepairedFeasible x lam
  refine ⟨⟨lMeasure x lam, u, v, γ, α, hfeas, rfl⟩, ?_⟩
  rintro r ⟨θ, u', v', γ', α', hfeas', rfl⟩
  rw [hfeas'.theta_eq_lMeasure, nestedMeasure_def]

/-- When `0 ≤ lMeasure x lam`, imposing `0 ≤ θ` (`\label{cons:N_2_7}`) preserves exact attainment
of `nestedMeasure x lam ρ`. -/
theorem isLeast_n2Repaired_nonneg {n : ℕ} {x lam : Fin n → ℝ} (hx : 0 ≤ lMeasure x lam)
    (ρ : (Fin n → ℝ) → ℝ → ℝ) :
    IsLeast {r | ∃ θ u v γ α, 0 ≤ θ ∧ IsN2RepairedFeasible x lam θ u v γ α ∧ r = ρ x θ}
      (nestedMeasure x lam ρ) := by
  obtain ⟨u, v, γ, α, hfeas⟩ := exists_isN2RepairedFeasible x lam
  refine ⟨⟨lMeasure x lam, u, v, γ, α, hx, hfeas, rfl⟩, ?_⟩
  rintro r ⟨θ, u', v', γ', α', _, hfeas', rfl⟩
  rw [hfeas'.theta_eq_lMeasure, nestedMeasure_def]

end NestedQuantileFormulation

/-! ### 3. Mean and Median Absolute Deviation and SOS1 Formulations (`\label{form:bilevel_2}`) -/

section MeanAndMedianAD

/-- Mean absolute deviation of `x : Fin n → ℝ` around the location measure `lMeasure x lam`:
`(∑ i, |x i - lMeasure x lam|) / n` (`Example 1`, `\label{table:dispersion_lambdas}`). -/
noncomputable def meanAD {n : ℕ} (x lam : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |x i - lMeasure x lam|) / n

theorem meanAD_def {n : ℕ} (x lam : Fin n → ℝ) :
    meanAD x lam = (∑ i : Fin n, |x i - lMeasure x lam|) / n := rfl

/-- `meanAD x lam` is nonnegative. -/
theorem meanAD_nonneg {n : ℕ} (x lam : Fin n → ℝ) : 0 ≤ meanAD x lam :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg n)

/-- `meanAD` is invariant under coordinate permutations of `x`. -/
@[simp, grind =]
theorem meanAD_comp_perm {n : ℕ} (x lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    meanAD (x ∘ σ) lam = meanAD x lam := by
  rw [meanAD_def, meanAD_def, lMeasure_comp_perm]
  simp only [Function.comp_apply]
  rw [σ.sum_comp Finset.univ (fun i ↦ |x i - lMeasure x lam|) (by simp)]

/-- Sum of absolute deviations loss `ρ(x, θ) = ∑ i, |x i - θ|` (`Example 1`). -/
def sumAbsDevLoss {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∑ i : Fin n, |x i - θ|

theorem sumAbsDevLoss_def {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) :
    sumAbsDevLoss x θ = ∑ i : Fin n, |x i - θ| := rfl

/-- Normalized mean absolute deviation loss `ρ(x, θ) = (∑ i, |x i - θ|) / n`. -/
noncomputable def meanAbsDevLoss {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) : ℝ :=
  (∑ i : Fin n, |x i - θ|) / n

theorem meanAbsDevLoss_def {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) :
    meanAbsDevLoss x θ = (∑ i : Fin n, |x i - θ|) / n := rfl

/-- Expresses `meanAD x lam` as a nested ordered measure `nestedMeasure x lam meanAbsDevLoss`. -/
theorem meanAD_eq_nestedMeasure {n : ℕ} (x lam : Fin n → ℝ) :
    meanAD x lam = nestedMeasure x lam meanAbsDevLoss := rfl

/-- Median absolute deviation around the nested location measure `lMeasure x lam`:
`lMeasure (fun i ↦ |x i - lMeasure x lam|) (medianWeights n)`
(`\label{table:dispersion_lambdas}`). -/
noncomputable def medianAD {n : ℕ} (x lam : Fin n → ℝ) : ℝ :=
  lMeasure (fun i ↦ |x i - lMeasure x lam|) (medianWeights n)

theorem medianAD_def {n : ℕ} (x lam : Fin n → ℝ) :
    medianAD x lam = lMeasure (fun i ↦ |x i - lMeasure x lam|) (medianWeights n) := rfl

/-- `medianAD x lam` is nonnegative. -/
theorem medianAD_nonneg {n : ℕ} (x lam : Fin n → ℝ) : 0 ≤ medianAD x lam := by
  rw [medianAD_def, lMeasure_def]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ ?_
  · rw [medianWeights_apply]
    split_ifs <;> norm_num
  · rw [TauCeti.orderStatistic_def]
    exact abs_nonneg _

/-- `medianAD` is invariant under coordinate permutations of `x`. -/
@[simp, grind =]
theorem medianAD_comp_perm {n : ℕ} (x lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    medianAD (x ∘ σ) lam = medianAD x lam := by
  rw [medianAD_def, medianAD_def, lMeasure_comp_perm]
  exact lMeasure_comp_perm (fun i ↦ |x i - lMeasure x lam|) (medianWeights n) σ

/-- Expresses `medianAD x lam` as a nested ordered measure. -/
theorem medianAD_eq_nestedMeasure {n : ℕ} (x lam : Fin n → ℝ) :
    medianAD x lam =
      nestedMeasure x lam (fun y θ ↦ lMeasure (fun i ↦ |y i - θ|) (medianWeights n)) :=
  rfl

/-- Special Ordered Set of type 1 (`SOS1`) complementarity constraint between a pair `(a, b)`:
at most one variable is nonzero (`a * b = 0`, `\label{cons:BL_2_4}`). -/
def IsSOS1Pair (a b : ℝ) : Prop := a * b = 0

theorem isSOS1Pair_def (a b : ℝ) : IsSOS1Pair a b = (a * b = 0) := rfl

@[simp, grind =]
theorem isSOS1Pair_iff (a b : ℝ) : IsSOS1Pair a b ↔ a * b = 0 := Iff.rfl

/-- Under `0 ≤ a`, `0 ≤ b`, and `IsSOS1Pair a b`, the nonnegative difference `a - b = z` forces
`a + b = |z|`. -/
theorem add_eq_abs_of_nonneg_sub_isSOS1Pair {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsub : a - b = z) (hsos : IsSOS1Pair a b) : a + b = |z| := by
  rcases mul_eq_zero.mp hsos with rfl | rfl
  · rw [zero_sub] at hsub; subst hsub; simp [abs_of_nonneg hb]
  · rw [sub_zero] at hsub; subst hsub; simp [abs_of_nonneg ha]

/-- Feasibility predicate for the `SOS1` absolute-deviation constraints
(`\label{cons:BL_2_1}`–`\label{cons:BL_2_4}`): `rPos i - rNeg i = x i - θ`, `0 ≤ rPos i`,
`0 ≤ rNeg i`, and `IsSOS1Pair (rPos i) (rNeg i)`. -/
def IsMeanADSOS1Feasible {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) (rPos rNeg : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, rPos i - rNeg i = x i - θ) ∧
    (∀ i : Fin n, 0 ≤ rPos i ∧ 0 ≤ rNeg i) ∧
    (∀ i : Fin n, IsSOS1Pair (rPos i) (rNeg i))

theorem isMeanADSOS1Feasible_def {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) (rPos rNeg : Fin n → ℝ) :
    IsMeanADSOS1Feasible x θ rPos rNeg =
      ((∀ i : Fin n, rPos i - rNeg i = x i - θ) ∧
        (∀ i : Fin n, 0 ≤ rPos i ∧ 0 ≤ rNeg i) ∧
        (∀ i : Fin n, IsSOS1Pair (rPos i) (rNeg i))) := rfl

@[simp, grind =]
theorem isMeanADSOS1Feasible_iff {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) (rPos rNeg : Fin n → ℝ) :
    IsMeanADSOS1Feasible x θ rPos rNeg ↔
      (∀ i : Fin n, rPos i - rNeg i = x i - θ) ∧
        (∀ i : Fin n, 0 ≤ rPos i ∧ 0 ≤ rNeg i) ∧
        (∀ i : Fin n, IsSOS1Pair (rPos i) (rNeg i)) := Iff.rfl

/-- Objective function `(∑ i, (rPos i + rNeg i)) / n` for `meanAD` (`\label{cons:BL_2_0}` with
`1 / n` normalization). -/
noncomputable def meanADSOS1Obj {n : ℕ} (rPos rNeg : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (rPos i + rNeg i)) / n

theorem meanADSOS1Obj_def {n : ℕ} (rPos rNeg : Fin n → ℝ) :
    meanADSOS1Obj rPos rNeg = (∑ i : Fin n, (rPos i + rNeg i)) / n := rfl

private lemma isMeanADSOS1Feasible_max {n : ℕ} (x : Fin n → ℝ) (θ : ℝ) :
    IsMeanADSOS1Feasible x θ (fun i ↦ max (x i - θ) 0) (fun i ↦ max (θ - x i) 0) := by
  refine ⟨fun i ↦ ?_, fun _ ↦ ⟨le_max_right _ _, le_max_right _ _⟩, fun i ↦ ?_⟩
  · dsimp only
    rcases le_total (x i) θ with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [isSOS1Pair_iff]; dsimp only
    rcases le_total (x i) θ with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]

private lemma meanADSOS1Obj_eq_meanAbsDevLoss {n : ℕ} {x : Fin n → ℝ} {θ : ℝ}
    {rPos rNeg : Fin n → ℝ} (h : IsMeanADSOS1Feasible x θ rPos rNeg) :
    meanADSOS1Obj rPos rNeg = meanAbsDevLoss x θ := by
  rw [meanADSOS1Obj_def, meanAbsDevLoss_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    add_eq_abs_of_nonneg_sub_isSOS1Pair (h.2.1 i).1 (h.2.1 i).2 (h.1 i) (h.2.2 i)

/-- Every feasible `SOS1` decomposition at `θ = lMeasure x lam` evaluates `meanADSOS1Obj` to
`meanAD x lam`. -/
theorem meanADSOS1Obj_eq_meanAD {n : ℕ} {x lam : Fin n → ℝ} {rPos rNeg : Fin n → ℝ}
    (h : IsMeanADSOS1Feasible x (lMeasure x lam) rPos rNeg) :
    meanADSOS1Obj rPos rNeg = meanAD x lam :=
  meanADSOS1Obj_eq_meanAbsDevLoss h

/-- Bilevel `SOS1` characterization of `meanAD x lam` (`\label{form:bilevel_2}` normalized by
`1 / n`). -/
theorem isLeast_meanADSOS1_bilevel {n : ℕ} (x lam : Fin n → ℝ) :
    IsLeast
      {r | ∃ θ rPos rNeg, IsMeanADSOS1Feasible x θ rPos rNeg ∧ θ = lMeasure x lam ∧
        r = meanADSOS1Obj rPos rNeg}
      (meanAD x lam) := by
  refine ⟨⟨lMeasure x lam, fun i ↦ max (x i - lMeasure x lam) 0,
    fun i ↦ max (lMeasure x lam - x i) 0, isMeanADSOS1Feasible_max x _, rfl,
    (meanADSOS1Obj_eq_meanAD (isMeanADSOS1Feasible_max x _)).symm⟩, ?_⟩
  rintro r ⟨θ, rPos, rNeg, hfeas, rfl, rfl⟩
  exact (meanADSOS1Obj_eq_meanAD hfeas).ge

/-- Single-level `k`-sum MILP + `SOS1` characterization of `meanAD x lam` (`Example 1` +
`\label{form:N_1}`). -/
theorem isLeast_meanADSOS1_n1 {n : ℕ} (x lam : Fin n → ℝ) :
    IsLeast
      {r | ∃ θ rPos rNeg t v d,
        IsMeanADSOS1Feasible x θ rPos rNeg ∧ IsN1RepairedFeasible x lam θ t v d ∧
          r = meanADSOS1Obj rPos rNeg}
      (meanAD x lam) := by
  obtain ⟨t, v, d, hn1⟩ := exists_isN1RepairedFeasible x lam
  refine ⟨⟨lMeasure x lam, fun i ↦ max (x i - lMeasure x lam) 0,
    fun i ↦ max (lMeasure x lam - x i) 0, t, v, d, isMeanADSOS1Feasible_max x _, hn1,
    (meanADSOS1Obj_eq_meanAD (isMeanADSOS1Feasible_max x _)).symm⟩, ?_⟩
  rintro r ⟨θ, rPos, rNeg, t', v', d', hsos, hn1', rfl⟩
  rw [hn1'.theta_eq_lMeasure] at hsos
  exact (meanADSOS1Obj_eq_meanAD hsos).ge

/-- Single-level quantile MILP + `SOS1` characterization of `meanAD x lam` (`Example 1` +
`\label{form:N_2}`). -/
theorem isLeast_meanADSOS1_n2 {n : ℕ} (x lam : Fin n → ℝ) :
    IsLeast
      {r | ∃ θ rPos rNeg u v γ α,
        IsMeanADSOS1Feasible x θ rPos rNeg ∧ IsN2RepairedFeasible x lam θ u v γ α ∧
          r = meanADSOS1Obj rPos rNeg}
      (meanAD x lam) := by
  obtain ⟨u, v, γ, α, hn2⟩ := exists_isN2RepairedFeasible x lam
  refine ⟨⟨lMeasure x lam, fun i ↦ max (x i - lMeasure x lam) 0,
    fun i ↦ max (lMeasure x lam - x i) 0, u, v, γ, α, isMeanADSOS1Feasible_max x _, hn2,
    (meanADSOS1Obj_eq_meanAD (isMeanADSOS1Feasible_max x _)).symm⟩, ?_⟩
  rintro r ⟨θ, rPos, rNeg, u', v', γ', α', hsos, hn2', rfl⟩
  rw [hn2'.theta_eq_lMeasure] at hsos
  exact (meanADSOS1Obj_eq_meanAD hsos).ge

/-- Mean absolute deviation around the arithmetic mean (`\label{table:dispersion_lambdas}`):
`meanAD x (meanWeights n) = (∑ i, |x i - (∑ j, x j) / n|) / n`. -/
theorem meanAD_meanWeights {n : ℕ} (x : Fin n → ℝ) :
    meanAD x (meanWeights n) = (∑ i : Fin n, |x i - (∑ j : Fin n, x j) / n|) / n := by
  rw [meanAD_def, lMeasure_meanWeights]

/-- Median absolute deviation around the arithmetic mean (`\label{table:dispersion_lambdas}`):
`medianAD x (meanWeights n) = lMeasure (fun i ↦ |x i - (∑ j, x j) / n|) (medianWeights n)`. -/
theorem medianAD_meanWeights {n : ℕ} (x : Fin n → ℝ) :
    medianAD x (meanWeights n) =
      lMeasure (fun i ↦ |x i - (∑ j : Fin n, x j) / n|) (medianWeights n) := by
  rw [medianAD_def, lMeasure_meanWeights]

end MeanAndMedianAD

/-! ### 4. Generic Single-Level Embedded-Measure Equivalence -/

section EmbeddedMeasure

/-- Generic single-level reformulation principle: minimizing an ordered measure `f (eval z)` over
`z ∈ S` has the exact same `IsLeast` optimal value `μ` as minimizing the outer objective
`obj (eval z) w` jointly over `z ∈ S` and inner witnesses `w : β` satisfying `P (eval z) w`. -/
theorem isLeast_embedded_measure_iff {α β : Type*} {n : ℕ} (S : Set α) (eval : α → Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (P : (Fin n → ℝ) → β → Prop) (obj : (Fin n → ℝ) → β → ℝ)
    (hopt : ∀ x : Fin n → ℝ, IsLeast {r | ∃ w : β, P x w ∧ r = obj x w} (f x)) (μ : ℝ) :
    IsLeast {r | ∃ z ∈ S, r = f (eval z)} μ ↔
      IsLeast {r | ∃ z ∈ S, ∃ w : β, P (eval z) w ∧ r = obj (eval z) w} μ := by
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hlb⟩
    obtain ⟨w, hw, heq⟩ := (hopt (eval z)).1
    refine ⟨⟨z, hz, w, hw, heq⟩, ?_⟩
    rintro r ⟨z', hz', w', hw', rfl⟩
    exact (hlb ⟨z', hz', rfl⟩).trans ((hopt (eval z')).2 ⟨w', hw', rfl⟩)
  · rintro ⟨⟨z, hz, w, hw, heq⟩, hlb⟩
    have hf_le : f (eval z) ≤ μ := heq ▸ (hopt (eval z)).2 ⟨w, hw, rfl⟩
    obtain ⟨w₀, hw₀, hweq⟩ := (hopt (eval z)).1
    have hμ_le : μ ≤ f (eval z) := hweq ▸ hlb ⟨z, hz, w₀, hw₀, rfl⟩
    refine ⟨⟨z, hz, le_antisymm hμ_le hf_le⟩, ?_⟩
    rintro r ⟨z', hz', rfl⟩
    obtain ⟨w', hw', hweq'⟩ := (hopt (eval z')).1
    exact hweq' ▸ hlb ⟨z', hz', w', hw', rfl⟩

/-- Two-constraint variant of `isLeast_embedded_measure_iff` for nested single-level KKT +
`SOS1` formulations. -/
theorem isLeast_embedded_measure_iff₂ {α β : Type*} {n : ℕ} (S : Set α) (eval : α → Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (P₁ P₂ : (Fin n → ℝ) → β → Prop) (obj : (Fin n → ℝ) → β → ℝ)
    (hopt : ∀ x : Fin n → ℝ,
      IsLeast {r | ∃ w : β, P₁ x w ∧ P₂ x w ∧ r = obj x w} (f x)) (μ : ℝ) :
    IsLeast {r | ∃ z ∈ S, r = f (eval z)} μ ↔
      IsLeast {r | ∃ z ∈ S, ∃ w : β, P₁ (eval z) w ∧ P₂ (eval z) w ∧ r = obj (eval z) w} μ := by
  simpa only [and_assoc] using isLeast_embedded_measure_iff S eval f
    (fun x w ↦ P₁ x w ∧ P₂ x w) obj (fun x ↦ by simpa only [← and_assoc] using hopt x) μ

end EmbeddedMeasure

/-! ### 5. Non-Vacuity Benchmark on `Fin 3` -/

section Benchmark

private lemma orderStatistic_fin3_nested_bench :
    let x : Fin 3 → ℝ := ![1, -5, 1]
    TauCeti.orderStatistic 0 x = -5 ∧ TauCeti.orderStatistic 1 x = 1 ∧
      TauCeti.orderStatistic 2 x = 1 := by
  intro x
  have hperm : (![-5, 1, 1] : Fin 3 → ℝ) ∘ Equiv.swap 0 1 = x := by
    ext i; fin_cases i <;> simp [x, Equiv.swap_apply_def]
  have hm : Monotone (![-5, 1, 1] : Fin 3 → ℝ) :=
    Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num
  rw [← hperm]
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [TauCeti.orderStatistic_comp_perm, orderStatistic_eq_of_monotone hm]
      simp

/-- Concrete `Fin 3` non-vacuity benchmark on unsorted `x = ![1, -5, 1]` and `lam = ![1, -1, 2]`:
`lMeasure x lam = -4 < 0` with both `posDeltaFinset lam = {0, 2}` and `negDeltaFinset lam = {1}`
nonempty; explicit witnesses inhabit `IsN1RepairedFeasible`, `IsN2RepairedFeasible`, and
`IsMeanADSOS1Feasible` attaining `meanAD x lam = 11 / 3` and `medianAD x lam = 5`, while negative
witnesses confirm `IsN1RepairedFeasible`, `IsN2RepairedFeasible`, and `IsSOS1Pair` are
nontrivial. -/
theorem nested_fin3_benchmark :
    let x : Fin 3 → ℝ := ![1, -5, 1]
    let lam : Fin 3 → ℝ := ![1, -1, 2]
    let tN1 : Fin 3 → ℝ := ![-5, 1, 1]
    let vN1 : Fin 3 → Fin 3 → ℝ := ![ ![6, 0, 0], ![0, 0, 0], ![6, 0, 0] ]
    let dN1 : Fin 3 → Fin 3 → ℝ := ![ ![1, 1, 0], ![1, 0, 0], ![1, 1, 1] ]
    let γN2 : Fin 3 → ℝ := ![-5, 1, 1]
    let uN2 : Fin 3 → Fin 3 → ℝ := ![ ![6, 0, 0], ![0, 0, 0], ![6, 0, 0] ]
    let vN2 : Fin 3 → Fin 3 → ℝ := ![ ![0, 0, 0], ![0, 6, 6], ![0, 0, 0] ]
    let αN2 : Fin 3 → Fin 3 → ℝ :=
      ![ ![0, 1 / 3, 2 / 3], ![0, -(2 / 3), -(1 / 3)], ![0, 1 / 3, -(1 / 3)] ]
    let rPos : Fin 3 → ℝ := ![5, 0, 5]
    let rNeg : Fin 3 → ℝ := ![0, 1, 0]
    (posDeltaFinset lam).Nonempty ∧ (negDeltaFinset lam).Nonempty ∧
      lMeasure x lam = -4 ∧ meanAD x lam = 11 / 3 ∧ medianAD x lam = 5 ∧
      IsN1RepairedFeasible x lam (-4) tN1 vN1 dN1 ∧
      IsN2RepairedFeasible x lam (-4) uN2 vN2 γN2 αN2 ∧
      IsMeanADSOS1Feasible x (-4) rPos rNeg ∧ meanADSOS1Obj rPos rNeg = 11 / 3 ∧
      ¬ IsN1RepairedFeasible x lam 0 tN1 vN1 dN1 ∧
      ¬ IsN2RepairedFeasible x lam 0 uN2 vN2 γN2 αN2 ∧
      ¬ IsSOS1Pair 1 2 := by
  intro x lam tN1 vN1 dN1 γN2 uN2 vN2 αN2 rPos rNeg
  rcases orderStatistic_fin3_nested_bench with ⟨hx0, hx1, hx2⟩
  have hl : lMeasure x lam = -4 := by
    rw [lMeasure_def, Fin.sum_univ_three, hx0, hx1, hx2]; norm_num [lam]
  have hd0 : lDelta lam 0 = 1 := by change lDelta lam ⟨0, by decide⟩ = 1; rw [lDelta_zero]; rfl
  have hd1 : lDelta lam 1 = -2 := by
    change lDelta lam (Fin.succ 0) = -2; rw [lDelta_succ]; norm_num [lam]
  have hd2 : lDelta lam 2 = 3 := by
    change lDelta lam (Fin.succ 1) = 3; rw [lDelta_succ]; norm_num [lam]
  have hpos : posDeltaFinset lam = {0, 2} := by
    ext k; fin_cases k <;> simp [mem_posDeltaFinset_iff, hd0, hd1, hd2]
  have hneg : negDeltaFinset lam = {1} := by
    ext k; fin_cases k <;> simp [mem_negDeltaFinset_iff, hd0, hd1, hd2]
  have hmad : meanAD x lam = 11 / 3 := by
    rw [meanAD_def, hl, Fin.sum_univ_three]; norm_num [x]
  have hmedad : medianAD x lam = 5 := by
    rw [medianAD_def, hl, lMeasure_medianWeights_odd (n := 3) (m := 1) rfl]
    have hperm : (![1, 5, 5] : Fin 3 → ℝ) ∘ Equiv.swap 0 1 = fun i : Fin 3 ↦ |x i - -4| := by
      ext i; fin_cases i <;> simp [x, Equiv.swap_apply_def] <;> norm_num
    have hm : Monotone (![1, 5, 5] : Fin 3 → ℝ) :=
      Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num
    rw [← hperm, TauCeti.orderStatistic_comp_perm, orderStatistic_eq_of_monotone hm]; norm_num
  have hn1 : IsN1RepairedFeasible x lam (-4) tN1 vN1 dN1 := by
    rw [isN1RepairedFeasible_iff, hpos, hneg]
    refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [Finset.sum_pair (by decide), Finset.sum_singleton]
      simp only [kSumPrimalObj_def, kSumDualObj_def, Fin.sum_univ_three, hd0, hd1, hd2]
      norm_num [tN1, vN1, dN1, x]
    · rw [Finset.sum_singleton, Finset.sum_pair (by decide)]
      simp only [kSumPrimalObj_def, kSumDualObj_def, Fin.sum_univ_three, hd0, hd1, hd2]
      norm_num [tN1, vN1, dN1, x]
    · fin_cases k <;> intro i <;> fin_cases i <;> norm_num [x, tN1, vN1]
    · fin_cases k <;>
        refine ⟨by simp only [Fin.sum_univ_three, dN1]; norm_num,
          fun i ↦ by fin_cases i <;> norm_num [dN1]⟩
  have hn2 : IsN2RepairedFeasible x lam (-4) uN2 vN2 γN2 αN2 := by
    rw [isN2RepairedFeasible_iff, hpos, hneg]
    refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [Finset.sum_pair (by decide), Finset.sum_singleton, l3ConstRepaired_def]
      simp only [quantilePrimalObj_def, quantileDualObj_def, Fin.sum_univ_three, hd0, hd1, hd2]
      norm_num [uN2, vN2, αN2, x]
    · rw [Finset.sum_singleton, Finset.sum_pair (by decide), l3ConstRepaired_def]
      simp only [quantilePrimalObj_def, quantileDualObj_def, Fin.sum_univ_three, hd0, hd1, hd2]
      norm_num [uN2, vN2, αN2, x]
    · fin_cases k <;> refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        fin_cases i <;> norm_num [uN2, vN2, γN2, x]
    · fin_cases k <;>
        refine ⟨by simp only [Fin.sum_univ_three, αN2]; norm_num,
          fun i ↦ by fin_cases i <;> norm_num [αN2]⟩
  have hsos : IsMeanADSOS1Feasible x (-4) rPos rNeg := by
    rw [isMeanADSOS1Feasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [rPos, rNeg, x],
      fun i ↦ by fin_cases i <;> norm_num [rPos, rNeg],
      fun i ↦ by rw [isSOS1Pair_iff]; fin_cases i <;> norm_num [rPos, rNeg]⟩
  have hobj : meanADSOS1Obj rPos rNeg = 11 / 3 := by
    rw [meanADSOS1Obj_def, Fin.sum_univ_three]; norm_num [rPos, rNeg]
  have hneg1 : ¬ IsN1RepairedFeasible x lam 0 tN1 vN1 dN1 := fun h ↦ by
    have h0 := h.theta_eq_lMeasure; rw [hl] at h0; norm_num at h0
  have hneg2 : ¬ IsN2RepairedFeasible x lam 0 uN2 vN2 γN2 αN2 := fun h ↦ by
    have h0 := h.theta_eq_lMeasure; rw [hl] at h0; norm_num at h0
  have hneg3 : ¬ IsSOS1Pair 1 2 := by rw [isSOS1Pair_iff]; norm_num
  exact ⟨hpos ▸ ⟨0, by simp⟩, hneg ▸ ⟨1, by simp⟩, hl, hmad, hmedad,
    hn1, hn2, hsos, hobj, hneg1, hneg2, hneg3⟩

end Benchmark

end Papers.arxiv_2503_18097
