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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Lattice

/-!
# Linear, Nested, and Quadratic Ordered Measures: Core Definitions and Identities

Core definitions, algebraic and topological properties, elementary linear programming
characterizations, and classical location and dispersion weight identities for linear (`lMeasure`),
nested (`nestedMeasure`), quadratic (`qMeasure`), and combined linear-quadratic
(`combinedQMeasure`) ordered measures on `Fin n → ℝ`, built directly on `TauCeti.orderStatistic`
(`x_{(k+1)}` in 0-indexed ascending order).

## Main declarations

- **Core measures & difference operators**: `lMeasure`, `kSum`, `lDelta`, `posDeltaFinset`,
  `negDeltaFinset`, `sum_Iic_lDelta`, `lMeasure_eq_sum_lDelta_mul_kSum`, `nestedMeasure`,
  `isLeast_nestedMeasure`, `qMeasure`, `combinedQMeasure`, `combinedQMeasure_zero_matrix`,
  `combinedQMeasure_zero_weights`.
- **Structural properties**: permutation invariance (`lMeasure_comp_perm`, `kSum_comp_perm`,
  `nestedMeasure_comp_perm`, `qMeasure_comp_perm`, `combinedQMeasure_comp_perm`), monotone
  evaluation (`orderStatistic_eq_of_monotone`, `lMeasure_of_monotone`, `kSum_of_monotone`,
  `qMeasure_of_monotone`), linearity (`lMeasure_zero`, `lMeasure_add`, `lMeasure_smul`,
  `qMeasure_zero`, `qMeasure_add`, `qMeasure_smul`), and continuity (`continuous_orderStatistic`,
  `continuous_lMeasure`, `continuous_qMeasure`, `continuous_combinedQMeasure`).
- **Elementary LP characterizations**: `isLeast_meanLP`, `isLeast_maxLP`, `isGreatest_minLP`.
- **Table 1 & Table 2 weight identities**: `meanWeights`, `weightedMeanWeights`, `maxWeights`,
  `minWeights`, `medianWeights`, `quantileWeights`, `midrangeWeights`, `tukeyTrimeanWeights`,
  `generalMidrangeWeights`, `trimmedMeanWeights`, `midMeanWeights`, `winsorizedMeanWeights`,
  `rangeWeights`, `interquantileRangeWeights`, `giniDiffWeights`, `madQuantileWeights`, and their
  exact `lMeasure_*` identities.
- **Concrete `Fin 3` benchmarks on `![3, 1, 4]`**: `lMeasure_fin3_benchmark`,
  `qMeasure_fin3_benchmark`, `kSum_fin3_benchmark`, `giniDiffWeights_fin3_benchmark`.

## Source correspondence

Formalized from Victor Blanco, Miguel A. Pozo, Justo Puerto, Alberto Torrejon,
*Linear, nested, and quadratic ordered measures: Computation and incorporation into optimization
problems* (`arXiv:2503.18097`), inside `namespace Papers.«arxiv-2503.18097»`:
- Section 2 (`\label{eq:Lestimator}`, `\label{table:location_lambdas}`,
  `\label{table:dispersion_lambdas}`): `lMeasure` and Table 1–2 weight identities.
- Section 3.1 (`\label{form:mean_linear}`, `\label{form:max_linear}`, `\label{form:min_linear}`,
  `\label{eq:ksums}`): `isLeast_meanLP`, `isLeast_maxLP`, `isGreatest_minLP`, `kSum`, `lDelta`,
  `posDeltaFinset`, `negDeltaFinset`.
- Section 3.2 (`\label{eq:NestedMeasure}`): `nestedMeasure`, `isLeast_nestedMeasure`.
- Section 4 (`\label{eq:QO_M}`, `\label{eq:opt_pb2}`): `qMeasure`, `combinedQMeasure`.
-/

@[expose] public section

namespace Papers.arxiv_2503_18097

open Finset

/-! ### 1. Core Definitions and Difference Operators -/

section CoreDefinitions

variable {n : ℕ}

/-- Linear ordered measure (`\tL`-measure / OWA operator) of `x : Fin n → ℝ` with weight vector
`lam : Fin n → ℝ`, defined by `∑ k : Fin n, lam k * TauCeti.orderStatistic k x`. -/
noncomputable def lMeasure (x lam : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, lam k * TauCeti.orderStatistic k x

theorem lMeasure_def (x lam : Fin n → ℝ) :
    lMeasure x lam = ∑ k : Fin n, lam k * TauCeti.orderStatistic k x := rfl

/-- The `k`-sum operator on `x : Fin n → ℝ`, summing the `n - k.val` largest entries
`∑ l : Fin n with k ≤ l, TauCeti.orderStatistic l x`. -/
noncomputable def kSum (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ l : Fin n with k ≤ l, TauCeti.orderStatistic l x

theorem kSum_def (k : Fin n) (x : Fin n → ℝ) :
    kSum k x = ∑ l : Fin n with k ≤ l, TauCeti.orderStatistic l x := rfl

/-- Successive weight differences `lam k - lam (k - 1)` with `lam (-1) := 0`. -/
def lDelta (lam : Fin n → ℝ) (k : Fin n) : ℝ :=
  if hk : k.val = 0 then lam k
  else lam k - lam ⟨k.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.zero_lt_one).trans k.isLt⟩

/-- Definitional unfolding of `lDelta`. -/
theorem lDelta_def (lam : Fin n → ℝ) (k : Fin n) :
    lDelta lam k = if hk : k.val = 0 then lam k
      else lam k -
        lam ⟨k.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.zero_lt_one).trans k.isLt⟩ := rfl

@[simp, grind =]
theorem lDelta_zero (lam : Fin n → ℝ) (hn : 0 < n) : lDelta lam ⟨0, hn⟩ = lam ⟨0, hn⟩ := by
  simp [lDelta_def]

@[simp, grind =]
theorem lDelta_succ {m : ℕ} (lam : Fin (m + 1) → ℝ) (k : Fin m) :
    lDelta lam k.succ = lam k.succ - lam k.castSucc := by simp [lDelta_def]; rfl

@[simp, grind =]
theorem lDelta_zero_weights (k : Fin n) : lDelta (0 : Fin n → ℝ) k = 0 := by
  rw [lDelta_def]; split_ifs <;> simp

@[simp, grind =]
theorem lDelta_add (lam₁ lam₂ : Fin n → ℝ) (k : Fin n) :
    lDelta (lam₁ + lam₂) k = lDelta lam₁ k + lDelta lam₂ k := by
  rw [lDelta_def, lDelta_def, lDelta_def]
  by_cases hk : k.val = 0 <;> [simp [hk]; (simp only [hk, ↓reduceDIte, Pi.add_apply]; ring)]

@[simp, grind =]
theorem lDelta_smul (c : ℝ) (lam : Fin n → ℝ) (k : Fin n) :
    lDelta (c • lam) k = c * lDelta lam k := by
  rw [lDelta_def, lDelta_def]
  by_cases hk : k.val = 0 <;>
    [simp [hk]; (simp only [hk, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]; ring)]

@[simp, grind =]
theorem lDelta_neg (lam : Fin n → ℝ) (k : Fin n) : lDelta (-lam) k = -lDelta lam k := by
  rw [lDelta_def, lDelta_def]
  by_cases hk : k.val = 0 <;> [simp [hk]; (simp only [hk, ↓reduceDIte, Pi.neg_apply]; ring)]

@[simp, grind =]
theorem lDelta_sub (lam₁ lam₂ : Fin n → ℝ) (k : Fin n) :
    lDelta (lam₁ - lam₂) k = lDelta lam₁ k - lDelta lam₂ k := by
  rw [sub_eq_add_neg, lDelta_add, lDelta_neg, sub_eq_add_neg]

/-- Partial sums of `lDelta lam` up to `k` recover `lam k`. -/
theorem sum_Iic_lDelta (lam : Fin n → ℝ) (k : Fin n) :
    ∑ j ∈ Finset.Iic k, lDelta lam j = lam k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    have hIic : Finset.Iic (⟨0, hk⟩ : Fin n) = {⟨0, hk⟩} := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]; omega
    rw [hIic, Finset.sum_singleton, lDelta_zero]
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_lt hk
    have hIic : Finset.Iic (⟨m + 1, hk⟩ : Fin n) =
        insert ⟨m + 1, hk⟩ (Finset.Iic ⟨m, hm⟩) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def]; omega
    have hnot : (⟨m + 1, hk⟩ : Fin n) ∉ Finset.Iic (⟨m, hm⟩ : Fin n) := by
      simp only [Finset.mem_Iic, Fin.le_def]; omega
    rw [hIic, Finset.sum_insert hnot, ih hm]
    have hdelta : lDelta lam ⟨m + 1, hk⟩ = lam ⟨m + 1, hk⟩ - lam ⟨m, hm⟩ := by simp [lDelta_def]
    rw [hdelta]; ring

/-- Indices `k : Fin n` with strictly positive weight difference `0 < lDelta lam k` (`Δ⁺`). -/
noncomputable def posDeltaFinset (lam : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ 0 < lDelta lam k

theorem posDeltaFinset_def (lam : Fin n → ℝ) :
    posDeltaFinset lam = Finset.univ.filter fun k ↦ 0 < lDelta lam k := rfl

@[simp, grind =]
theorem mem_posDeltaFinset_iff {lam : Fin n → ℝ} {k : Fin n} :
    k ∈ posDeltaFinset lam ↔ 0 < lDelta lam k := by simp [posDeltaFinset_def]

/-- Indices `k : Fin n` with strictly negative weight difference `lDelta lam k < 0` (`Δ⁻`). -/
noncomputable def negDeltaFinset (lam : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ lDelta lam k < 0

theorem negDeltaFinset_def (lam : Fin n → ℝ) :
    negDeltaFinset lam = Finset.univ.filter fun k ↦ lDelta lam k < 0 := rfl

@[simp, grind =]
theorem mem_negDeltaFinset_iff {lam : Fin n → ℝ} {k : Fin n} :
    k ∈ negDeltaFinset lam ↔ lDelta lam k < 0 := by simp [negDeltaFinset_def]

/-- `posDeltaFinset lam` and `negDeltaFinset lam` are disjoint. -/
theorem disjoint_posDeltaFinset_negDeltaFinset (lam : Fin n → ℝ) :
    Disjoint (posDeltaFinset lam) (negDeltaFinset lam) :=
  Finset.disjoint_filter.mpr fun _ _ hpos hneg ↦ lt_asymm hpos hneg

/-- Nested ordered measure evaluating `rho x` at the inner `lMeasure x lam`. -/
noncomputable def nestedMeasure (x lam : Fin n → ℝ) (rho : (Fin n → ℝ) → ℝ → ℝ) : ℝ :=
  rho x (lMeasure x lam)

theorem nestedMeasure_def (x lam : Fin n → ℝ) (rho : (Fin n → ℝ) → ℝ → ℝ) :
    nestedMeasure x lam rho = rho x (lMeasure x lam) := rfl

/-- Bilevel-style minimization characterization of `nestedMeasure x lam rho`. -/
theorem isLeast_nestedMeasure (x lam : Fin n → ℝ) (rho : (Fin n → ℝ) → ℝ → ℝ) :
    IsLeast {r | ∃ θ, θ = lMeasure x lam ∧ r = rho x θ} (nestedMeasure x lam rho) :=
  ⟨⟨lMeasure x lam, rfl, rfl⟩, by rintro r ⟨θ, rfl, rfl⟩; exact le_rfl⟩

/-- Quadratic ordered measure (`\QO`-measure) of `x : Fin n → ℝ` with matrix
`M : Matrix (Fin n) (Fin n) ℝ`, defined by
`∑ i : Fin n, ∑ j : Fin n, M i j * (TauCeti.orderStatistic i x * TauCeti.orderStatistic j x)`. -/
noncomputable def qMeasure (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, M i j * (TauCeti.orderStatistic i x * TauCeti.orderStatistic j x)

theorem qMeasure_def (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    qMeasure x M =
      ∑ i : Fin n, ∑ j : Fin n,
        M i j * (TauCeti.orderStatistic i x * TauCeti.orderStatistic j x) := rfl

/-- Combined linear-and-quadratic ordered measure `lMeasure x lam + qMeasure x M`. -/
noncomputable def combinedQMeasure (x lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  lMeasure x lam + qMeasure x M

theorem combinedQMeasure_def (x lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    combinedQMeasure x lam M = lMeasure x lam + qMeasure x M := rfl

end CoreDefinitions

/-! ### 2. Structural Properties: Permutation Invariance, Monotonicity, Linearity, Continuity -/

section StructuralProperties

variable {n : ℕ}

private lemma sum_orderStatistic {α : Type*} [AddCommMonoid α] [LinearOrder α] (x : Fin n → α) :
    ∑ k : Fin n, TauCeti.orderStatistic k x = ∑ i : Fin n, x i := by
  simp only [TauCeti.orderStatistic_def]
  exact (Tuple.sort x).sum_comp Finset.univ x (by simp)

@[simp, grind =]
theorem lMeasure_comp_perm (x lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    lMeasure (x ∘ σ) lam = lMeasure x lam := by simp [lMeasure_def]

@[simp, grind =]
theorem kSum_comp_perm (k : Fin n) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    kSum k (x ∘ σ) = kSum k x := by simp [kSum_def]

/-- Permutation invariance of `nestedMeasure` when the outer loss `rho` is invariant under `σ`. -/
theorem nestedMeasure_comp_perm (x lam : Fin n → ℝ) (rho : (Fin n → ℝ) → ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) (hrho : rho (x ∘ σ) = rho x) :
    nestedMeasure (x ∘ σ) lam rho = nestedMeasure x lam rho := by
  rw [nestedMeasure_def, nestedMeasure_def, hrho, lMeasure_comp_perm]

@[simp, grind =]
theorem qMeasure_comp_perm (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : qMeasure (x ∘ σ) M = qMeasure x M := by simp [qMeasure_def]

@[simp, grind =]
theorem combinedQMeasure_comp_perm (x lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    combinedQMeasure (x ∘ σ) lam M = combinedQMeasure x lam M := by simp [combinedQMeasure_def]

/-- When `x : Fin n → α` is already nondecreasing, its `k`-th order statistic is `x k`. -/
theorem orderStatistic_eq_of_monotone {α : Type*} [LinearOrder α] {x : Fin n → α}
    (hx : Monotone x) (k : Fin n) :
    TauCeti.orderStatistic k x = x k := by
  rw [TauCeti.orderStatistic_def]
  exact congrFun (Tuple.unique_monotone (σ := Tuple.sort x) (τ := Equiv.refl _)
    (Tuple.monotone_sort x) hx) k

/-- Evaluation of `lMeasure` on a nondecreasing vector `x`. -/
theorem lMeasure_of_monotone {x : Fin n → ℝ} (hx : Monotone x) (lam : Fin n → ℝ) :
    lMeasure x lam = ∑ k : Fin n, lam k * x k := by
  rw [lMeasure_def]; exact Finset.sum_congr rfl fun k _ ↦ by rw [orderStatistic_eq_of_monotone hx k]

/-- Evaluation of `kSum` on a nondecreasing vector `x`. -/
theorem kSum_of_monotone {x : Fin n → ℝ} (hx : Monotone x) (k : Fin n) :
    kSum k x = ∑ l : Fin n with k ≤ l, x l := by
  rw [kSum_def]; exact Finset.sum_congr rfl fun l _ ↦ orderStatistic_eq_of_monotone hx l

/-- Evaluation of `qMeasure` on a nondecreasing vector `x`. -/
theorem qMeasure_of_monotone {x : Fin n → ℝ} (hx : Monotone x) (M : Matrix (Fin n) (Fin n) ℝ) :
    qMeasure x M = ∑ i : Fin n, ∑ j : Fin n, M i j * (x i * x j) := by
  rw [qMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [orderStatistic_eq_of_monotone hx i, orderStatistic_eq_of_monotone hx j]

/-- Abel summation relating `lMeasure` and `kSum`:
`lMeasure x lam = ∑ k, lDelta lam k * kSum k x`. -/
theorem lMeasure_eq_sum_lDelta_mul_kSum (x lam : Fin n → ℝ) :
    lMeasure x lam = ∑ k : Fin n, lDelta lam k * kSum k x := by
  classical
  simp_rw [kSum_def, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm, lMeasure_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hterm : ∑ k : Fin n, (if k ≤ l then lDelta lam k * TauCeti.orderStatistic l x else 0) =
      (∑ k ∈ Finset.Iic l, lDelta lam k) * TauCeti.orderStatistic l x := by
    rw [Finset.sum_mul, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp) fun k _ ↦ rfl
  rw [hterm, sum_Iic_lDelta]

/-- Expresses `kSum k x` as an `lMeasure` with indicator weights on `{l | k ≤ l}`. -/
theorem kSum_eq_lMeasure (k : Fin n) (x : Fin n → ℝ) :
    kSum k x = lMeasure x (fun l ↦ if k ≤ l then 1 else 0) := by
  rw [kSum_def, lMeasure_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp

@[simp, grind =]
theorem kSum_zero_vec (k : Fin n) : kSum k (0 : Fin n → ℝ) = 0 := by
  simp only [kSum_def, TauCeti.orderStatistic_def, Pi.zero_apply, Finset.sum_const_zero]

@[simp, grind =]
theorem kSum_zero [NeZero n] (x : Fin n → ℝ) : kSum 0 x = ∑ i : Fin n, x i := by
  rw [kSum_def, Finset.filter_true_of_mem fun l _ ↦ Fin.zero_le l, sum_orderStatistic]

@[simp, grind =]
theorem kSum_last (x : Fin (n + 1) → ℝ) :
    kSum (Fin.last n) x = Finset.univ.sup' Finset.univ_nonempty x := by
  rw [kSum_def]
  have hfilt : (Finset.univ.filter fun l : Fin (n + 1) ↦ Fin.last n ≤ l) = {Fin.last n} := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, Fin.le_def, Fin.val_last]; omega
  rw [hfilt, Finset.sum_singleton, TauCeti.orderStatistic_last]

@[simp, grind =]
theorem lMeasure_zero (x : Fin n → ℝ) : lMeasure x 0 = 0 := by simp [lMeasure_def]

@[simp, grind =]
theorem lMeasure_zero_left (lam : Fin n → ℝ) : lMeasure 0 lam = 0 := by
  simp only [lMeasure_def, TauCeti.orderStatistic_def, Pi.zero_apply, mul_zero, sum_const_zero]

@[simp, grind =]
theorem lMeasure_add (x lam₁ lam₂ : Fin n → ℝ) :
    lMeasure x (lam₁ + lam₂) = lMeasure x lam₁ + lMeasure x lam₂ := by
  simp [lMeasure_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem lMeasure_smul (c : ℝ) (x lam : Fin n → ℝ) : lMeasure x (c • lam) = c * lMeasure x lam := by
  simp [lMeasure_def, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem lMeasure_neg (x lam : Fin n → ℝ) : lMeasure x (-lam) = -lMeasure x lam := by
  simp [lMeasure_def]

@[simp, grind =]
theorem lMeasure_sub (x lam₁ lam₂ : Fin n → ℝ) :
    lMeasure x (lam₁ - lam₂) = lMeasure x lam₁ - lMeasure x lam₂ := by
  simp [lMeasure_def, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem qMeasure_zero (x : Fin n → ℝ) : qMeasure x 0 = 0 := by simp [qMeasure_def]

@[simp, grind =]
theorem qMeasure_zero_left (M : Matrix (Fin n) (Fin n) ℝ) : qMeasure 0 M = 0 := by
  simp only [qMeasure_def, TauCeti.orderStatistic_def, Pi.zero_apply, mul_zero, sum_const_zero]

@[simp, grind =]
theorem qMeasure_add (x : Fin n → ℝ) (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    qMeasure x (M₁ + M₂) = qMeasure x M₁ + qMeasure x M₂ := by
  simp [qMeasure_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem qMeasure_smul (c : ℝ) (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    qMeasure x (c • M) = c * qMeasure x M := by
  simp [qMeasure_def, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem qMeasure_neg (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    qMeasure x (-M) = -qMeasure x M := by simp [qMeasure_def]

@[simp, grind =]
theorem qMeasure_sub (x : Fin n → ℝ) (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    qMeasure x (M₁ - M₂) = qMeasure x M₁ - qMeasure x M₂ := by
  simp [qMeasure_def, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem combinedQMeasure_zero_matrix (x lam : Fin n → ℝ) :
    combinedQMeasure x lam 0 = lMeasure x lam := by simp [combinedQMeasure_def]

@[simp, grind =]
theorem combinedQMeasure_zero_weights (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    combinedQMeasure x 0 M = qMeasure x M := by simp [combinedQMeasure_def]

@[simp, grind =]
theorem combinedQMeasure_zero_left (lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    combinedQMeasure 0 lam M = 0 := by simp [combinedQMeasure_def]

/-- Continuity of the `k`-th order statistic on `Fin n → ℝ`. -/
theorem continuous_orderStatistic (k : Fin n) :
    Continuous (TauCeti.orderStatistic k : (Fin n → ℝ) → ℝ) := by
  let p := (Finset.univ : Finset (Fin n)).powersetCard ((k : ℕ) + 1)
  have hp : p.Nonempty := Finset.powersetCard_nonempty.mpr (by simp)
  have hpa : p.attach.Nonempty := by simpa using hp
  have hs : ∀ s : p, s.1.Nonempty := fun s ↦ Finset.card_pos.mp (by
    rw [(Finset.mem_powersetCard.mp s.2).2]; omega)
  have hrepr : (TauCeti.orderStatistic k : (Fin n → ℝ) → ℝ) =
      p.attach.inf' hpa fun s ↦ s.1.sup' (hs s) fun i (x : Fin n → ℝ) ↦ x i := by
    funext x
    simp only [Finset.inf'_apply, Finset.sup'_apply]
    refine eq_of_forall_ge_iff fun t ↦ ?_
    rw [TauCeti.orderStatistic_le_iff, Nat.lt_iff_add_one_le]
    simp only [Finset.inf'_le_iff, Finset.sup'_le_iff]
    constructor
    · intro h
      obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq h
      exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨by simp, hcard⟩⟩, by simp,
        fun i hi ↦ (Finset.mem_filter.mp (hsub hi)).2⟩
    · rintro ⟨s, -, hsle⟩
      rw [← (Finset.mem_powersetCard.mp s.2).2]
      exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsle i hi⟩
  rw [hrepr]
  exact Continuous.finset_inf' hpa fun s _ ↦
    Continuous.finset_sup' (hs s) fun i _ ↦ continuous_apply i

/-- Continuity of `fun x ↦ lMeasure x lam` on `Fin n → ℝ`. -/
@[fun_prop, continuity]
theorem continuous_lMeasure (lam : Fin n → ℝ) : Continuous (fun x ↦ lMeasure x lam) := by
  simp_rw [lMeasure_def]
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_orderStatistic k)

/-- Continuity of `fun x ↦ qMeasure x M` on `Fin n → ℝ`. -/
@[fun_prop, continuity]
theorem continuous_qMeasure (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun x ↦ qMeasure x M) := by
  simp_rw [qMeasure_def]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_orderStatistic i).mul (continuous_orderStatistic j))

/-- Continuity of `fun x ↦ combinedQMeasure x lam M` on `Fin n → ℝ`. -/
@[fun_prop, continuity]
theorem continuous_combinedQMeasure (lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun x ↦ combinedQMeasure x lam M) := by
  simp_rw [combinedQMeasure_def]
  exact (continuous_lMeasure lam).add (continuous_qMeasure M)

end StructuralProperties

/-! ### 3. Elementary Linear Programming Formulations -/

section ElementaryLP

variable {n : ℕ} [NeZero n]

private lemma orderStatistic_last' {α : Type*} [LinearOrder α] (x : Fin n → α) :
    TauCeti.orderStatistic ⟨n - 1, Nat.pred_lt (NeZero.ne n)⟩ x =
      Finset.univ.sup' Finset.univ_nonempty x := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨m, rfl⟩
  exact TauCeti.orderStatistic_last x

/-- Linear programming characterization of the arithmetic mean (`\label{form:mean_linear}`). -/
theorem isLeast_meanLP (x : Fin n → ℝ) :
    IsLeast {γ : ℝ | ∑ i : Fin n, x i ≤ n * γ} ((∑ i : Fin n, x i) / n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨?_, fun γ hγ ↦ ?_⟩
  · change ∑ i : Fin n, x i ≤ (n : ℝ) * ((∑ i : Fin n, x i) / (n : ℝ))
    rw [mul_div_cancel₀ _ hn_pos.ne']
  · change ∑ i : Fin n, x i ≤ (n : ℝ) * γ at hγ
    exact (div_le_iff₀ hn_pos).mpr (by simpa [mul_comm] using hγ)

/-- Linear programming characterization of the maximum (`\label{form:max_linear}`). -/
theorem isLeast_maxLP (x : Fin n → ℝ) :
    IsLeast {γ : ℝ | ∀ i : Fin n, x i ≤ γ}
      (TauCeti.orderStatistic ⟨n - 1, Nat.pred_lt (NeZero.ne n)⟩ x) := by
  rw [orderStatistic_last']
  exact ⟨fun i ↦ Finset.le_sup' x (Finset.mem_univ i),
    fun γ hγ ↦ Finset.sup'_le _ _ fun i _ ↦ hγ i⟩

/-- Linear programming characterization of the minimum (`\label{form:min_linear}`). -/
theorem isGreatest_minLP (x : Fin n → ℝ) :
    IsGreatest {γ : ℝ | ∀ i : Fin n, γ ≤ x i} (TauCeti.orderStatistic 0 x) := by
  rw [TauCeti.orderStatistic_zero]
  exact ⟨fun i ↦ Finset.inf'_le x (Finset.mem_univ i),
    fun γ hγ ↦ Finset.le_inf' _ _ fun i _ ↦ hγ i⟩

end ElementaryLP

/-! ### 4. Location and Dispersion Measure Weights (Tables 1 and 2) -/

section TableMeasures

private lemma sum_ite_const_mul {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]
    (c : ℝ) (f : α → ℝ) :
    ∑ k ∈ s, (if P k then c else 0) * f k = c * ∑ k ∈ s with P k, f k := by
  have h : ∑ k ∈ s, (if P k then c else 0) * f k = ∑ k ∈ s, c * (if P k then f k else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [h, ← Finset.mul_sum, Finset.sum_filter]

private lemma sum_ite_eq_mul {n : ℕ} (j : Fin n) (c : ℝ) (f : Fin n → ℝ) :
    ∑ k : Fin n, (if k = j then c else 0) * f k = c * f j := by
  have h : ∑ k : Fin n, (if k = j then c else 0) * f k =
      ∑ k : Fin n, (if k = j then c * f k else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [h, Finset.sum_ite_eq']; simp

private lemma abs_sub_eq_ite_of_monotone {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y)
    (i j : Fin n) :
    |y i - y j| = (if i < j then y j - y i else 0) + (if j < i then y i - y j else 0) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, lt_asymm hij, abs_of_nonpos (sub_nonpos.mpr (hy hij.le))]
  · simp
  · simp [hij, lt_asymm hij, abs_of_nonneg (sub_nonneg.mpr (hy hij.le))]

private lemma card_filter_lt_cast_eq {n : ℕ} (k : Fin n) :
    ((Finset.univ.filter fun i : Fin n ↦ i < k).card : ℝ) = (k.val : ℝ) := by
  rw [show (Finset.univ.filter fun i : Fin n ↦ i < k) = Finset.Iio k by ext; simp, Fin.card_Iio]

private lemma card_filter_gt_cast_eq {n : ℕ} [NeZero n] (k : Fin n) :
    ((Finset.univ.filter fun j : Fin n ↦ k < j).card : ℝ) = (n : ℝ) - 1 - (k.val : ℝ) := by
  have hle1 : 1 ≤ n := NeZero.pos n
  have hk : k.val ≤ n - 1 := by omega
  rw [show (Finset.univ.filter fun j : Fin n ↦ k < j) = Finset.Ioi k by ext; simp,
    Fin.card_Ioi, Nat.cast_sub hk, Nat.cast_sub hle1, Nat.cast_one]

/-- Weight vector for the arithmetic mean: `1 / n` on every coordinate. -/
noncomputable def meanWeights (n : ℕ) : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)

theorem meanWeights_apply (n : ℕ) (k : Fin n) : meanWeights n k = 1 / (n : ℝ) := rfl

/-- `lMeasure` with `meanWeights n` equals the arithmetic mean `(∑ i, x i) / n` (and `0` when
`n = 0`). -/
theorem lMeasure_meanWeights {n : ℕ} (x : Fin n → ℝ) :
    lMeasure x (meanWeights n) = (∑ i : Fin n, x i) / n := by
  rw [lMeasure_def]; simp_rw [meanWeights_apply, ← Finset.mul_sum, one_div_mul_eq_div]
  rw [sum_orderStatistic]

/-- Normalized weight vector `fun k ↦ w k / ∑ i, w i` for the weighted mean. -/
noncomputable def weightedMeanWeights {n : ℕ} (w : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ w k / ∑ i : Fin n, w i

theorem weightedMeanWeights_apply {n : ℕ} (w : Fin n → ℝ) (k : Fin n) :
    weightedMeanWeights w k = w k / ∑ i : Fin n, w i := rfl

/-- When `x` is nondecreasing (`Monotone x`) and `0 < ∑ i, w i`, `lMeasure` with normalized weights
recovers the weighted mean `(∑ i, w i * x i) / ∑ i, w i`. -/
theorem lMeasure_weightedMean_of_monotone {n : ℕ} {x w : Fin n → ℝ} (hx : Monotone x)
    (hw_pos : 0 < ∑ i : Fin n, w i) :
    lMeasure x (weightedMeanWeights w) = (∑ i : Fin n, w i * x i) / ∑ i : Fin n, w i := by
  refine eq_div_of_mul_eq hw_pos.ne' ?_
  rw [lMeasure_of_monotone hx, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedMeanWeights_apply, mul_assoc, mul_comm (x i), ← mul_assoc,
    div_mul_cancel₀ _ hw_pos.ne']

/-- Weight vector for the maximum: `1` at the last position `n - 1` and `0` elsewhere. -/
def maxWeights (n : ℕ) : Fin n → ℝ := fun k ↦ if k.val + 1 = n then 1 else 0

theorem maxWeights_apply (n : ℕ) (k : Fin n) :
    maxWeights n k = if k.val + 1 = n then 1 else 0 := rfl

/-- `lMeasure` with `maxWeights n` equals the maximum entry of `x`. -/
theorem lMeasure_maxWeights {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    lMeasure x (maxWeights n) = Finset.univ.sup' Finset.univ_nonempty x := by
  rw [lMeasure_def]
  let last : Fin n := ⟨n - 1, Nat.pred_lt (NeZero.ne n)⟩
  have hcongr : ∑ k : Fin n, maxWeights n k * TauCeti.orderStatistic k x =
      ∑ k : Fin n, (if k = last then 1 else 0) * TauCeti.orderStatistic k x :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hpos : 0 < n := NeZero.pos n
      simp only [maxWeights_apply, show k.val + 1 = n ↔ k = last by
        rw [Fin.ext_iff]; change k.val + 1 = n ↔ k.val = n - 1; omega]
  rw [hcongr, sum_ite_eq_mul, one_mul, orderStatistic_last']

/-- Weight vector for the minimum: `1` at position `0` and `0` elsewhere. -/
def minWeights (n : ℕ) : Fin n → ℝ := fun k ↦ if k.val = 0 then 1 else 0

theorem minWeights_apply (n : ℕ) (k : Fin n) :
    minWeights n k = if k.val = 0 then 1 else 0 := rfl

/-- `lMeasure` with `minWeights n` equals the minimum entry of `x`. -/
theorem lMeasure_minWeights {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    lMeasure x (minWeights n) = Finset.univ.inf' Finset.univ_nonempty x := by
  rw [lMeasure_def]
  have hcongr : ∑ k : Fin n, minWeights n k * TauCeti.orderStatistic k x =
      ∑ k : Fin n, (if k = (0 : Fin n) then 1 else 0) * TauCeti.orderStatistic k x :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [minWeights_apply, Fin.val_eq_zero_iff]
  rw [hcongr, sum_ite_eq_mul, one_mul, TauCeti.orderStatistic_zero]

/-- Weight vector for the sample median: `1` at `n / 2` when `n` is odd, and `1 / 2` at both
`n / 2 - 1` and `n / 2` when `n` is even. -/
noncomputable def medianWeights (n : ℕ) : Fin n → ℝ :=
  if n % 2 = 1 then fun k ↦ if k.val = n / 2 then 1 else 0
  else fun k ↦ if k.val = n / 2 - 1 ∨ k.val = n / 2 then 1 / 2 else 0

theorem medianWeights_apply (n : ℕ) (k : Fin n) :
    medianWeights n k =
      if n % 2 = 1 then (if k.val = n / 2 then 1 else 0)
      else (if k.val = n / 2 - 1 ∨ k.val = n / 2 then 1 / 2 else 0) := by
  by_cases h : n % 2 = 1 <;> simp [medianWeights, h]

/-- For odd length `n = 2 * m + 1`, `lMeasure x (medianWeights n)` equals the middle order
statistic `x_{(m+1)}` (`TauCeti.orderStatistic ⟨m, _⟩ x`). -/
theorem lMeasure_medianWeights_odd {n m : ℕ} (hn : n = 2 * m + 1) (x : Fin n → ℝ) :
    lMeasure x (medianWeights n) = TauCeti.orderStatistic ⟨m, by omega⟩ x := by
  subst hn; rw [lMeasure_def]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
  have hcongr : ∑ k : Fin (2 * m + 1), medianWeights (2 * m + 1) k * TauCeti.orderStatistic k x =
      ∑ k : Fin (2 * m + 1), (if k = mid then 1 else 0) * TauCeti.orderStatistic k x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [medianWeights_apply]
    by_cases hkm : k = mid
    · subst hkm; simp [hmod, hdiv, mid]
    · have hval : k.val ≠ m := fun hv ↦ hkm (Fin.ext hv)
      simp [hmod, hdiv, hkm, hval]
  rw [hcongr, sum_ite_eq_mul, one_mul]

/-- For positive even length `n = 2 * (m + 1)`, `lMeasure x (medianWeights n)` equals
`(x_{(m+1)} + x_{(m+2)}) / 2`. -/
theorem lMeasure_medianWeights_even {n m : ℕ} (hn : n = 2 * (m + 1)) (x : Fin n → ℝ) :
    lMeasure x (medianWeights n) =
      (TauCeti.orderStatistic ⟨m, by omega⟩ x +
        TauCeti.orderStatistic ⟨m + 1, by omega⟩ x) / 2 := by
  subst hn; rw [lMeasure_def]
  have hdiv : (2 * (m + 1)) / 2 = m + 1 := by omega
  let lo : Fin (2 * (m + 1)) := ⟨m, by omega⟩
  let hi : Fin (2 * (m + 1)) := ⟨m + 1, by omega⟩
  have hcongr :
      ∑ k : Fin (2 * (m + 1)), medianWeights (2 * (m + 1)) k * TauCeti.orderStatistic k x =
        ∑ k : Fin (2 * (m + 1)),
          ((if k = lo then (1 / 2 : ℝ) else 0) + (if k = hi then (1 / 2 : ℝ) else 0)) *
            TauCeti.orderStatistic k x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [medianWeights_apply]; have hsub : m + 1 - 1 = m := by omega
    by_cases hkl : k = lo
    · subst hkl; simp [hdiv, hsub, lo, hi]
    · by_cases hkh : k = hi
      · subst hkh; simp [hdiv, hsub, lo, hi]
      · have hv1 : k.val ≠ m := fun hv ↦ hkl (Fin.ext hv)
        have hv2 : k.val ≠ m + 1 := fun hv ↦ hkh (Fin.ext hv)
        simp [hdiv, hsub, hkl, hkh, hv1, hv2]
  rw [hcongr]; simp_rw [add_mul, Finset.sum_add_distrib, sum_ite_eq_mul]; ring

/-- Weight vector for the `q`-th order statistic (`q : Fin n`). -/
def quantileWeights (n : ℕ) (q : Fin n) : Fin n → ℝ := fun k ↦ if k = q then 1 else 0

theorem quantileWeights_apply (n : ℕ) (q k : Fin n) :
    quantileWeights n q k = if k = q then 1 else 0 := rfl

/-- `lMeasure` with `quantileWeights n q` equals `TauCeti.orderStatistic q x`. -/
theorem lMeasure_quantileWeights {n : ℕ} (q : Fin n) (x : Fin n → ℝ) :
    lMeasure x (quantileWeights n q) = TauCeti.orderStatistic q x := by
  rw [lMeasure_def]; simp_rw [quantileWeights_apply, sum_ite_eq_mul, one_mul]

/-- Weight vector for the midrange: `1 / 2` at the minimum and maximum positions. -/
noncomputable def midrangeWeights (n : ℕ) : Fin n → ℝ :=
  fun k ↦ (if k.val = 0 then 1 / 2 else 0) + (if k.val + 1 = n then 1 / 2 else 0)

theorem midrangeWeights_apply (n : ℕ) (k : Fin n) :
    midrangeWeights n k =
      (if k.val = 0 then 1 / 2 else 0) + (if k.val + 1 = n then 1 / 2 else 0) := rfl

/-- For `2 ≤ n`, `lMeasure x (midrangeWeights n)` equals the midrange `(max + min) / 2`. -/
theorem lMeasure_midrangeWeights {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    lMeasure x (midrangeWeights n) =
      (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x +
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x) / 2 := by
  have : NeZero n := ⟨by omega⟩
  have hmid : midrangeWeights n = (1 / 2 : ℝ) • (minWeights n + maxWeights n) := by
    ext k; simp [midrangeWeights_apply, minWeights_apply, maxWeights_apply, mul_add]
  rw [hmid, lMeasure_smul, lMeasure_add, lMeasure_minWeights, lMeasure_maxWeights]; ring

/-- Weight vector for Tukey's trimean: `(1/4, 1/2, 1/4)` at 1-based positions `⌊n/4⌋`, `⌊n/2⌋`,
and `⌊3n/4⌋`. -/
noncomputable def tukeyTrimeanWeights (n : ℕ) : Fin n → ℝ :=
  fun k ↦ (if k.val + 1 = n / 4 then 1 / 4 else 0) +
    (if k.val + 1 = n / 2 then 1 / 2 else 0) + (if k.val + 1 = 3 * n / 4 then 1 / 4 else 0)

theorem tukeyTrimeanWeights_apply (n : ℕ) (k : Fin n) :
    tukeyTrimeanWeights n k = (if k.val + 1 = n / 4 then 1 / 4 else 0) +
      (if k.val + 1 = n / 2 then 1 / 2 else 0) +
      (if k.val + 1 = 3 * n / 4 then 1 / 4 else 0) := rfl

/-- For `4 ≤ n`, `lMeasure x (tukeyTrimeanWeights n)` equals Tukey's trimean
`(x_{(⌊n/4⌋)} + 2 * x_{(⌊n/2⌋)} + x_{(⌊3n/4⌋)}) / 4`. -/
theorem lMeasure_tukeyTrimeanWeights {n : ℕ} (hn : 4 ≤ n) (x : Fin n → ℝ) :
    lMeasure x (tukeyTrimeanWeights n) =
      (TauCeti.orderStatistic ⟨n / 4 - 1, by omega⟩ x +
        2 * TauCeti.orderStatistic ⟨n / 2 - 1, by omega⟩ x +
        TauCeti.orderStatistic ⟨3 * n / 4 - 1, by omega⟩ x) / 4 := by
  rw [lMeasure_def]
  let q1 : Fin n := ⟨n / 4 - 1, by omega⟩; let q2 : Fin n := ⟨n / 2 - 1, by omega⟩
  let q3 : Fin n := ⟨3 * n / 4 - 1, by omega⟩
  have h1 : ∀ k : Fin n, (k.val + 1 = n / 4) ↔ k = q1 := fun k ↦ by
    rw [Fin.ext_iff]; change k.val + 1 = n / 4 ↔ k.val = n / 4 - 1; omega
  have h2 : ∀ k : Fin n, (k.val + 1 = n / 2) ↔ k = q2 := fun k ↦ by
    rw [Fin.ext_iff]; change k.val + 1 = n / 2 ↔ k.val = n / 2 - 1; omega
  have h3 : ∀ k : Fin n, (k.val + 1 = 3 * n / 4) ↔ k = q3 := fun k ↦ by
    rw [Fin.ext_iff]; change k.val + 1 = 3 * n / 4 ↔ k.val = 3 * n / 4 - 1; omega
  have hcongr : ∑ k : Fin n, tukeyTrimeanWeights n k * TauCeti.orderStatistic k x =
      ∑ k : Fin n, ((if k = q1 then (1 / 4 : ℝ) else 0) + (if k = q2 then (1 / 2 : ℝ) else 0) +
        (if k = q3 then (1 / 4 : ℝ) else 0)) * TauCeti.orderStatistic k x :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [tukeyTrimeanWeights_apply, h1 k, h2 k, h3 k]
  rw [hcongr]; simp_rw [add_mul, Finset.sum_add_distrib, sum_ite_eq_mul]; ring

/-- Weight vector for the general midrange `(x_{(r+1)} + x_{(s+1)}) / 2` with `r s : Fin n`. -/
noncomputable def generalMidrangeWeights (n : ℕ) (r s : Fin n) : Fin n → ℝ :=
  fun k ↦ (if k = r then 1 / 2 else 0) + (if k = s then 1 / 2 else 0)

theorem generalMidrangeWeights_apply (n : ℕ) (r s k : Fin n) :
    generalMidrangeWeights n r s k =
      (if k = r then 1 / 2 else 0) + (if k = s then 1 / 2 else 0) := rfl

/-- `lMeasure x (generalMidrangeWeights n r s)` equals `(x_{(r+1)} + x_{(s+1)}) / 2` for all
`r, s : Fin n` (in particular when `r ≤ s`). -/
theorem lMeasure_generalMidrangeWeights {n : ℕ} (r s : Fin n) (x : Fin n → ℝ) :
    lMeasure x (generalMidrangeWeights n r s) =
      (TauCeti.orderStatistic r x + TauCeti.orderStatistic s x) / 2 := by
  rw [lMeasure_def]; simp_rw [generalMidrangeWeights_apply, add_mul, Finset.sum_add_distrib,
    sum_ite_eq_mul]; ring

/-- When `r ≤ s`, `lMeasure x (generalMidrangeWeights n r s)` lies in
`[TauCeti.orderStatistic r x, TauCeti.orderStatistic s x]`. -/
theorem lMeasure_generalMidrangeWeights_mem_Icc {n : ℕ} {r s : Fin n} (hrs : r ≤ s)
    (x : Fin n → ℝ) :
    TauCeti.orderStatistic r x ≤ lMeasure x (generalMidrangeWeights n r s) ∧
      lMeasure x (generalMidrangeWeights n r s) ≤ TauCeti.orderStatistic s x := by
  have hle : TauCeti.orderStatistic r x ≤ TauCeti.orderStatistic s x := by
    simp only [TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort x hrs
  rw [lMeasure_generalMidrangeWeights]
  constructor <;> linarith

/-- Weight vector for the `(r, s)`-trimmed mean, averaging the `n - r - s` middle order
statistics `r ≤ k.val < n - s`. -/
noncomputable def trimmedMeanWeights (n r s : ℕ) : Fin n → ℝ :=
  fun k ↦ if r ≤ k.val ∧ k.val < n - s then 1 / ((n - r - s : ℕ) : ℝ) else 0

theorem trimmedMeanWeights_apply (n r s : ℕ) (k : Fin n) :
    trimmedMeanWeights n r s k =
      if r ≤ k.val ∧ k.val < n - s then 1 / ((n - r - s : ℕ) : ℝ) else 0 := rfl

/-- For `r + s < n`, `lMeasure x (trimmedMeanWeights n r s)` equals the `(r, s)`-trimmed mean. -/
theorem lMeasure_trimmedMeanWeights {n r s : ℕ} (hrs : r + s < n) (x : Fin n → ℝ) :
    lMeasure x (trimmedMeanWeights n r s) =
      (∑ k : Fin n with r ≤ k.val ∧ k.val < n - s, TauCeti.orderStatistic k x) /
        ((n : ℝ) - r - s) := by
  have hsub : ((n - r - s : ℕ) : ℝ) = (n : ℝ) - r - s := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [lMeasure_def]; simp_rw [trimmedMeanWeights_apply]
  rw [sum_ite_const_mul, one_div_mul_eq_div, hsub]

/-- Weight vector for the `(r, s)`-mid mean, weighting the smallest `r` entries by `1 / r` and
the largest `s` entries (`n - s ≤ k.val`) by `1 / s`. -/
noncomputable def midMeanWeights (n r s : ℕ) : Fin n → ℝ :=
  fun k ↦ if k.val < r then 1 / (r : ℝ) else if n - s ≤ k.val then 1 / (s : ℝ) else 0

theorem midMeanWeights_apply (n r s : ℕ) (k : Fin n) :
    midMeanWeights n r s k =
      if k.val < r then 1 / (r : ℝ) else if n - s ≤ k.val then 1 / (s : ℝ) else 0 := rfl

/-- For `0 < r`, `0 < s`, and `r + s ≤ n`, `lMeasure x (midMeanWeights n r s)` equals the sum of
the mean of the `r` smallest entries and the mean of the `s` largest entries. -/
theorem lMeasure_midMeanWeights {n r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s ≤ n)
    (x : Fin n → ℝ) :
    lMeasure x (midMeanWeights n r s) =
      (∑ k : Fin n with k.val < r, TauCeti.orderStatistic k x) / r +
        (∑ k : Fin n with n - s ≤ k.val, TauCeti.orderStatistic k x) / s := by
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  rw [lMeasure_def]
  have hsplit : ∑ k : Fin n, midMeanWeights n r s k * TauCeti.orderStatistic k x =
      ∑ k : Fin n, ((if k.val < r then 1 / (r : ℝ) else 0) +
        (if n - s ≤ k.val then 1 / (s : ℝ) else 0)) * TauCeti.orderStatistic k x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [midMeanWeights_apply]
    by_cases hk : k.val < r
    · simp [hk, show ¬(n - s ≤ k.val) by omega]
    · simp [hk]
  rw [hsplit]; simp_rw [add_mul, Finset.sum_add_distrib, sum_ite_const_mul]
  field_simp [hr_ne, hs_ne]

/-- Weight vector for the `(r, s)`-winsorized mean. -/
noncomputable def winsorizedMeanWeights (n r s : ℕ) : Fin n → ℝ :=
  fun k ↦ (if k.val = r then (r : ℝ) / n else 0) +
    (if r ≤ k.val ∧ k.val < n - s then 1 / (n : ℝ) else 0) +
    (if k.val + 1 + s = n then (s : ℝ) / n else 0)

theorem winsorizedMeanWeights_apply (n r s : ℕ) (k : Fin n) :
    winsorizedMeanWeights n r s k = (if k.val = r then (r : ℝ) / n else 0) +
      (if r ≤ k.val ∧ k.val < n - s then 1 / (n : ℝ) else 0) +
      (if k.val + 1 + s = n then (s : ℝ) / n else 0) := rfl

/-- For `r + s + 1 < n`, `lMeasure x (winsorizedMeanWeights n r s)` equals the `(r, s)`-winsorized
mean of `x`. -/
theorem lMeasure_winsorizedMeanWeights {n r s : ℕ} (hrs : r + s + 1 < n) (x : Fin n → ℝ) :
    lMeasure x (winsorizedMeanWeights n r s) =
      ((r : ℝ) * TauCeti.orderStatistic ⟨r, by omega⟩ x +
        (∑ k : Fin n with r ≤ k.val ∧ k.val < n - s, TauCeti.orderStatistic k x) +
        (s : ℝ) * TauCeti.orderStatistic ⟨n - s - 1, by omega⟩ x) / n := by
  rw [lMeasure_def]
  let qr : Fin n := ⟨r, by omega⟩
  let qs : Fin n := ⟨n - s - 1, by omega⟩
  have hr_iff : ∀ k : Fin n, k.val = r ↔ k = qr := fun k ↦ by simp [qr, Fin.ext_iff]
  have hs_iff : ∀ k : Fin n, k.val + 1 + s = n ↔ k = qs := fun k ↦ by
    rw [Fin.ext_iff]; change k.val + 1 + s = n ↔ k.val = n - s - 1; omega
  have hcongr : ∑ k : Fin n, winsorizedMeanWeights n r s k * TauCeti.orderStatistic k x =
      ∑ k : Fin n, ((if k = qr then (r : ℝ) / n else 0) +
        (if r ≤ k.val ∧ k.val < n - s then 1 / (n : ℝ) else 0) +
        (if k = qs then (s : ℝ) / n else 0)) * TauCeti.orderStatistic k x :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [winsorizedMeanWeights_apply, hr_iff k, hs_iff k]
  rw [hcongr]; simp_rw [add_mul, Finset.sum_add_distrib, sum_ite_eq_mul, sum_ite_const_mul]; ring

/-- Weight vector for the sample range `max - min`: `-1` at `0` and `+1` at `n - 1`. -/
def rangeWeights (n : ℕ) : Fin n → ℝ :=
  fun k ↦ (if k.val + 1 = n then 1 else 0) - (if k.val = 0 then 1 else 0)

theorem rangeWeights_apply (n : ℕ) (k : Fin n) :
    rangeWeights n k = (if k.val + 1 = n then 1 else 0) - (if k.val = 0 then 1 else 0) := rfl

/-- For `2 ≤ n`, `lMeasure x (rangeWeights n)` equals `max x - min x`. -/
theorem lMeasure_rangeWeights {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    lMeasure x (rangeWeights n) =
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x -
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x := by
  have : NeZero n := ⟨by omega⟩
  have hrange : rangeWeights n = maxWeights n - minWeights n := by
    ext k; simp [rangeWeights_apply, maxWeights_apply, minWeights_apply]
  rw [hrange, lMeasure_sub, lMeasure_maxWeights, lMeasure_minWeights]

/-- Weight vector for the interquantile range `x_{(s+1)} - x_{(r+1)}`. -/
def interquantileRangeWeights (n : ℕ) (r s : Fin n) : Fin n → ℝ :=
  fun k ↦ if k = s then 1 else if k = r then -1 else 0

theorem interquantileRangeWeights_apply (n : ℕ) (r s k : Fin n) :
    interquantileRangeWeights n r s k =
      if k = s then 1 else if k = r then -1 else 0 := rfl

/-- For `r < s`, `lMeasure x (interquantileRangeWeights n r s)` equals `x_{(s+1)} - x_{(r+1)}`. -/
theorem lMeasure_interquantileRangeWeights {n : ℕ} {r s : Fin n} (hrs : r < s) (x : Fin n → ℝ) :
    lMeasure x (interquantileRangeWeights n r s) =
      TauCeti.orderStatistic s x - TauCeti.orderStatistic r x := by
  rw [lMeasure_def]
  have hcongr : ∑ k : Fin n, interquantileRangeWeights n r s k * TauCeti.orderStatistic k x =
      ∑ k : Fin n, ((if k = s then (1 : ℝ) else 0) - (if k = r then 1 else 0)) *
        TauCeti.orderStatistic k x :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [interquantileRangeWeights_apply]
      by_cases hks : k = s
      · subst hks; simp [hrs.ne']
      · by_cases hkr : k = r <;> simp [hks, hkr, hrs.ne]
  rw [hcongr]; simp_rw [sub_mul, Finset.sum_sub_distrib, sum_ite_eq_mul, one_mul]

/-- Weight vector for Gini's mean difference: `(2 / n^2) * (2 * k + 1 - n)`. -/
noncomputable def giniDiffWeights (n : ℕ) : Fin n → ℝ :=
  fun k ↦ 2 / (n : ℝ) ^ 2 * (2 * (k.val : ℝ) + 1 - (n : ℝ))

theorem giniDiffWeights_apply (n : ℕ) (k : Fin n) :
    giniDiffWeights n k = 2 / (n : ℝ) ^ 2 * (2 * (k.val : ℝ) + 1 - (n : ℝ)) := rfl

/-- `lMeasure` with `giniDiffWeights n` equals Gini's mean absolute difference
`(∑ i, ∑ j, |x i - x j|) / n^2`. -/
theorem lMeasure_giniDiffWeights {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    lMeasure x (giniDiffWeights n) =
      (∑ i : Fin n, ∑ j : Fin n, |x i - x j|) / (n : ℝ) ^ 2 := by
  let y : Fin n → ℝ := x ∘ Tuple.sort x
  have hy : Monotone y := Tuple.monotone_sort x
  have hsort : ∑ i : Fin n, ∑ j : Fin n, |x i - x j| =
      ∑ i : Fin n, ∑ j : Fin n, |y i - y j| := by
    have h1 : ∀ i : Fin n, ∑ j : Fin n, |x i - x j| = ∑ j : Fin n, |x i - y j| := fun i ↦
      ((Tuple.sort x).sum_comp Finset.univ (fun j ↦ |x i - x j|) (by simp)).symm
    simp_rw [h1]
    exact ((Tuple.sort x).sum_comp Finset.univ (fun i ↦ ∑ j : Fin n, |x i - y j|) (by simp)).symm
  have hdouble : ∑ i : Fin n, ∑ j : Fin n, |y i - y j| =
      2 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then y j - y i else 0) := by
    simp_rw [abs_sub_eq_ite_of_monotone hy, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ if j < i then y i - y j else 0), two_mul]
  have hupper : ∑ i : Fin n, ∑ j : Fin n, (if i < j then y j - y i else 0) =
      ∑ k : Fin n, (2 * (k.val : ℝ) + 1 - (n : ℝ)) * y k := by
    simp_rw [show ∀ i j : Fin n, (if i < j then y j - y i else 0) =
        (if i < j then y j else 0) - (if i < j then y i else 0) from
      fun i j ↦ by split_ifs <;> simp, Finset.sum_sub_distrib]
    have hpos_term : ∑ i : Fin n, ∑ j : Fin n, (if i < j then y j else 0) =
        ∑ k : Fin n, (k.val : ℝ) * y k := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_lt_cast_eq]
    have hneg_term : ∑ i : Fin n, ∑ j : Fin n, (if i < j then y i else 0) =
        ∑ k : Fin n, ((n : ℝ) - 1 - (k.val : ℝ)) * y k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_gt_cast_eq]
    rw [hpos_term, hneg_term, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsort, hdouble, hupper, lMeasure_def]
  simp_rw [TauCeti.orderStatistic_def, giniDiffWeights_apply, mul_assoc, ← Finset.mul_sum]
  change 2 / (n : ℝ) ^ 2 * ∑ k : Fin n, (2 * (k.val : ℝ) + 1 - (n : ℝ)) * y k = _
  ring

/-- Weight vector for the mean absolute deviation from the `q`-th quantile. -/
noncomputable def madQuantileWeights (n : ℕ) (q : Fin n) : Fin n → ℝ :=
  fun k ↦ if k < q then -(1 / (n : ℝ))
    else if k = q then (2 * (q.val : ℝ) + 1 - (n : ℝ)) / n else 1 / (n : ℝ)

theorem madQuantileWeights_apply (n : ℕ) (q k : Fin n) :
    madQuantileWeights n q k = if k < q then -(1 / (n : ℝ))
      else if k = q then (2 * (q.val : ℝ) + 1 - (n : ℝ)) / n else 1 / (n : ℝ) := rfl

/-- `lMeasure` with `madQuantileWeights n q` equals the mean absolute deviation from the
`q`-th order statistic `(∑ i, |x i - TauCeti.orderStatistic q x|) / n`. -/
theorem lMeasure_madQuantileWeights {n : ℕ} [NeZero n] (q : Fin n) (x : Fin n → ℝ) :
    lMeasure x (madQuantileWeights n q) =
      (∑ i : Fin n, |x i - TauCeti.orderStatistic q x|) / n := by
  let y : Fin n → ℝ := x ∘ Tuple.sort x
  have hy : Monotone y := Tuple.monotone_sort x
  have hsort : ∑ i : Fin n, |x i - TauCeti.orderStatistic q x| = ∑ k : Fin n, |y k - y q| := by
    rw [TauCeti.orderStatistic_def]
    exact ((Tuple.sort x).sum_comp Finset.univ (fun i ↦ |x i - y q|) (by simp)).symm
  have hlt_sum : ∑ k : Fin n, (if k < q then y q - y k else 0) =
      (q.val : ℝ) * y q - ∑ k : Fin n with k < q, y k := by
    rw [← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      card_filter_lt_cast_eq]
  have hgt_sum : ∑ k : Fin n, (if q < k then y k - y q else 0) =
      (∑ k : Fin n with q < k, y k) - ((n : ℝ) - 1 - (q.val : ℝ)) * y q := by
    rw [← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      card_filter_gt_cast_eq]
  have htotal : ∑ k : Fin n, |y k - y q| = (2 * (q.val : ℝ) + 1 - (n : ℝ)) * y q -
      (∑ k : Fin n with k < q, y k) + (∑ k : Fin n with q < k, y k) := by
    simp_rw [abs_sub_eq_ite_of_monotone hy, Finset.sum_add_distrib]; rw [hlt_sum, hgt_sum]; ring
  have hlhs : lMeasure x (madQuantileWeights n q) = ((2 * (q.val : ℝ) + 1 - (n : ℝ)) * y q -
      (∑ k : Fin n with k < q, y k) + (∑ k : Fin n with q < k, y k)) / n := by
    rw [lMeasure_def]; simp_rw [TauCeti.orderStatistic_def]
    have hdec : ∀ k : Fin n, madQuantileWeights n q k * y k =
        (if k < q then -(1 / (n : ℝ)) else 0) * y k +
          (if k = q then (2 * (q.val : ℝ) + 1 - (n : ℝ)) / n else 0) * y k +
          (if q < k then 1 / (n : ℝ) else 0) * y k := fun k ↦ by
      rw [madQuantileWeights_apply]
      rcases lt_trichotomy k q with hkq | rfl | hkq <;> simp [*, lt_asymm, ne_of_lt, ne_of_gt]
    change (∑ k : Fin n, madQuantileWeights n q k * y k) = _
    simp_rw [hdec, Finset.sum_add_distrib, sum_ite_const_mul]
    rw [show (∑ k : Fin n with k = q, y k) = y q by simp [Finset.filter_eq']]; ring
  rw [hlhs, hsort, htotal]

end TableMeasures

/-! ### 5. Non-Vacuity Benchmark Examples on `Fin 3` -/

section Benchmarks

private lemma orderStatistic_eq_iff {α : Type*} [LinearOrder α] {n : ℕ}
    (k : Fin n) (x : Fin n → α) (t : α) :
    TauCeti.orderStatistic k x = t ↔
      (k : ℕ) < (Finset.univ.filter fun i ↦ x i ≤ t).card ∧
        (Finset.univ.filter fun i ↦ x i < t).card ≤ (k : ℕ) := by
  rw [le_antisymm_iff, TauCeti.orderStatistic_le_iff, ← not_lt, TauCeti.orderStatistic_lt_iff,
    not_lt]

private lemma orderStatistic_fin3_benchmark :
    let x : Fin 3 → ℝ := ![3, 1, 4]
    TauCeti.orderStatistic 0 x = 1 ∧ TauCeti.orderStatistic 1 x = 3 ∧
      TauCeti.orderStatistic 2 x = 4 := by
  intro x; refine ⟨?_, ?_, ?_⟩ <;>
    · rw [orderStatistic_eq_iff]; simp only [Finset.card_filter, Fin.sum_univ_three]; norm_num [x]

/-- Concrete `Fin 3` evaluation of `lMeasure` on unsorted `![3, 1, 4]` with weights
`![2, -1, 5]`. -/
theorem lMeasure_fin3_benchmark : lMeasure (![3, 1, 4] : Fin 3 → ℝ) ![2, -1, 5] = 19 := by
  rcases orderStatistic_fin3_benchmark with ⟨h0, h1, h2⟩
  rw [lMeasure_def, Fin.sum_univ_three, h0, h1, h2]; norm_num

/-- Concrete `Fin 3` evaluation of `qMeasure` on unsorted `![3, 1, 4]` with a non-symmetric
`3 × 3` matrix. -/
theorem qMeasure_fin3_benchmark :
    qMeasure (![3, 1, 4] : Fin 3 → ℝ)
      (Matrix.of ![![1, 2, 0], ![0, 3, -1], ![1, 0, 2]]) = 58 := by
  rcases orderStatistic_fin3_benchmark with ⟨h0, h1, h2⟩
  rw [qMeasure_def]; simp only [Fin.sum_univ_three, Matrix.of_apply, h0, h1, h2]; norm_num

/-- Concrete `Fin 3` evaluation of `kSum` on unsorted `![3, 1, 4]` across all ranks `0, 1, 2`. -/
theorem kSum_fin3_benchmark :
    let x : Fin 3 → ℝ := ![3, 1, 4]
    kSum 0 x = 8 ∧ kSum 1 x = 7 ∧ kSum 2 x = 4 := by
  intro x; rcases orderStatistic_fin3_benchmark with ⟨h0, h1, h2⟩; refine ⟨?_, ?_, ?_⟩
  · rw [kSum_def, Finset.sum_filter, Fin.sum_univ_three]
    simp only [Fin.reduceLE, ↓reduceIte]; rw [h0, h1, h2]; norm_num
  · rw [kSum_def, Finset.sum_filter, Fin.sum_univ_three]
    simp only [Fin.reduceLE, ↓reduceIte]; rw [h1, h2]; norm_num
  · rw [kSum_def, Finset.sum_filter, Fin.sum_univ_three]
    simp only [Fin.reduceLE, ↓reduceIte]; rw [h2]; norm_num

/-- Concrete `Fin 3` evaluation of `giniDiffWeights` on unsorted `![3, 1, 4]`. -/
theorem giniDiffWeights_fin3_benchmark :
    lMeasure (![3, 1, 4] : Fin 3 → ℝ) (giniDiffWeights 3) = 4 / 3 := by
  rw [lMeasure_giniDiffWeights]; simp only [Fin.sum_univ_three]; norm_num

end Benchmarks

end Papers.arxiv_2503_18097
