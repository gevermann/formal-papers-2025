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

public import Papers.arxiv_2503_18097.Defs
public import Papers.arxiv_2503_18097.OrderAssignment

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Programming Formulations for Linear Ordered Measures

Linear programming formulations of the `k`-sum operator, the `k`-sum LP representation of
`lMeasure` (`l2Obj`) with its `Δ⁺`/`Δ⁻` decomposition (`l2PlusObj`, `l2MinusObj`), sample
`τ`-quantile loss and primal/dual LPs, and the repaired quantile-based LP (`l3RepairedObj`) with
0-indexed quantile level `τ_k = k.val / n`.

## Main declarations

- **`k`-Sum LPs**: `IsKSumPrimalFeasible`, `kSumPrimalObj`, `isLeast_kSumPrimalObj`,
  `isLeast_kSumPrimalObj_nonneg`, `IsKSumDualFeasible`, `kSumDualObj`,
  `kSumDualObj_le_kSumPrimalObj`, `isGreatest_kSumDualObj`.
- **`k`-Sum LP for `lMeasure`**: `IsL2Feasible`, `l2Obj`, `isLeast_l2Obj`, `l2PlusObj`,
  `l2MinusObj`, `isLeast_l2PlusObj`, `isGreatest_l2MinusObj`, `lMeasure_eq_l2Plus_sub_l2Minus`.
- **`τ`-Quantile loss & LPs**: `quantileLoss`, `IsQuantilePrimalFeasible`, `quantilePrimalObj`,
  `IsQuantileDualFeasible`, `quantileDualObj`, `quantileLoss_le_quantilePrimalObj`,
  `quantileDualObj_le_quantilePrimalObj`, `quantileDualObj_le_quantileLoss`,
  `isGreatest_quantileDualObj_of_bounds`, `isLeast_quantilePrimalObj_of_bounds`,
  `isLeast_quantileLoss_of_bounds`, `exists_quantile_duality`,
  `sInf_quantilePrimalObj_eq_sInf_quantileLoss`, `sSup_quantileDualObj_eq_sInf_quantilePrimalObj`,
  `isGreatest_quantileDualObj_k`, `isLeast_quantilePrimalObj_k`, `isLeast_quantileLoss_k`.
- **Repaired quantile LP**: `IsL3RepairedFeasible`, `l3RepairedObj`, `isLeast_l3RepairedObj`,
  `l3PlusObj`, `l3MinusObj`, `l3ConstRepaired`, `isLeast_l3PlusObj`, `isGreatest_l3MinusObj`,
  `lMeasure_eq_l3Plus_sub_l3Minus_add`, `lMeasure_eq_lpFormulations`.
- **Non-vacuity benchmark**: `l2_l3Repaired_fin3_benchmark`.

## Source correspondence

Formalized from `arXiv:2503.18097` (Blanco–Pozo–Puerto–Torrejon) in
`namespace Papers.«arxiv-2503.18097»`, Section 3.1: `\label{eq:ksums}`, `\label{prop:L_ksum}`,
`\label{form:L_2}`, `\label{eq:quantile_formula}`, `\label{eq:tau_sample_quantile_function}`,
`\label{form:quant_lp}`, `\label{form:quantile_linear_dual}`, `\label{theo:L_q}`,
`\label{form:L_3}`.
-/

@[expose] public section

namespace Papers.arxiv_2503_18097

open Finset

/-! ### 0. Shared Index-Counting and Weight-Splitting Helpers -/

section Helpers

private lemma card_filter_lt_cast_eq {n : ℕ} (k : Fin n) :
    ((Finset.univ.filter fun l : Fin n ↦ l < k).card : ℝ) = (k.val : ℝ) := by
  rw [show (Finset.univ.filter fun l : Fin n ↦ l < k) = Finset.Iio k by ext; simp, Fin.card_Iio]

private lemma filter_not_lt_eq_ge {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun l : Fin n ↦ ¬l < k) = Finset.univ.filter fun l : Fin n ↦ k ≤ l := by
  ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]

private lemma card_filter_ge_cast_eq {n : ℕ} (k : Fin n) :
    ((Finset.univ.filter fun l : Fin n ↦ k ≤ l).card : ℝ) = (n : ℝ) - (k.val : ℝ) := by
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun l : Fin n ↦ l < k)
  rw [filter_not_lt_eq_ge, Finset.card_univ, Fintype.card_fin,
    show (Finset.univ.filter fun l : Fin n ↦ l < k) = Finset.Iio k by ext; simp,
    Fin.card_Iio] at hcard
  have heq : (Finset.univ.filter fun l : Fin n ↦ k ≤ l).card = n - k.val := by omega
  rw [heq, Nat.cast_sub k.isLt.le]

private lemma sum_split_lt_ge {n : ℕ} (k : Fin n) (g : Fin n → ℝ) :
    (∑ l : Fin n with l < k, g l) + (∑ l : Fin n with k ≤ l, g l) = ∑ l : Fin n, g l := by
  rw [← filter_not_lt_eq_ge]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ l < k) g

private lemma sum_lDelta_mul_eq_pos_add_neg {n : ℕ} (lam f : Fin n → ℝ) :
    ∑ k : Fin n, lDelta lam k * f k =
      ∑ k ∈ posDeltaFinset lam, lDelta lam k * f k +
        ∑ k ∈ negDeltaFinset lam, lDelta lam k * f k := by
  rw [← Finset.sum_union (disjoint_posDeltaFinset_negDeltaFinset lam)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
  simp only [Finset.mem_union, mem_posDeltaFinset_iff, mem_negDeltaFinset_iff, not_or, not_lt]
    at hk
  rw [le_antisymm hk.1 hk.2, zero_mul]

private lemma lMeasure_eq_sum_posDelta_add_negDelta {n : ℕ} (x lam : Fin n → ℝ) :
    lMeasure x lam =
      ∑ k ∈ posDeltaFinset lam, lDelta lam k * kSum k x +
        ∑ k ∈ negDeltaFinset lam, lDelta lam k * kSum k x := by
  rw [lMeasure_eq_sum_lDelta_mul_kSum, sum_lDelta_mul_eq_pos_add_neg]

private lemma sum_negDelta_abs_mul {n : ℕ} (lam f : Fin n → ℝ) :
    ∑ k ∈ negDeltaFinset lam, lDelta lam k * f k =
      -∑ k ∈ negDeltaFinset lam, |lDelta lam k| * f k := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [abs_of_neg (mem_negDeltaFinset_iff.mp hk)]; ring

private lemma max_sub_max_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring

end Helpers

/-! ### 1. `k`-Sum Primal and Dual Linear Programs (`\label{eq:ksums}`) -/

section KSumLP

/-- Feasibility predicate for the `k`-sum primal LP: `x i ≤ t + v i` and `0 ≤ v i` for all
`i : Fin n`. -/
def IsKSumPrimalFeasible {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (v : Fin n → ℝ) : Prop :=
  ∀ i, x i ≤ t + v i ∧ 0 ≤ v i

theorem isKSumPrimalFeasible_def {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (v : Fin n → ℝ) :
    IsKSumPrimalFeasible x t v = (∀ i, x i ≤ t + v i ∧ 0 ≤ v i) := rfl

@[simp, grind =]
theorem isKSumPrimalFeasible_iff {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (v : Fin n → ℝ) :
    IsKSumPrimalFeasible x t v ↔ ∀ i, x i ≤ t + v i ∧ 0 ≤ v i := Iff.rfl

/-- Primal slack upper bound `x i ≤ t + v i` for a feasible `k`-sum primal pair `(t, v)`. -/
theorem IsKSumPrimalFeasible.le_add {n : ℕ} {x : Fin n → ℝ} {t : ℝ} {v : Fin n → ℝ}
    (h : IsKSumPrimalFeasible x t v) (i : Fin n) : x i ≤ t + v i := (h i).1

/-- Primal slack nonnegativity `0 ≤ v i` for a feasible `k`-sum primal pair `(t, v)`. -/
theorem IsKSumPrimalFeasible.nonneg {n : ℕ} {x : Fin n → ℝ} {t : ℝ} {v : Fin n → ℝ}
    (h : IsKSumPrimalFeasible x t v) (i : Fin n) : 0 ≤ v i := (h i).2

/-- Objective function of the `k`-sum primal LP: `(n - k.val) * t + ∑ i, v i`. -/
def kSumPrimalObj {n : ℕ} (k : Fin n) (t : ℝ) (v : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - k.val) * t + ∑ i : Fin n, v i

theorem kSumPrimalObj_def {n : ℕ} (k : Fin n) (t : ℝ) (v : Fin n → ℝ) :
    kSumPrimalObj k t v = ((n : ℝ) - k.val) * t + ∑ i : Fin n, v i := rfl

/-- Feasibility predicate for the `k`-sum dual LP: `∑ i, d i = n - k.val` and `0 ≤ d i ≤ 1`. -/
def IsKSumDualFeasible {n : ℕ} (k : Fin n) (d : Fin n → ℝ) : Prop :=
  ∑ i : Fin n, d i = (n : ℝ) - k.val ∧ ∀ i, 0 ≤ d i ∧ d i ≤ 1

theorem isKSumDualFeasible_def {n : ℕ} (k : Fin n) (d : Fin n → ℝ) :
    IsKSumDualFeasible k d = (∑ i : Fin n, d i = (n : ℝ) - k.val ∧ ∀ i, 0 ≤ d i ∧ d i ≤ 1) := rfl

@[simp, grind =]
theorem isKSumDualFeasible_iff {n : ℕ} (k : Fin n) (d : Fin n → ℝ) :
    IsKSumDualFeasible k d ↔ ∑ i : Fin n, d i = (n : ℝ) - k.val ∧ ∀ i, 0 ≤ d i ∧ d i ≤ 1 :=
  Iff.rfl

/-- Sum constraint `∑ i, d i = n - k.val` for a feasible `k`-sum dual vector `d`. -/
theorem IsKSumDualFeasible.sum_eq {n : ℕ} {k : Fin n} {d : Fin n → ℝ}
    (h : IsKSumDualFeasible k d) : ∑ i : Fin n, d i = (n : ℝ) - k.val := h.1

/-- Coordinate nonnegativity `0 ≤ d i` for a feasible `k`-sum dual vector `d`. -/
theorem IsKSumDualFeasible.nonneg {n : ℕ} {k : Fin n} {d : Fin n → ℝ}
    (h : IsKSumDualFeasible k d) (i : Fin n) : 0 ≤ d i := (h.2 i).1

/-- Coordinate upper bound `d i ≤ 1` for a feasible `k`-sum dual vector `d`. -/
theorem IsKSumDualFeasible.le_one {n : ℕ} {k : Fin n} {d : Fin n → ℝ}
    (h : IsKSumDualFeasible k d) (i : Fin n) : d i ≤ 1 := (h.2 i).2

/-- Objective function of the `k`-sum dual LP: `∑ i, d i * x i`. -/
def kSumDualObj {n : ℕ} (x d : Fin n → ℝ) : ℝ := ∑ i : Fin n, d i * x i

theorem kSumDualObj_def {n : ℕ} (x d : Fin n → ℝ) : kSumDualObj x d = ∑ i : Fin n, d i * x i := rfl

/-- Weak duality between the `k`-sum dual and primal linear programs. -/
theorem kSumDualObj_le_kSumPrimalObj {n : ℕ} (k : Fin n) {x : Fin n → ℝ} {t : ℝ}
    {v d : Fin n → ℝ} (hp : IsKSumPrimalFeasible x t v) (hd : IsKSumDualFeasible k d) :
    kSumDualObj x d ≤ kSumPrimalObj k t v := by
  rw [kSumDualObj_def, kSumPrimalObj_def]
  calc ∑ i : Fin n, d i * x i
      ≤ ∑ i : Fin n, d i * (t + v i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp.le_add i) (hd.nonneg i)
    _ = (∑ i : Fin n, d i) * t + ∑ i : Fin n, d i * v i := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ ((n : ℝ) - k.val) * t + ∑ i : Fin n, v i := by
        rw [hd.sum_eq]
        exact add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦
          mul_le_of_le_one_left (hp.nonneg i) (hd.le_one i))

private lemma isKSumPrimalFeasible_opt {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    let t := TauCeti.orderStatistic k x
    let v := fun i ↦ max (x i - t) 0
    IsKSumPrimalFeasible x t v ∧ kSumPrimalObj k t v = kSum k x := by
  intro t v
  refine ⟨fun i ↦ ⟨by linarith [le_max_left (x i - t) 0], le_max_right _ _⟩, ?_⟩
  let σ := Tuple.sort x
  let y := x ∘ σ
  have ht : t = y k := TauCeti.orderStatistic_def k x
  have hcomp : ∑ i : Fin n, v i = ∑ l : Fin n, max (y l - y k) 0 := by
    rw [← ht]; exact (σ.sum_comp Finset.univ v (by simp)).symm
  have hsplit : ∑ l : Fin n, max (y l - y k) 0 = ∑ l : Fin n, if k ≤ l then y l - y k else 0 :=
    Finset.sum_congr rfl fun l _ ↦ by
      split_ifs with hkl
      · exact max_eq_left (sub_nonneg.mpr (Tuple.monotone_sort x hkl))
      · exact max_eq_right (sub_nonpos.mpr (Tuple.monotone_sort x (le_of_not_ge hkl)))
  have hkSum : ∑ l : Fin n with k ≤ l, y l = kSum k x := by
    rw [kSum_def]; exact Finset.sum_congr rfl fun l _ ↦ (TauCeti.orderStatistic_def l x).symm
  rw [kSumPrimalObj_def, hcomp, hsplit, ← Finset.sum_filter, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, card_filter_ge_cast_eq, hkSum, ← ht]; ring

private lemma kSum_le_kSumPrimalObj {n : ℕ} (k : Fin n) {x : Fin n → ℝ} {t : ℝ} {v : Fin n → ℝ}
    (hp : IsKSumPrimalFeasible x t v) : kSum k x ≤ kSumPrimalObj k t v := by
  let σ := Tuple.sort x
  rw [kSum_def, kSumPrimalObj_def]
  calc ∑ l : Fin n with k ≤ l, TauCeti.orderStatistic l x
      = ∑ l : Fin n with k ≤ l, x (σ l) :=
        Finset.sum_congr rfl fun l _ ↦ TauCeti.orderStatistic_def l x
    _ ≤ ∑ l : Fin n with k ≤ l, (t + v (σ l)) := Finset.sum_le_sum fun l _ ↦ hp.le_add (σ l)
    _ = ((n : ℝ) - k.val) * t + ∑ l : Fin n with k ≤ l, v (σ l) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_filter_ge_cast_eq]
    _ ≤ ((n : ℝ) - k.val) * t + ∑ l : Fin n, v (σ l) :=
        add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun l _ _ ↦ hp.nonneg (σ l))
    _ = ((n : ℝ) - k.val) * t + ∑ i : Fin n, v i := by rw [σ.sum_comp Finset.univ v (by simp)]

/-- Primal LP characterization of `kSum k x` (`\label{eq:ksums}`). -/
theorem isLeast_kSumPrimalObj {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    IsLeast {r | ∃ t v, IsKSumPrimalFeasible x t v ∧ r = kSumPrimalObj k t v} (kSum k x) :=
  ⟨⟨TauCeti.orderStatistic k x, fun i ↦ max (x i - TauCeti.orderStatistic k x) 0,
    (isKSumPrimalFeasible_opt k x).1, (isKSumPrimalFeasible_opt k x).2.symm⟩,
    fun _ ⟨_, _, hp, hr⟩ ↦ hr ▸ kSum_le_kSumPrimalObj k hp⟩

/-- Nonnegative-threshold `k`-sum primal LP characterization when `∀ i, 0 ≤ x i`. -/
theorem isLeast_kSumPrimalObj_nonneg {n : ℕ} (k : Fin n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    IsLeast {r | ∃ t v, 0 ≤ t ∧ IsKSumPrimalFeasible x t v ∧ r = kSumPrimalObj k t v}
      (kSum k x) :=
  ⟨⟨TauCeti.orderStatistic k x, fun i ↦ max (x i - TauCeti.orderStatistic k x) 0,
    by rw [TauCeti.orderStatistic_def]; exact hx _,
    (isKSumPrimalFeasible_opt k x).1, (isKSumPrimalFeasible_opt k x).2.symm⟩,
    fun _ ⟨_, _, _, hp, hr⟩ ↦ hr ▸ kSum_le_kSumPrimalObj k hp⟩

private lemma isKSumDualFeasible_opt {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    let d : Fin n → ℝ := fun i ↦ if k ≤ (Tuple.sort x)⁻¹ i then 1 else 0
    IsKSumDualFeasible k d ∧ kSumDualObj x d = kSum k x := by
  intro d
  let σ := Tuple.sort x
  have hd_comp : ∀ l : Fin n, d (σ l) = if k ≤ l then 1 else 0 := fun l ↦ by simp [d, σ]
  refine ⟨⟨?_, fun i ↦ by dsimp [d]; split_ifs <;> norm_num⟩, ?_⟩
  · rw [← σ.sum_comp Finset.univ d (by simp),
      Finset.sum_congr rfl fun l _ ↦ hd_comp l, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, card_filter_ge_cast_eq]
  · rw [kSumDualObj_def, ← σ.sum_comp Finset.univ (fun i ↦ d i * x i) (by simp),
      Finset.sum_congr rfl fun l _ ↦ show d (σ l) * x (σ l) = if k ≤ l then x (σ l) else 0 by
        rw [hd_comp l]; split_ifs <;> ring,
      ← Finset.sum_filter, kSum_def]
    exact Finset.sum_congr rfl fun l _ ↦ (TauCeti.orderStatistic_def l x).symm

private lemma kSumDualObj_le_kSum {n : ℕ} (k : Fin n) {x d : Fin n → ℝ}
    (hd : IsKSumDualFeasible k d) : kSumDualObj x d ≤ kSum k x := by
  let σ := Tuple.sort x
  let y := x ∘ σ
  let c := d ∘ σ
  have hsum_c : ∑ l : Fin n, c l = (n : ℝ) - k.val := by
    simpa [c, Function.comp_apply] using (σ.sum_comp Finset.univ d (by simp)).trans hd.sum_eq
  have hdual : kSumDualObj x d = ∑ l : Fin n, c l * y l :=
    (σ.sum_comp Finset.univ (fun i ↦ d i * x i) (by simp)).symm
  have hksum : kSum k x = ∑ l : Fin n with k ≤ l, y l := by
    rw [kSum_def]; exact Finset.sum_congr rfl fun l _ ↦ TauCeti.orderStatistic_def l x
  have hc_balance : ∑ l : Fin n with k ≤ l, (1 - c l) = ∑ l : Fin n with l < k, c l := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_ge_cast_eq]
    linarith [sum_split_lt_ge k c]
  have h1 : ∑ l : Fin n with l < k, c l * (y l - y k) =
      (∑ l : Fin n with l < k, c l * y l) - (∑ l : Fin n with l < k, c l) * y k := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have h2 : ∑ l : Fin n with k ≤ l, (1 - c l) * (y k - y l) =
      (∑ l : Fin n with k ≤ l, (1 - c l)) * y k -
        ((∑ l : Fin n with k ≤ l, y l) - ∑ l : Fin n with k ≤ l, c l * y l) := by
    rw [Finset.sum_mul]; simp_rw [mul_sub, sub_mul, one_mul, Finset.sum_sub_distrib]
  have hobj_sub : kSumDualObj x d - kSum k x =
      (∑ l : Fin n with l < k, c l * (y l - y k)) +
        ∑ l : Fin n with k ≤ l, (1 - c l) * (y k - y l) := by
    rw [hdual, hksum, ← sum_split_lt_ge k (fun l ↦ c l * y l), h1, h2, hc_balance]; ring
  have hle1 : ∑ l : Fin n with l < k, c l * (y l - y k) ≤ 0 :=
    Finset.sum_nonpos fun l hl ↦ mul_nonpos_of_nonneg_of_nonpos (hd.nonneg (σ l))
      (sub_nonpos.mpr (Tuple.monotone_sort x (Finset.mem_filter.mp hl).2.le))
  have hle2 : ∑ l : Fin n with k ≤ l, (1 - c l) * (y k - y l) ≤ 0 :=
    Finset.sum_nonpos fun l hl ↦ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hd.le_one (σ l)))
      (sub_nonpos.mpr (Tuple.monotone_sort x (Finset.mem_filter.mp hl).2))
  linarith

/-- Dual LP characterization of `kSum k x` (`\label{eq:ksums}`). -/
theorem isGreatest_kSumDualObj {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    IsGreatest {r | ∃ d, IsKSumDualFeasible k d ∧ r = kSumDualObj x d} (kSum k x) :=
  ⟨⟨fun i ↦ if k ≤ (Tuple.sort x)⁻¹ i then 1 else 0,
    (isKSumDualFeasible_opt k x).1, (isKSumDualFeasible_opt k x).2.symm⟩,
    fun _ ⟨_, hd, hr⟩ ↦ hr ▸ kSumDualObj_le_kSum k hd⟩

end KSumLP

/-! ### 2. `k`-Sum LP Formulation of `lMeasure` (`\label{prop:L_ksum}`, `\label{form:L_2}`) -/

section L2Formulation

/-- Feasibility predicate for the `k`-sum LP formulation `l2Obj` of `lMeasure x lam`. -/
def IsL2Feasible {n : ℕ} (x lam : Fin n → ℝ) (t : Fin n → ℝ)
    (v d : Fin n → Fin n → ℝ) : Prop :=
  (∀ k ∈ posDeltaFinset lam, IsKSumPrimalFeasible x (t k) (fun i ↦ v i k)) ∧
    (∀ k ∈ negDeltaFinset lam, IsKSumDualFeasible k (fun i ↦ d i k))

theorem isL2Feasible_def {n : ℕ} (x lam : Fin n → ℝ) (t : Fin n → ℝ)
    (v d : Fin n → Fin n → ℝ) :
    IsL2Feasible x lam t v d =
      ((∀ k ∈ posDeltaFinset lam, IsKSumPrimalFeasible x (t k) (fun i ↦ v i k)) ∧
        (∀ k ∈ negDeltaFinset lam, IsKSumDualFeasible k (fun i ↦ d i k))) := rfl

@[simp, grind =]
theorem isL2Feasible_iff {n : ℕ} (x lam : Fin n → ℝ) (t : Fin n → ℝ)
    (v d : Fin n → Fin n → ℝ) :
    IsL2Feasible x lam t v d ↔
      (∀ k ∈ posDeltaFinset lam, IsKSumPrimalFeasible x (t k) (fun i ↦ v i k)) ∧
        (∀ k ∈ negDeltaFinset lam, IsKSumDualFeasible k (fun i ↦ d i k)) := Iff.rfl

/-- Objective function of the `k`-sum LP formulation of `lMeasure x lam`. -/
noncomputable def l2Obj {n : ℕ} (x lam t : Fin n → ℝ) (v d : Fin n → Fin n → ℝ) : ℝ :=
  ∑ k ∈ posDeltaFinset lam, lDelta lam k * kSumPrimalObj k (t k) (fun i ↦ v i k) +
    ∑ k ∈ negDeltaFinset lam, lDelta lam k * kSumDualObj x (fun i ↦ d i k)

theorem l2Obj_def {n : ℕ} (x lam t : Fin n → ℝ) (v d : Fin n → Fin n → ℝ) :
    l2Obj x lam t v d =
      ∑ k ∈ posDeltaFinset lam, lDelta lam k * kSumPrimalObj k (t k) (fun i ↦ v i k) +
        ∑ k ∈ negDeltaFinset lam, lDelta lam k * kSumDualObj x (fun i ↦ d i k) := rfl

/-- Characterization of `lMeasure x lam` as the optimal value of `l2Obj` over `IsL2Feasible`
(`\label{prop:L_ksum}`, `\label{form:L_2}`). -/
theorem isLeast_l2Obj {n : ℕ} (x lam : Fin n → ℝ) :
    IsLeast {r | ∃ t v d, IsL2Feasible x lam t v d ∧ r = l2Obj x lam t v d} (lMeasure x lam) := by
  refine ⟨⟨fun k ↦ TauCeti.orderStatistic k x,
    fun i k ↦ max (x i - TauCeti.orderStatistic k x) 0,
    fun i k ↦ if k ≤ (Tuple.sort x)⁻¹ i then 1 else 0,
    ⟨fun k _ ↦ (isKSumPrimalFeasible_opt k x).1, fun k _ ↦ (isKSumDualFeasible_opt k x).1⟩, ?_⟩, ?_⟩
  · rw [l2Obj_def, lMeasure_eq_sum_posDelta_add_negDelta]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [(isKSumPrimalFeasible_opt k x).2]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [(isKSumDualFeasible_opt k x).2]
  · rintro r ⟨t, v, d, ⟨hpos, hneg⟩, rfl⟩
    rw [lMeasure_eq_sum_posDelta_add_negDelta, l2Obj_def]
    exact add_le_add
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (kSum_le_kSumPrimalObj k (hpos k hk)) (mem_posDeltaFinset_iff.mp hk).le)
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonpos_left
        (kSumDualObj_le_kSum k (hneg k hk)) (mem_negDeltaFinset_iff.mp hk).le)

/-- Positive-difference (`Δ⁺`) minimization objective in the decoupled `k`-sum LP. -/
noncomputable def l2PlusObj {n : ℕ} (lam t : Fin n → ℝ) (v : Fin n → Fin n → ℝ) : ℝ :=
  ∑ k ∈ posDeltaFinset lam, lDelta lam k * kSumPrimalObj k (t k) (fun i ↦ v i k)

theorem l2PlusObj_def {n : ℕ} (lam t : Fin n → ℝ) (v : Fin n → Fin n → ℝ) :
    l2PlusObj lam t v =
      ∑ k ∈ posDeltaFinset lam, lDelta lam k * kSumPrimalObj k (t k) (fun i ↦ v i k) := rfl

/-- Negative-difference (`Δ⁻`) maximization objective in the decoupled `k`-sum LP. -/
noncomputable def l2MinusObj {n : ℕ} (x lam : Fin n → ℝ) (d : Fin n → Fin n → ℝ) : ℝ :=
  ∑ k ∈ negDeltaFinset lam, |lDelta lam k| * kSumDualObj x (fun i ↦ d i k)

theorem l2MinusObj_def {n : ℕ} (x lam : Fin n → ℝ) (d : Fin n → Fin n → ℝ) :
    l2MinusObj x lam d =
      ∑ k ∈ negDeltaFinset lam, |lDelta lam k| * kSumDualObj x (fun i ↦ d i k) := rfl

/-- Algebraic identity `l2Obj x lam t v d = l2PlusObj lam t v - l2MinusObj x lam d`. -/
theorem l2Obj_eq_l2PlusObj_sub_l2MinusObj {n : ℕ} (x lam t : Fin n → ℝ)
    (v d : Fin n → Fin n → ℝ) :
    l2Obj x lam t v d = l2PlusObj lam t v - l2MinusObj x lam d := by
  rw [l2Obj_def, l2PlusObj_def, l2MinusObj_def, sub_eq_add_neg, sum_negDelta_abs_mul]

/-- Optimal value of the `Δ⁺` subproblem `l2PlusObj`. -/
theorem isLeast_l2PlusObj {n : ℕ} (x lam : Fin n → ℝ) :
    IsLeast {r | ∃ t v,
        (∀ k ∈ posDeltaFinset lam, IsKSumPrimalFeasible x (t k) (fun i ↦ v i k)) ∧
        r = l2PlusObj lam t v}
      (∑ k ∈ posDeltaFinset lam, lDelta lam k * kSum k x) :=
  ⟨⟨fun k ↦ TauCeti.orderStatistic k x, fun i k ↦ max (x i - TauCeti.orderStatistic k x) 0,
    fun k _ ↦ (isKSumPrimalFeasible_opt k x).1,
    (by rw [l2PlusObj_def]; exact Finset.sum_congr rfl fun k _ ↦
      by rw [(isKSumPrimalFeasible_opt k x).2])⟩,
    fun _ ⟨_, _, hpos, hr⟩ ↦ hr ▸ Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (kSum_le_kSumPrimalObj k (hpos k hk)) (mem_posDeltaFinset_iff.mp hk).le⟩

/-- Optimal value of the `Δ⁻` subproblem `l2MinusObj`. -/
theorem isGreatest_l2MinusObj {n : ℕ} (x lam : Fin n → ℝ) :
    IsGreatest {r | ∃ d,
        (∀ k ∈ negDeltaFinset lam, IsKSumDualFeasible k (fun i ↦ d i k)) ∧
        r = l2MinusObj x lam d}
      (∑ k ∈ negDeltaFinset lam, |lDelta lam k| * kSum k x) :=
  ⟨⟨fun i k ↦ if k ≤ (Tuple.sort x)⁻¹ i then 1 else 0,
    fun k _ ↦ (isKSumDualFeasible_opt k x).1,
    (by rw [l2MinusObj_def]; exact Finset.sum_congr rfl fun k _ ↦
      by rw [(isKSumDualFeasible_opt k x).2])⟩,
    fun _ ⟨_, hneg, hr⟩ ↦ hr ▸ Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (kSumDualObj_le_kSum k (hneg k hk)) (abs_nonneg _)⟩

/-- Decoupled `Δ⁺`–`Δ⁻` decomposition of `lMeasure x lam` via `l2PlusObj` and `l2MinusObj`. -/
theorem lMeasure_eq_l2Plus_sub_l2Minus {n : ℕ} (x lam : Fin n → ℝ) :
    lMeasure x lam =
      sInf {r | ∃ t v,
        (∀ k ∈ posDeltaFinset lam, IsKSumPrimalFeasible x (t k) (fun i ↦ v i k)) ∧
        r = l2PlusObj lam t v} -
      sSup {r | ∃ d,
        (∀ k ∈ negDeltaFinset lam, IsKSumDualFeasible k (fun i ↦ d i k)) ∧
        r = l2MinusObj x lam d} := by
  rw [(isLeast_l2PlusObj x lam).csInf_eq, (isGreatest_l2MinusObj x lam).csSup_eq,
    lMeasure_eq_sum_posDelta_add_negDelta, sub_eq_add_neg, ← sum_negDelta_abs_mul]

end L2Formulation

/-! ### 3. `τ`-Quantile Loss and Primal/Dual LPs (`\label{eq:quantile_formula}`) -/

section QuantileLP

/-- Sample `τ`-quantile loss (pinball loss) at threshold `γ` on `x : Fin n → ℝ`. -/
noncomputable def quantileLoss {n : ℕ} (τ : ℝ) (x : Fin n → ℝ) (γ : ℝ) : ℝ :=
  τ * (∑ i : Fin n with γ ≤ x i, (x i - γ)) +
    (1 - τ) * (∑ i : Fin n with x i < γ, (γ - x i))

theorem quantileLoss_def {n : ℕ} (τ : ℝ) (x : Fin n → ℝ) (γ : ℝ) :
    quantileLoss τ x γ =
      τ * (∑ i : Fin n with γ ≤ x i, (x i - γ)) +
        (1 - τ) * (∑ i : Fin n with x i < γ, (γ - x i)) := rfl

/-- Rewrites `quantileLoss τ x γ` in terms of `max (x i - γ) 0` and `max (γ - x i) 0`. -/
theorem quantileLoss_eq_sum_max {n : ℕ} (τ : ℝ) (x : Fin n → ℝ) (γ : ℝ) :
    quantileLoss τ x γ =
      τ * (∑ i : Fin n, max (x i - γ) 0) + (1 - τ) * (∑ i : Fin n, max (γ - x i) 0) := by
  rw [quantileLoss_def, Finset.sum_filter, Finset.sum_filter]
  congr 2
  · exact Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with h
      · exact (max_eq_left (sub_nonneg.mpr h)).symm
      · exact (max_eq_right (sub_nonpos.mpr (le_of_not_ge h))).symm
  · exact Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with h
      · exact (max_eq_left (sub_nonneg.mpr h.le)).symm
      · exact (max_eq_right (sub_nonpos.mpr (not_lt.mp h))).symm

@[simp, grind =]
theorem quantileLoss_comp_perm {n : ℕ} (τ : ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (γ : ℝ) : quantileLoss τ (x ∘ σ) γ = quantileLoss τ x γ := by
  simp_rw [quantileLoss_eq_sum_max, Function.comp_apply]
  rw [σ.sum_comp Finset.univ (fun i ↦ max (x i - γ) 0) (by simp),
    σ.sum_comp Finset.univ (fun i ↦ max (γ - x i) 0) (by simp)]

/-- Feasibility predicate for the `τ`-quantile primal LP: `u i - v i + γ = x i` and
`0 ≤ u i`, `0 ≤ v i`. -/
def IsQuantilePrimalFeasible {n : ℕ} (x u v : Fin n → ℝ) (γ : ℝ) : Prop :=
  (∀ i, u i - v i + γ = x i) ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i)

theorem isQuantilePrimalFeasible_def {n : ℕ} (x u v : Fin n → ℝ) (γ : ℝ) :
    IsQuantilePrimalFeasible x u v γ =
      ((∀ i, u i - v i + γ = x i) ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i)) := rfl

@[simp, grind =]
theorem isQuantilePrimalFeasible_iff {n : ℕ} (x u v : Fin n → ℝ) (γ : ℝ) :
    IsQuantilePrimalFeasible x u v γ ↔
      (∀ i, u i - v i + γ = x i) ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) := Iff.rfl

/-- Objective function of the `τ`-quantile primal LP: `τ * ∑ i, u i + (1 - τ) * ∑ i, v i`. -/
def quantilePrimalObj {n : ℕ} (τ : ℝ) (u v : Fin n → ℝ) : ℝ :=
  τ * (∑ i : Fin n, u i) + (1 - τ) * (∑ i : Fin n, v i)

theorem quantilePrimalObj_def {n : ℕ} (τ : ℝ) (u v : Fin n → ℝ) :
    quantilePrimalObj τ u v = τ * (∑ i : Fin n, u i) + (1 - τ) * (∑ i : Fin n, v i) := rfl

/-- Feasibility predicate for the `τ`-quantile dual LP: `∑ i, α i = 0` and
`τ - 1 ≤ α i ≤ τ`. -/
def IsQuantileDualFeasible {n : ℕ} (τ : ℝ) (α : Fin n → ℝ) : Prop :=
  ∑ i : Fin n, α i = 0 ∧ ∀ i, τ - 1 ≤ α i ∧ α i ≤ τ

theorem isQuantileDualFeasible_def {n : ℕ} (τ : ℝ) (α : Fin n → ℝ) :
    IsQuantileDualFeasible τ α = (∑ i : Fin n, α i = 0 ∧ ∀ i, τ - 1 ≤ α i ∧ α i ≤ τ) := rfl

@[simp, grind =]
theorem isQuantileDualFeasible_iff {n : ℕ} (τ : ℝ) (α : Fin n → ℝ) :
    IsQuantileDualFeasible τ α ↔ ∑ i : Fin n, α i = 0 ∧ ∀ i, τ - 1 ≤ α i ∧ α i ≤ τ := Iff.rfl

/-- Objective function of the `τ`-quantile dual LP: `∑ i, α i * x i`. -/
def quantileDualObj {n : ℕ} (x α : Fin n → ℝ) : ℝ := ∑ i : Fin n, α i * x i

theorem quantileDualObj_def {n : ℕ} (x α : Fin n → ℝ) :
    quantileDualObj x α = ∑ i : Fin n, α i * x i := rfl

private lemma isQuantilePrimalFeasible_max {n : ℕ} (x : Fin n → ℝ) (γ : ℝ) :
    IsQuantilePrimalFeasible x (fun i ↦ max (x i - γ) 0) (fun i ↦ max (γ - x i) 0) γ :=
  ⟨fun i ↦ by have h := max_sub_max_neg (x i - γ); rw [neg_sub] at h; linarith,
    fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _⟩

/-- Exact primal realization of `quantileLoss τ x γ` at `u i = max (x i - γ) 0`,
`v i = max (γ - x i) 0`. -/
theorem quantilePrimalObj_max_eq_quantileLoss {n : ℕ} (τ : ℝ) (x : Fin n → ℝ) (γ : ℝ) :
    quantilePrimalObj τ (fun i ↦ max (x i - γ) 0) (fun i ↦ max (γ - x i) 0) =
      quantileLoss τ x γ := by rw [quantilePrimalObj_def, quantileLoss_eq_sum_max]

/-- Any feasible `(u, v, γ)` for the quantile primal LP bounds `quantileLoss τ x γ` from above,
with equality when `u i = max (x i - γ) 0` and `v i = max (γ - x i) 0`. -/
theorem quantileLoss_le_quantilePrimalObj {n : ℕ} (τ : ℝ) {x u v : Fin n → ℝ} {γ : ℝ}
    (hp : IsQuantilePrimalFeasible x u v γ) : quantileLoss τ x γ ≤ quantilePrimalObj τ u v := by
  rw [quantileLoss_eq_sum_max, quantilePrimalObj_def, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hu : max (x i - γ) 0 ≤ u i := max_le (by linarith [hp.1 i, hp.2.2 i]) (hp.2.1 i)
  have huv := max_sub_max_neg (x i - γ); rw [neg_sub] at huv
  have hdiff : v i - max (γ - x i) 0 = u i - max (x i - γ) 0 := by linarith [hp.1 i]
  have hlin : τ * u i + (1 - τ) * v i - (τ * max (x i - γ) 0 + (1 - τ) * max (γ - x i) 0) =
      τ * (u i - max (x i - γ) 0) + (1 - τ) * (v i - max (γ - x i) 0) := by ring
  rw [hdiff] at hlin
  linarith

/-- Weak duality between the `τ`-quantile dual and primal linear programs. -/
theorem quantileDualObj_le_quantilePrimalObj {n : ℕ} (τ : ℝ) {x u v α : Fin n → ℝ} {γ : ℝ}
    (hp : IsQuantilePrimalFeasible x u v γ) (hd : IsQuantileDualFeasible τ α) :
    quantileDualObj x α ≤ quantilePrimalObj τ u v := by
  rw [quantileDualObj_def, quantilePrimalObj_def]
  calc ∑ i : Fin n, α i * x i
      = ∑ i : Fin n, α i * (u i - v i + γ) := Finset.sum_congr rfl fun i _ ↦ by rw [hp.1 i]
    _ = (∑ i : Fin n, α i * u i) + (∑ i : Fin n, (-α i) * v i) + γ * ∑ i : Fin n, α i := by
        simp_rw [mul_add, mul_sub, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
    _ = (∑ i : Fin n, α i * u i) + ∑ i : Fin n, (-α i) * v i := by rw [hd.1, mul_zero, add_zero]
    _ ≤ τ * (∑ i : Fin n, u i) + (1 - τ) * (∑ i : Fin n, v i) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact add_le_add
          (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd.2 i).2 (hp.2.1 i))
          (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (by linarith [(hd.2 i).1]) (hp.2.2 i))

/-- Every feasible `τ`-quantile dual vector `α` bounds `quantileLoss τ x γ` from below. -/
theorem quantileDualObj_le_quantileLoss {n : ℕ} (τ : ℝ) {x α : Fin n → ℝ} (γ : ℝ)
    (hd : IsQuantileDualFeasible τ α) : quantileDualObj x α ≤ quantileLoss τ x γ := by
  rw [← quantilePrimalObj_max_eq_quantileLoss τ x γ]
  exact quantileDualObj_le_quantilePrimalObj τ (isQuantilePrimalFeasible_max x γ) hd

private lemma isQuantileDualFeasible_shift_iff {n : ℕ} (k : Fin n) (α : Fin n → ℝ) :
    IsQuantileDualFeasible ((k.val : ℝ) / n) α ↔
      IsKSumDualFeasible k (fun i ↦ α i + (1 - (k.val : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) k.isLt)
  have hsum : ∑ i : Fin n, (α i + (1 - (k.val : ℝ) / n)) =
      (∑ i : Fin n, α i) + ((n : ℝ) - k.val) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  rw [isQuantileDualFeasible_iff, isKSumDualFeasible_iff, hsum]
  exact ⟨fun ⟨h0, hb⟩ ↦ ⟨by linarith, fun i ↦ ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩⟩,
    fun ⟨hs, hb⟩ ↦ ⟨by linarith, fun i ↦ ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩⟩⟩

private lemma isQuantileDualFeasible_k_opt {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    let α : Fin n → ℝ :=
      fun i ↦ (if k ≤ (Tuple.sort x)⁻¹ i then 1 else 0) - (1 - (k.val : ℝ) / n)
    IsQuantileDualFeasible ((k.val : ℝ) / n) α ∧
      quantileDualObj x α = kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i := by
  intro α
  let d : Fin n → ℝ := fun i ↦ if k ≤ (Tuple.sort x)⁻¹ i then 1 else 0
  have hd := isKSumDualFeasible_opt k x
  have hshift : (fun i ↦ α i + (1 - (k.val : ℝ) / n)) = d := by funext i; dsimp [α, d]; ring
  refine ⟨(isQuantileDualFeasible_shift_iff k α).mpr (hshift ▸ hd.1), ?_⟩
  rw [quantileDualObj_def, ← hd.2, kSumDualObj_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp [α, d]; ring

/-- Dual LP attainment at `τ = k.val / n`: optimal value `kSum k x - (1 - k.val / n) * ∑ i, x i`. -/
theorem isGreatest_quantileDualObj_k {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    IsGreatest
      {r | ∃ α, IsQuantileDualFeasible ((k.val : ℝ) / n) α ∧ r = quantileDualObj x α}
      (kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i) := by
  refine ⟨⟨fun i ↦ (if k ≤ (Tuple.sort x)⁻¹ i then 1 else 0) - (1 - (k.val : ℝ) / n),
    (isQuantileDualFeasible_k_opt k x).1, (isQuantileDualFeasible_k_opt k x).2.symm⟩, ?_⟩
  rintro r ⟨α, hα, rfl⟩
  let d : Fin n → ℝ := fun i ↦ α i + (1 - (k.val : ℝ) / n)
  have hd : IsKSumDualFeasible k d := (isQuantileDualFeasible_shift_iff k α).mp hα
  have hval : quantileDualObj x α = kSumDualObj x d - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i := by
    rw [quantileDualObj_def, kSumDualObj_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [d]; ring
  rw [hval]; linarith [kSumDualObj_le_kSum k (x := x) hd]

private lemma quantileLoss_k_orderStatistic {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    quantileLoss ((k.val : ℝ) / n) x (TauCeti.orderStatistic k x) =
      kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i := by
  let σ := Tuple.sort x
  let y := x ∘ σ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) k.isLt)
  have hyk : TauCeti.orderStatistic k x = y k := TauCeti.orderStatistic_def k x
  have hkSum_y : ∑ l : Fin n with k ≤ l, y l = kSum k x := by
    rw [kSum_def]; exact Finset.sum_congr rfl fun l _ ↦ (TauCeti.orderStatistic_def l x).symm
  have hlt_y : ∑ l : Fin n with l < k, y l = (∑ i : Fin n, x i) - kSum k x := by
    have hsum_y : ∑ l : Fin n, y l = ∑ i : Fin n, x i := σ.sum_comp Finset.univ x (by simp)
    linarith [sum_split_lt_ge k y]
  have hpos_sum : ∑ i : Fin n, max (x i - y k) 0 = kSum k x - ((n : ℝ) - k.val) * y k := by
    rw [← σ.sum_comp Finset.univ (fun i ↦ max (x i - y k) 0) (by simp),
      Finset.sum_congr rfl fun l _ ↦ show max (x (σ l) - y k) 0 =
        if k ≤ l then y l - y k else 0 by
      split_ifs with hkl
      · exact max_eq_left (sub_nonneg.mpr (Tuple.monotone_sort x hkl))
      · exact max_eq_right (sub_nonpos.mpr (Tuple.monotone_sort x (le_of_not_ge hkl)))]
    rw [← Finset.sum_filter, Finset.sum_sub_distrib, hkSum_y, Finset.sum_const, nsmul_eq_mul,
      card_filter_ge_cast_eq]
  have hneg_sum : ∑ i : Fin n, max (y k - x i) 0 =
      (k.val : ℝ) * y k - ((∑ i : Fin n, x i) - kSum k x) := by
    rw [← σ.sum_comp Finset.univ (fun i ↦ max (y k - x i) 0) (by simp),
      Finset.sum_congr rfl fun l _ ↦ show max (y k - x (σ l)) 0 =
        if l < k then y k - y l else 0 by
      split_ifs with hlk
      · exact max_eq_left (sub_nonneg.mpr (Tuple.monotone_sort x hlk.le))
      · exact max_eq_right (sub_nonpos.mpr (Tuple.monotone_sort x (not_lt.mp hlk)))]
    rw [← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      card_filter_lt_cast_eq, hlt_y]
  rw [quantileLoss_eq_sum_max, hyk, hpos_sum, hneg_sum]
  field_simp [hn_pos.ne']; ring

/-- Primal LP attainment at `τ = k.val / n`: optimal value
`kSum k x - (1 - k.val / n) * ∑ i, x i`. -/
theorem isLeast_quantilePrimalObj_k {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    IsLeast
      {r | ∃ u v γ, IsQuantilePrimalFeasible x u v γ ∧
        r = quantilePrimalObj ((k.val : ℝ) / n) u v}
      (kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i) :=
  ⟨⟨fun i ↦ max (x i - TauCeti.orderStatistic k x) 0,
    fun i ↦ max (TauCeti.orderStatistic k x - x i) 0, TauCeti.orderStatistic k x,
    isQuantilePrimalFeasible_max x _,
    by rw [quantilePrimalObj_max_eq_quantileLoss, quantileLoss_k_orderStatistic]⟩,
    fun _ ⟨_, _, _, hp, hr⟩ ↦ by
      rw [hr, ← (isQuantileDualFeasible_k_opt k x).2]
      exact quantileDualObj_le_quantilePrimalObj ((k.val : ℝ) / n) hp
        (isQuantileDualFeasible_k_opt k x).1⟩

/-- Attainment of the minimum sample `τ`-quantile loss at `τ = k.val / n` by
`TauCeti.orderStatistic k x`. -/
theorem isLeast_quantileLoss_k {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    IsLeast {r | ∃ γ : ℝ, r = quantileLoss ((k.val : ℝ) / n) x γ}
      (kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i) :=
  ⟨⟨TauCeti.orderStatistic k x, (quantileLoss_k_orderStatistic k x).symm⟩, fun _ ⟨γ, hr⟩ ↦ by
    rw [hr, ← (isQuantileDualFeasible_k_opt k x).2]
    exact quantileDualObj_le_quantileLoss ((k.val : ℝ) / n) γ (isQuantileDualFeasible_k_opt k x).1⟩

private lemma sum_split_lt_eq_gt {n : ℕ} (m : Fin n) (g : Fin n → ℝ) :
    (∑ l : Fin n with l < m, g l) + g m + (∑ l : Fin n with m < l, g l) = ∑ l : Fin n, g l := by
  have hm : ∑ l : Fin n with m ≤ l, g l = g m + ∑ l : Fin n with m < l, g l := by
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.add_sum_erase Finset.univ (fun l ↦ if m < l then g l else 0) (Finset.mem_univ m)]
    simp only [le_refl, ↓reduceIte, lt_self_iff_false, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hne : m ≠ l := (Finset.mem_erase.mp hl).1.symm
    simp only [le_iff_eq_or_lt, hne, false_or]
  rw [add_assoc, ← hm, sum_split_lt_ge]

private lemma card_filter_gt_cast_eq {n : ℕ} (m : Fin n) :
    ((Finset.univ.filter fun l : Fin n ↦ m < l).card : ℝ) = (n : ℝ) - (m.val : ℝ) - 1 := by
  have hsplit := sum_split_lt_eq_gt m (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    at hsplit
  rw [card_filter_lt_cast_eq] at hsplit
  linarith

private lemma isQuantileDualFeasible_of_bounds_opt {n : ℕ} (m : Fin n) {τ : ℝ}
    (hm_lo : (m.val : ℝ) ≤ τ * n) (hm_hi : τ * n ≤ (m.val : ℝ) + 1) (x : Fin n → ℝ) :
    let α : Fin n → ℝ := fun i ↦
      let l := (Tuple.sort x)⁻¹ i
      if m < l then τ else if l < m then τ - 1 else (m.val : ℝ) + τ - τ * n
    IsQuantileDualFeasible τ α ∧
      quantileDualObj x α = quantileLoss τ x (TauCeti.orderStatistic m x) := by
  intro α
  let σ := Tuple.sort x
  let y := x ∘ σ
  have hα_comp : ∀ l : Fin n,
      α (σ l) = if m < l then τ else if l < m then τ - 1 else (m.val : ℝ) + τ - τ * n :=
    fun l ↦ by simp [α, σ]
  have hα_lt : ∀ {l : Fin n}, l < m → α (σ l) = τ - 1 := fun hlt ↦ by
    rw [hα_comp]; simp [hlt, not_lt.mpr hlt.le]
  have hα_gt : ∀ {l : Fin n}, m < l → α (σ l) = τ := fun hgt ↦ by
    rw [hα_comp]; simp [hgt]
  have hdual_sum : ∑ i : Fin n, α i = 0 := by
    rw [← σ.sum_comp Finset.univ α (by simp), ← sum_split_lt_eq_gt m (fun l ↦ α (σ l))]
    have h1 : ∑ l : Fin n with l < m, α (σ l) = (m.val : ℝ) * (τ - 1) := by
      rw [Finset.sum_congr rfl fun l hl ↦ hα_lt (Finset.mem_filter.mp hl).2,
        Finset.sum_const, nsmul_eq_mul, card_filter_lt_cast_eq]
    have h2 : ∑ l : Fin n with m < l, α (σ l) = ((n : ℝ) - (m.val : ℝ) - 1) * τ := by
      rw [Finset.sum_congr rfl fun l hl ↦ hα_gt (Finset.mem_filter.mp hl).2,
        Finset.sum_const, nsmul_eq_mul, card_filter_gt_cast_eq]
    have hm_val : α (σ m) = (m.val : ℝ) + τ - τ * n := by simp [hα_comp]
    rw [h1, hm_val, h2]; ring
  have hdual_bounds : ∀ i : Fin n, τ - 1 ≤ α i ∧ α i ≤ τ := by
    intro i; dsimp [α]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hdual_val : quantileDualObj x α =
      (∑ l : Fin n with l < m, (τ - 1) * y l) + ((m.val : ℝ) + τ - τ * n) * y m +
        ∑ l : Fin n with m < l, τ * y l := by
    rw [quantileDualObj_def, ← σ.sum_comp Finset.univ (fun i ↦ α i * x i) (by simp)]
    change ∑ l : Fin n, α (σ l) * y l = _
    rw [← sum_split_lt_eq_gt m (fun l ↦ α (σ l) * y l)]
    have h1 : ∑ l : Fin n with l < m, α (σ l) * y l = ∑ l : Fin n with l < m, (τ - 1) * y l :=
      Finset.sum_congr rfl fun l hl ↦ by rw [hα_lt (Finset.mem_filter.mp hl).2]
    have h2 : ∑ l : Fin n with m < l, α (σ l) * y l = ∑ l : Fin n with m < l, τ * y l :=
      Finset.sum_congr rfl fun l hl ↦ by rw [hα_gt (Finset.mem_filter.mp hl).2]
    have hm_val : α (σ m) * y m = ((m.val : ℝ) + τ - τ * n) * y m := by simp [hα_comp]
    rw [h1, hm_val, h2]
  have hloss_val : quantileLoss τ x (TauCeti.orderStatistic m x) =
      (∑ l : Fin n with l < m, (τ - 1) * y l) + ((m.val : ℝ) + τ - τ * n) * y m +
        ∑ l : Fin n with m < l, τ * y l := by
    have hym : TauCeti.orderStatistic m x = y m := TauCeti.orderStatistic_def m x
    have hpos : ∑ i : Fin n, max (x i - y m) 0 =
        (∑ l : Fin n with m < l, y l) - ((n : ℝ) - (m.val : ℝ) - 1) * y m := by
      rw [← σ.sum_comp Finset.univ (fun i ↦ max (x i - y m) 0) (by simp)]
      change ∑ l : Fin n, max (y l - y m) 0 = _
      rw [← sum_split_lt_eq_gt m (fun l ↦ max (y l - y m) 0)]
      have hl0 : ∑ l : Fin n with l < m, max (y l - y m) 0 = 0 :=
        Finset.sum_eq_zero fun l hl ↦ max_eq_right (sub_nonpos.mpr
          (Tuple.monotone_sort x (Finset.mem_filter.mp hl).2.le))
      have hgt : ∑ l : Fin n with m < l, max (y l - y m) 0 =
          (∑ l : Fin n with m < l, y l) - ((n : ℝ) - (m.val : ℝ) - 1) * y m := by
        rw [Finset.sum_congr rfl fun l hl ↦ max_eq_left (sub_nonneg.mpr
            (Tuple.monotone_sort x (Finset.mem_filter.mp hl).2.le)),
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_filter_gt_cast_eq]
      rw [hl0, sub_self, max_self, zero_add, zero_add, hgt]
    have hneg : ∑ i : Fin n, max (y m - x i) 0 =
        (m.val : ℝ) * y m - ∑ l : Fin n with l < m, y l := by
      rw [← σ.sum_comp Finset.univ (fun i ↦ max (y m - x i) 0) (by simp)]
      change ∑ l : Fin n, max (y m - y l) 0 = _
      rw [← sum_split_lt_eq_gt m (fun l ↦ max (y m - y l) 0)]
      have hlt : ∑ l : Fin n with l < m, max (y m - y l) 0 =
          (m.val : ℝ) * y m - ∑ l : Fin n with l < m, y l := by
        rw [Finset.sum_congr rfl fun l hl ↦ max_eq_left (sub_nonneg.mpr
            (Tuple.monotone_sort x (Finset.mem_filter.mp hl).2.le)),
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_filter_lt_cast_eq]
      have hgt0 : ∑ l : Fin n with m < l, max (y m - y l) 0 = 0 :=
        Finset.sum_eq_zero fun l hl ↦ max_eq_right (sub_nonpos.mpr
          (Tuple.monotone_sort x (Finset.mem_filter.mp hl).2.le))
      rw [sub_self, max_self, add_zero, hgt0, add_zero, hlt]
    rw [quantileLoss_eq_sum_max, hym, hpos, hneg]
    simp_rw [← Finset.mul_sum, mul_sub]
    have hsub : (τ - 1) * ∑ l : Fin n with l < m, y l =
        -((1 - τ) * ∑ l : Fin n with l < m, y l) := by ring
    rw [hsub]; ring
  exact ⟨⟨hdual_sum, hdual_bounds⟩, hdual_val.trans hloss_val.symm⟩

private lemma exists_rank_of_Icc {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ m : Fin n, (m.val : ℝ) ≤ τ * n ∧ τ * n ≤ (m.val : ℝ) + 1 := by
  let S : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ (m.val : ℝ) ≤ τ * n
  have hS : S.Nonempty := ⟨⟨0, hn⟩, by simp [S, mul_nonneg hτ.1 (Nat.cast_nonneg n)]⟩
  refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, ?_⟩
  by_cases hm : (S.max' hS).val + 1 < n
  · have hnot : (⟨(S.max' hS).val + 1, hm⟩ : Fin n) ∉ S := fun hmem ↦ by
      have hle : (⟨(S.max' hS).val + 1, hm⟩ : Fin n) ≤ S.max' hS := Finset.le_max' S _ hmem
      simp only [Fin.le_def] at hle; omega
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le, Nat.cast_add,
      Nat.cast_one] at hnot
    exact hnot.le
  · have hm_lt := (S.max' hS).isLt
    have hm_eq : ((S.max' hS).val : ℝ) + 1 = n := by exact_mod_cast (by omega : _ = n)
    rw [hm_eq]
    simpa using mul_le_mul_of_nonneg_right hτ.2 (Nat.cast_nonneg n)

/-- General `τ`-quantile dual LP attainment whenever `m.val ≤ τ * n ≤ m.val + 1`
(`\label{form:quantile_linear_dual}`). -/
theorem isGreatest_quantileDualObj_of_bounds {n : ℕ} (m : Fin n) {τ : ℝ}
    (hm_lo : (m.val : ℝ) ≤ τ * n) (hm_hi : τ * n ≤ (m.val : ℝ) + 1) (x : Fin n → ℝ) :
    IsGreatest {r | ∃ α, IsQuantileDualFeasible τ α ∧ r = quantileDualObj x α}
      (quantileLoss τ x (TauCeti.orderStatistic m x)) :=
  ⟨⟨_, (isQuantileDualFeasible_of_bounds_opt m hm_lo hm_hi x).1,
    (isQuantileDualFeasible_of_bounds_opt m hm_lo hm_hi x).2.symm⟩, fun _ ⟨_, hd, hr⟩ ↦
    hr ▸ quantileDualObj_le_quantileLoss τ (TauCeti.orderStatistic m x) hd⟩

/-- General `τ`-quantile primal LP attainment whenever `m.val ≤ τ * n ≤ m.val + 1`
(`\label{form:quant_lp}`). -/
theorem isLeast_quantilePrimalObj_of_bounds {n : ℕ} (m : Fin n) {τ : ℝ}
    (hm_lo : (m.val : ℝ) ≤ τ * n) (hm_hi : τ * n ≤ (m.val : ℝ) + 1) (x : Fin n → ℝ) :
    IsLeast {r | ∃ u v γ, IsQuantilePrimalFeasible x u v γ ∧ r = quantilePrimalObj τ u v}
      (quantileLoss τ x (TauCeti.orderStatistic m x)) :=
  ⟨⟨fun i ↦ max (x i - TauCeti.orderStatistic m x) 0,
    fun i ↦ max (TauCeti.orderStatistic m x - x i) 0, TauCeti.orderStatistic m x,
    isQuantilePrimalFeasible_max x _, (quantilePrimalObj_max_eq_quantileLoss τ x _).symm⟩,
    fun _ ⟨_, _, _, hp, hr⟩ ↦ by
      rw [hr, ← (isQuantileDualFeasible_of_bounds_opt m hm_lo hm_hi x).2]
      exact quantileDualObj_le_quantilePrimalObj τ hp
        (isQuantileDualFeasible_of_bounds_opt m hm_lo hm_hi x).1⟩

/-- General attainment of the minimum sample `τ`-quantile loss at `TauCeti.orderStatistic m x`
whenever `m.val ≤ τ * n ≤ m.val + 1` (`\label{eq:quantile_formula}`). -/
theorem isLeast_quantileLoss_of_bounds {n : ℕ} (m : Fin n) {τ : ℝ}
    (hm_lo : (m.val : ℝ) ≤ τ * n) (hm_hi : τ * n ≤ (m.val : ℝ) + 1) (x : Fin n → ℝ) :
    IsLeast {r | ∃ γ : ℝ, r = quantileLoss τ x γ}
      (quantileLoss τ x (TauCeti.orderStatistic m x)) :=
  ⟨⟨TauCeti.orderStatistic m x, rfl⟩, fun _ ⟨γ, hr⟩ ↦ by
    rw [hr, ← (isQuantileDualFeasible_of_bounds_opt m hm_lo hm_hi x).2]
    exact quantileDualObj_le_quantileLoss τ γ
      (isQuantileDualFeasible_of_bounds_opt m hm_lo hm_hi x).1⟩

/-- Strong duality and rank-`m` order-statistic attainment for arbitrary `τ ∈ [0, 1]`
(`\label{eq:quantile_formula}`, `\label{form:quant_lp}`, `\label{form:quantile_linear_dual}`). -/
theorem exists_quantile_duality {n : ℕ} [NeZero n] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → ℝ) :
    ∃ m : Fin n,
      IsGreatest {r | ∃ α, IsQuantileDualFeasible τ α ∧ r = quantileDualObj x α}
        (quantileLoss τ x (TauCeti.orderStatistic m x)) ∧
      IsLeast {r | ∃ u v γ, IsQuantilePrimalFeasible x u v γ ∧ r = quantilePrimalObj τ u v}
        (quantileLoss τ x (TauCeti.orderStatistic m x)) ∧
      IsLeast {r | ∃ γ : ℝ, r = quantileLoss τ x γ}
        (quantileLoss τ x (TauCeti.orderStatistic m x)) := by
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_rank_of_Icc (NeZero.pos n) hτ
  exact ⟨m, isGreatest_quantileDualObj_of_bounds m hm_lo hm_hi x,
    isLeast_quantilePrimalObj_of_bounds m hm_lo hm_hi x,
    isLeast_quantileLoss_of_bounds m hm_lo hm_hi x⟩

/-- Equivalence of the quantile primal LP infimum and the minimum pinball loss for all
`τ ∈ [0, 1]` (`\label{form:quant_lp}`). -/
theorem sInf_quantilePrimalObj_eq_sInf_quantileLoss {n : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → ℝ) :
    sInf {r | ∃ u v γ, IsQuantilePrimalFeasible x u v γ ∧ r = quantilePrimalObj τ u v} =
      sInf {r | ∃ γ : ℝ, r = quantileLoss τ x γ} := by
  by_cases hn : n = 0
  · subst hn
    have hp : {r | ∃ u v γ, IsQuantilePrimalFeasible x u v γ ∧ r = quantilePrimalObj τ u v} =
        {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, _, _, hr⟩ ↦ by simpa [quantilePrimalObj_def] using hr,
        fun hr ↦ ⟨fun i ↦ max (x i - 0) 0, fun i ↦ max (0 - x i) 0, 0,
          isQuantilePrimalFeasible_max x 0, by simp [hr, quantilePrimalObj_def]⟩⟩
    have hl : {r | ∃ γ : ℝ, r = quantileLoss τ x γ} = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hr⟩ ↦ by simpa [quantileLoss_def] using hr,
        fun hr ↦ ⟨0, by simp [hr, quantileLoss_def]⟩⟩
    rw [hp, hl]
  · obtain ⟨m, hm_lo, hm_hi⟩ := exists_rank_of_Icc (Nat.pos_of_ne_zero hn) hτ
    rw [(isLeast_quantilePrimalObj_of_bounds m hm_lo hm_hi x).csInf_eq,
      (isLeast_quantileLoss_of_bounds m hm_lo hm_hi x).csInf_eq]

/-- Strong LP duality between the `τ`-quantile dual maximization and primal minimization problems
for all `τ ∈ [0, 1]` (`\label{form:quant_lp}`, `\label{form:quantile_linear_dual}`). -/
theorem sSup_quantileDualObj_eq_sInf_quantilePrimalObj {n : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → ℝ) :
    sSup {r | ∃ α, IsQuantileDualFeasible τ α ∧ r = quantileDualObj x α} =
      sInf {r | ∃ u v γ, IsQuantilePrimalFeasible x u v γ ∧ r = quantilePrimalObj τ u v} := by
  by_cases hn : n = 0
  · subst hn
    have hd : {r | ∃ α, IsQuantileDualFeasible τ α ∧ r = quantileDualObj x α} = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ by simpa [quantileDualObj_def] using hr,
        fun hr ↦ ⟨0, ⟨by simp, fun i ↦ i.elim0⟩, by simp [hr, quantileDualObj_def]⟩⟩
    have hp : {r | ∃ u v γ, IsQuantilePrimalFeasible x u v γ ∧ r = quantilePrimalObj τ u v} =
        {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, _, _, hr⟩ ↦ by simpa [quantilePrimalObj_def] using hr,
        fun hr ↦ ⟨fun i ↦ max (x i - 0) 0, fun i ↦ max (0 - x i) 0, 0,
          isQuantilePrimalFeasible_max x 0, by simp [hr, quantilePrimalObj_def]⟩⟩
    rw [hd, hp, csSup_singleton, csInf_singleton]
  · obtain ⟨m, hm_lo, hm_hi⟩ := exists_rank_of_Icc (Nat.pos_of_ne_zero hn) hτ
    rw [(isGreatest_quantileDualObj_of_bounds m hm_lo hm_hi x).csSup_eq,
      (isLeast_quantilePrimalObj_of_bounds m hm_lo hm_hi x).csInf_eq]

end QuantileLP

/-! ### 4. Repaired Quantile-Based LP for `lMeasure` (`\label{theo:L_q}`, `\label{form:L_3}`) -/

section L3RepairedFormulation

/-- Feasibility predicate for the repaired quantile-based LP computing `lMeasure x lam` with
0-indexed quantile levels `τ_k = k.val / n`. -/
def IsL3RepairedFeasible {n : ℕ} (x lam : Fin n → ℝ) (u v α : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) : Prop :=
  (∀ k ∈ posDeltaFinset lam,
    IsQuantilePrimalFeasible x (fun i ↦ u i k) (fun i ↦ v i k) (γ k)) ∧
    (∀ k ∈ negDeltaFinset lam, IsQuantileDualFeasible ((k.val : ℝ) / n) (fun i ↦ α i k))

theorem isL3RepairedFeasible_def {n : ℕ} (x lam : Fin n → ℝ) (u v α : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) :
    IsL3RepairedFeasible x lam u v α γ =
      ((∀ k ∈ posDeltaFinset lam,
        IsQuantilePrimalFeasible x (fun i ↦ u i k) (fun i ↦ v i k) (γ k)) ∧
        (∀ k ∈ negDeltaFinset lam,
          IsQuantileDualFeasible ((k.val : ℝ) / n) (fun i ↦ α i k))) := rfl

@[simp, grind =]
theorem isL3RepairedFeasible_iff {n : ℕ} (x lam : Fin n → ℝ) (u v α : Fin n → Fin n → ℝ)
    (γ : Fin n → ℝ) :
    IsL3RepairedFeasible x lam u v α γ ↔
      (∀ k ∈ posDeltaFinset lam,
        IsQuantilePrimalFeasible x (fun i ↦ u i k) (fun i ↦ v i k) (γ k)) ∧
        (∀ k ∈ negDeltaFinset lam,
          IsQuantileDualFeasible ((k.val : ℝ) / n) (fun i ↦ α i k)) := Iff.rfl

/-- Objective function of the repaired quantile-based LP for `lMeasure x lam`. -/
noncomputable def l3RepairedObj {n : ℕ} (x lam : Fin n → ℝ)
    (u v α : Fin n → Fin n → ℝ) : ℝ :=
  ∑ k ∈ posDeltaFinset lam,
    lDelta lam k * quantilePrimalObj ((k.val : ℝ) / n) (fun i ↦ u i k) (fun i ↦ v i k) +
  ∑ k ∈ negDeltaFinset lam, lDelta lam k * quantileDualObj x (fun i ↦ α i k) +
  ∑ k : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i

theorem l3RepairedObj_def {n : ℕ} (x lam : Fin n → ℝ) (u v α : Fin n → Fin n → ℝ) :
    l3RepairedObj x lam u v α =
      ∑ k ∈ posDeltaFinset lam,
        lDelta lam k * quantilePrimalObj ((k.val : ℝ) / n) (fun i ↦ u i k) (fun i ↦ v i k) +
      ∑ k ∈ negDeltaFinset lam, lDelta lam k * quantileDualObj x (fun i ↦ α i k) +
      ∑ k : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i := rfl

private lemma lMeasure_eq_quantile_split {n : ℕ} (x lam : Fin n → ℝ) :
    lMeasure x lam =
      ∑ k ∈ posDeltaFinset lam,
        lDelta lam k * (kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i) +
      ∑ k ∈ negDeltaFinset lam,
        lDelta lam k * (kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i) +
      ∑ k : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i := by
  have hconst : ∑ k : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i =
      ∑ k ∈ posDeltaFinset lam, lDelta lam k * ((1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i) +
        ∑ k ∈ negDeltaFinset lam, lDelta lam k * ((1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i) := by
    rw [← sum_lDelta_mul_eq_pos_add_neg lam (fun k ↦ (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i)]
    exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  rw [lMeasure_eq_sum_posDelta_add_negDelta, hconst]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Repaired quantile-based LP characterization of `lMeasure x lam` (`\label{theo:L_q}`,
`\label{form:L_3}` with 0-indexed `τ_k = k.val / n`). -/
theorem isLeast_l3RepairedObj {n : ℕ} (x lam : Fin n → ℝ) :
    IsLeast {r | ∃ u v γ α, IsL3RepairedFeasible x lam u v α γ ∧ r = l3RepairedObj x lam u v α}
      (lMeasure x lam) := by
  refine ⟨⟨fun i k ↦ max (x i - TauCeti.orderStatistic k x) 0,
    fun i k ↦ max (TauCeti.orderStatistic k x - x i) 0, fun k ↦ TauCeti.orderStatistic k x,
    fun i k ↦ (if k ≤ (Tuple.sort x)⁻¹ i then 1 else 0) - (1 - (k.val : ℝ) / n),
    ⟨fun k _ ↦ isQuantilePrimalFeasible_max x _, fun k _ ↦ (isQuantileDualFeasible_k_opt k x).1⟩,
    ?_⟩, ?_⟩
  · rw [l3RepairedObj_def, lMeasure_eq_quantile_split]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [quantilePrimalObj_max_eq_quantileLoss, quantileLoss_k_orderStatistic]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [(isQuantileDualFeasible_k_opt k x).2]
  · rintro r ⟨u, v, γ, α, ⟨hpos, hneg⟩, rfl⟩
    rw [lMeasure_eq_quantile_split, l3RepairedObj_def]
    exact add_le_add (add_le_add
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ((isLeast_quantilePrimalObj_k k x).2
        ⟨fun i ↦ u i k, fun i ↦ v i k, γ k, hpos k hk, rfl⟩) (mem_posDeltaFinset_iff.mp hk).le)
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonpos_left ((isGreatest_quantileDualObj_k k x).2
        ⟨fun i ↦ α i k, hneg k hk, rfl⟩) (mem_negDeltaFinset_iff.mp hk).le)) le_rfl

/-- Positive-difference (`Δ⁺`) minimization objective in the decoupled repaired quantile LP. -/
noncomputable def l3PlusObj {n : ℕ} (lam : Fin n → ℝ) (u v : Fin n → Fin n → ℝ) : ℝ :=
  ∑ k ∈ posDeltaFinset lam,
    lDelta lam k * quantilePrimalObj ((k.val : ℝ) / n) (fun i ↦ u i k) (fun i ↦ v i k)

theorem l3PlusObj_def {n : ℕ} (lam : Fin n → ℝ) (u v : Fin n → Fin n → ℝ) :
    l3PlusObj lam u v =
      ∑ k ∈ posDeltaFinset lam,
        lDelta lam k * quantilePrimalObj ((k.val : ℝ) / n) (fun i ↦ u i k) (fun i ↦ v i k) := rfl

/-- Negative-difference (`Δ⁻`) maximization objective in the decoupled repaired quantile LP. -/
noncomputable def l3MinusObj {n : ℕ} (x lam : Fin n → ℝ) (α : Fin n → Fin n → ℝ) : ℝ :=
  ∑ k ∈ negDeltaFinset lam, |lDelta lam k| * quantileDualObj x (fun i ↦ α i k)

theorem l3MinusObj_def {n : ℕ} (x lam : Fin n → ℝ) (α : Fin n → Fin n → ℝ) :
    l3MinusObj x lam α =
      ∑ k ∈ negDeltaFinset lam, |lDelta lam k| * quantileDualObj x (fun i ↦ α i k) := rfl

/-- Constant shift term in the repaired quantile LP decomposition of `lMeasure x lam`. -/
noncomputable def l3ConstRepaired {n : ℕ} (x lam : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i

theorem l3ConstRepaired_def {n : ℕ} (x lam : Fin n → ℝ) :
    l3ConstRepaired x lam = ∑ k : Fin n, lDelta lam k * (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i :=
  rfl

/-- Algebraic identity
`l3RepairedObj x lam u v α = l3PlusObj lam u v - l3MinusObj x lam α + l3ConstRepaired x lam`. -/
theorem l3RepairedObj_eq_l3PlusObj_sub_l3MinusObj_add {n : ℕ} (x lam : Fin n → ℝ)
    (u v α : Fin n → Fin n → ℝ) :
    l3RepairedObj x lam u v α =
      l3PlusObj lam u v - l3MinusObj x lam α + l3ConstRepaired x lam := by
  rw [l3RepairedObj_def, l3PlusObj_def, l3MinusObj_def, l3ConstRepaired_def, sub_eq_add_neg,
    sum_negDelta_abs_mul]

/-- Optimal value of the `Δ⁺` quantile subproblem `l3PlusObj`. -/
theorem isLeast_l3PlusObj {n : ℕ} (x lam : Fin n → ℝ) :
    IsLeast {r | ∃ (u v : Fin n → Fin n → ℝ) (γ : Fin n → ℝ),
        (∀ k ∈ posDeltaFinset lam,
          IsQuantilePrimalFeasible x (fun i ↦ u i k) (fun i ↦ v i k) (γ k)) ∧
        r = l3PlusObj lam u v}
      (∑ k ∈ posDeltaFinset lam,
        lDelta lam k * (kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i)) :=
  ⟨⟨fun i k ↦ max (x i - TauCeti.orderStatistic k x) 0,
    fun i k ↦ max (TauCeti.orderStatistic k x - x i) 0, fun k ↦ TauCeti.orderStatistic k x,
    fun k _ ↦ isQuantilePrimalFeasible_max x _,
    (by rw [l3PlusObj_def]; exact Finset.sum_congr rfl fun k _ ↦
      by rw [quantilePrimalObj_max_eq_quantileLoss, quantileLoss_k_orderStatistic])⟩,
    fun _ ⟨u, v, γ, hpos, hr⟩ ↦ hr ▸ Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      ((isLeast_quantilePrimalObj_k k x).2 ⟨fun i ↦ u i k, fun i ↦ v i k, γ k, hpos k hk, rfl⟩)
      (mem_posDeltaFinset_iff.mp hk).le⟩

/-- Optimal value of the `Δ⁻` quantile subproblem `l3MinusObj`. -/
theorem isGreatest_l3MinusObj {n : ℕ} (x lam : Fin n → ℝ) :
    IsGreatest {r | ∃ α : Fin n → Fin n → ℝ,
        (∀ k ∈ negDeltaFinset lam,
          IsQuantileDualFeasible ((k.val : ℝ) / n) (fun i ↦ α i k)) ∧
        r = l3MinusObj x lam α}
      (∑ k ∈ negDeltaFinset lam,
        |lDelta lam k| * (kSum k x - (1 - (k.val : ℝ) / n) * ∑ i : Fin n, x i)) :=
  ⟨⟨fun i k ↦ (if k ≤ (Tuple.sort x)⁻¹ i then 1 else 0) - (1 - (k.val : ℝ) / n),
    fun k _ ↦ (isQuantileDualFeasible_k_opt k x).1,
    (by rw [l3MinusObj_def]; exact Finset.sum_congr rfl fun k _ ↦
      by rw [(isQuantileDualFeasible_k_opt k x).2])⟩,
    fun _ ⟨α, hneg, hr⟩ ↦ hr ▸ Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      ((isGreatest_quantileDualObj_k k x).2 ⟨fun i ↦ α i k, hneg k hk, rfl⟩) (abs_nonneg _)⟩

/-- Decoupled `Δ⁺`–`Δ⁻` decomposition of `lMeasure x lam` via `l3PlusObj`, `l3MinusObj`, and
`l3ConstRepaired`. -/
theorem lMeasure_eq_l3Plus_sub_l3Minus_add {n : ℕ} (x lam : Fin n → ℝ) :
    lMeasure x lam =
      sInf {r | ∃ (u v : Fin n → Fin n → ℝ) (γ : Fin n → ℝ),
        (∀ k ∈ posDeltaFinset lam,
          IsQuantilePrimalFeasible x (fun i ↦ u i k) (fun i ↦ v i k) (γ k)) ∧
        r = l3PlusObj lam u v} -
      sSup {r | ∃ α : Fin n → Fin n → ℝ,
        (∀ k ∈ negDeltaFinset lam,
          IsQuantileDualFeasible ((k.val : ℝ) / n) (fun i ↦ α i k)) ∧
        r = l3MinusObj x lam α} +
      l3ConstRepaired x lam := by
  rw [(isLeast_l3PlusObj x lam).csInf_eq, (isGreatest_l3MinusObj x lam).csSup_eq,
    lMeasure_eq_quantile_split, l3ConstRepaired_def, sub_eq_add_neg, ← sum_negDelta_abs_mul]

/-- Equivalence of the assignment (`l1Obj`), `k`-sum (`l2Obj`), and repaired quantile
(`l3RepairedObj`) optimization formulations of `lMeasure x lam`. -/
theorem lMeasure_eq_lpFormulations {n : ℕ} (x lam : Fin n → ℝ) :
    lMeasure x lam =
      sInf {r | ∃ z, IsOrderAssignment x z ∧ r = l1Obj x lam z} ∧
    lMeasure x lam =
      sInf {r | ∃ t v d, IsL2Feasible x lam t v d ∧ r = l2Obj x lam t v d} ∧
    lMeasure x lam =
      sInf {r | ∃ u v γ α, IsL3RepairedFeasible x lam u v α γ ∧ r = l3RepairedObj x lam u v α} :=
  ⟨(isLeast_l1Obj x lam).csInf_eq.symm, (isLeast_l2Obj x lam).csInf_eq.symm,
    (isLeast_l3RepairedObj x lam).csInf_eq.symm⟩

end L3RepairedFormulation

/-! ### 5. Non-Vacuity Benchmark on `Fin 3` -/

section Benchmark

/-- Concrete `Fin 3` non-vacuity benchmark on `x = ![3, 1, 4]` and `lam = ![2, -1, 5]`: both
`posDeltaFinset lam` (`{0, 2}`) and `negDeltaFinset lam` (`{1}`) are nonempty, explicit
primal-dual witnesses certify `IsL2Feasible` and `IsL3RepairedFeasible` attaining `19`, and a
negative witness confirms `IsL2Feasible` is nontrivial. -/
theorem l2_l3Repaired_fin3_benchmark :
    let x : Fin 3 → ℝ := ![3, 1, 4]
    let lam : Fin 3 → ℝ := ![2, -1, 5]
    let tL2 : Fin 3 → ℝ := ![1, 0, 4]
    let vL2 : Fin 3 → Fin 3 → ℝ := ![ ![2, 0, 0], ![0, 0, 0], ![3, 0, 0] ]
    let dL2 : Fin 3 → Fin 3 → ℝ := ![ ![0, 1, 0], ![0, 0, 0], ![0, 1, 0] ]
    let γL3 : Fin 3 → ℝ := ![1, 0, 4]
    let uL3 : Fin 3 → Fin 3 → ℝ := ![ ![2, 0, 0], ![0, 0, 0], ![3, 0, 0] ]
    let vL3 : Fin 3 → Fin 3 → ℝ := ![ ![0, 0, 1], ![0, 0, 3], ![0, 0, 0] ]
    let αL3 : Fin 3 → Fin 3 → ℝ := ![ ![0, 1 / 3, 0], ![0, -(2 / 3), 0], ![0, 1 / 3, 0] ]
    (posDeltaFinset lam).Nonempty ∧ (negDeltaFinset lam).Nonempty ∧
      IsL2Feasible x lam tL2 vL2 dL2 ∧ l2Obj x lam tL2 vL2 dL2 = 19 ∧
      IsL3RepairedFeasible x lam uL3 vL3 αL3 γL3 ∧ l3RepairedObj x lam uL3 vL3 αL3 = 19 ∧
      ¬ IsL2Feasible x lam 0 0 0 := by
  intro x lam tL2 vL2 dL2 γL3 uL3 vL3 αL3
  have hd0 : lDelta lam 0 = 2 := by change lDelta lam ⟨0, by decide⟩ = 2; rw [lDelta_zero]; rfl
  have hd1 : lDelta lam 1 = -3 := by
    change lDelta lam (Fin.succ 0) = -3; rw [lDelta_succ]; norm_num [lam]
  have hd2 : lDelta lam 2 = 6 := by
    change lDelta lam (Fin.succ 1) = 6; rw [lDelta_succ]; norm_num [lam]
  have hpos_set : posDeltaFinset lam = {0, 2} := by
    ext k; fin_cases k <;> simp [mem_posDeltaFinset_iff, hd0, hd1, hd2]
  have hneg_set : negDeltaFinset lam = {1} := by
    ext k; fin_cases k <;> simp [mem_negDeltaFinset_iff, hd0, hd1, hd2]
  refine ⟨hpos_set ▸ ⟨0, by simp⟩, hneg_set ▸ ⟨1, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isL2Feasible_iff, hpos_set, hneg_set]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> intro i <;> fin_cases i <;> norm_num [x, tL2, vL2]
    · simp only [Finset.mem_singleton] at hk; subst hk
      refine ⟨by simp only [Fin.sum_univ_three, dL2]; norm_num,
        fun i ↦ by fin_cases i <;> norm_num [dL2]⟩
  · rw [l2Obj_def, hpos_set, hneg_set, Finset.sum_pair (by decide), Finset.sum_singleton]
    simp only [kSumPrimalObj_def, kSumDualObj_def, Fin.sum_univ_three, hd0, hd1, hd2]
    norm_num [x, tL2, vL2, dL2]
  · rw [isL3RepairedFeasible_iff, hpos_set, hneg_set]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        fin_cases i <;> norm_num [x, γL3, uL3, vL3]
    · simp only [Finset.mem_singleton] at hk; subst hk
      refine ⟨by simp only [Fin.sum_univ_three, αL3]; norm_num,
        fun i ↦ by fin_cases i <;> norm_num [αL3]⟩
  · rw [l3RepairedObj_def, hpos_set, hneg_set, Finset.sum_pair (by decide), Finset.sum_singleton]
    simp only [quantilePrimalObj_def, quantileDualObj_def, Fin.sum_univ_three, hd0, hd1, hd2]
    norm_num [x, uL3, vL3, αL3]
  · intro h; have h0 := (h.1 0 (by rw [hpos_set]; simp)).le_add 0; norm_num [x] at h0

end Benchmark

end Papers.arxiv_2503_18097
