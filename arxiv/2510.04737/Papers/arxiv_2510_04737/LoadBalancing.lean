module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuf Amidu, Khaled Elbassioni, Adriana F.
   Gabor, "Online Multiple Resource Allocation Problems with Departures via the Primal-Dual
   Approach", arXiv:2510.04737 (v1), https://arxiv.org/abs/2510.04737v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2510_04737.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Primal-Dual Online Load Balancing with Departures

This module formalizes Section 5 (`lbOMKD`) of Amidu, Elbassioni, and Gabor (`arXiv:2510.04737v1`),
treating online multiple resource allocation with departures under per-batch cardinality caps
`q_k`:

- **Offline LP `(P^lb)`, IP, and Dual `(D^lb)`**: primal objective `lbOmkdPrimalObj`, dual
  objective `lbOmkdDualObj`, resource utilization `lbOmkdUtilization`, feasibility predicates
  `IsLbOmkdPrimalFeasible`, `IsLbOmkdIPFeasible`, `IsLbOmkdDualFeasible`, and weak duality
  `lbOmkd_weak_duality`.
- **Batch Primal-Dual Algorithm (`Alg_LB`)**: chronological batch execution over `T` solving the
  per-batch degree-constrained matching LP `(P_i, D_i)` via `batchPrimalOpt`, `batchDualU`, and
  `batchDualH`, followed by sequential exponential price updates.
- **Competitive Analysis**:
  - `algLb_dual_feasible_and_price`: dual feasibility and exact exponential price invariant.
  - `algLb_batch_objective_change`: per-batch primal-dual objective ratio bound `2 * γmax / log 2`.
  - `algLb_primal_feasible`: primal capacity and cardinality feasibility via interval-halving
    overlap on the last batch admitting a positive-weight request.
  - `thm2` and `thm2_pure_log`: integral feasibility and `O(log(θbarMax * dbarMax))` competitive
    ratio against fractional offline optima.
  - `lbOmkd_nonvacuous_witness`: concrete multi-batch, multi-resource instance inhabiting all
    hypotheses of `thm2` and `thm2_pure_log` with strictly positive primal reward.

## Main declarations

- `lbOmkdPrimalObj`, `lbOmkdDualObj`, `lbOmkdUtilization`, `IsLbOmkdPrimalFeasible`,
  `IsLbOmkdIPFeasible`, `IsLbOmkdDualFeasible`, `lbOmkd_weak_duality`
- `lbGamma`, `lbThetaBarMax`, `lbDBarMax`, `lbGammaMax`, `LbOmkdState`, `algLbBatchStep`,
  `algLbRun`, `algLbState`, `algLbPrimal`, `algLbDualU`, `algLbDualP`, `algLbDualH`
- `algLb_dual_feasible_and_price`, `algLb_batch_objective_change`, `algLb_primal_feasible`,
  `thm2`, `thm2_pure_log`, `lbOmkd_nonvacuous_witness`

## Source correspondence

- `main_manuscript.tex`: Section 5,
  programs `(P^lb)` and `(D^lb)`, per-batch LPs `(P_i)` and `(D_i)`, Algorithm 2, Lemma 4, Lemma
  5, Lemma 6, and Theorem 2.

## Formalization Notes

None. (In Algorithm 2 of `arXiv:2510.04737v1`, the symbol `\alpha_{nk}` inside the inner price
update loop denotes the multiplier `\mu_{nk} = \exp(w_{nk} \gamma_k / C_k)` defined in the
preceding paragraph.)
-/

@[expose] public section

namespace Papers.arxiv_2510_04737

/-! ### Offline Load-Balancing LP, IP, Dual, and Weak Duality -/

/-- Offline primal objective `∑ n, ∑ k, v n k * x n k` for `(P^lb)`. -/
def lbOmkdPrimalObj {K : Type*} [Fintype K] {N : ℕ} (v x : Fin N → K → ℝ) : ℝ :=
  ∑ n : Fin N, ∑ k : K, v n k * x n k

/-- Definitional unfolding of `lbOmkdPrimalObj`. -/
lemma lbOmkdPrimalObj_def {K : Type*} [Fintype K] {N : ℕ} (v x : Fin N → K → ℝ) :
    lbOmkdPrimalObj v x = ∑ n : Fin N, ∑ k : K, v n k * x n k := rfl

/-- Offline dual objective for `(D^lb)`. -/
def lbOmkdDualObj {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (C : K → ℝ) (q : K → ℕ)
    (u : Fin N → ℝ) (p h : K → ℤ → ℝ) : ℝ :=
  (∑ n : Fin N, u n) + (∑ k : K, ∑ t ∈ T, C k * p k t) + ∑ k : K, ∑ i ∈ T, (q k : ℝ) * h k i

/-- Definitional unfolding of `lbOmkdDualObj`. -/
lemma lbOmkdDualObj_def {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (C : K → ℝ) (q : K → ℕ)
    (u : Fin N → ℝ) (p h : K → ℤ → ℝ) : lbOmkdDualObj T C q u p h =
      (∑ n : Fin N, u n) + (∑ k : K, ∑ t ∈ T, C k * p k t) + ∑ k : K, ∑ i ∈ T, (q k : ℝ) * h k i :=
  rfl

/-- Total resource utilization of resource `k` at time slot `t` under assignment `x`. -/
def lbOmkdUtilization {K : Type*} {N : ℕ} (w : Fin N → K → ℝ) (s : Fin N → K → ℤ)
    (d : Fin N → K → ℕ) (x : Fin N → K → ℝ) (k : K) (t : ℤ) : ℝ :=
  ∑ n : Fin N, if t ∈ slotInterval (s n k) (d n k) then w n k * x n k else 0

/-- Definitional unfolding of `lbOmkdUtilization`. -/
lemma lbOmkdUtilization_def {K : Type*} {N : ℕ} (w : Fin N → K → ℝ) (s : Fin N → K → ℤ)
    (d : Fin N → K → ℕ) (x : Fin N → K → ℝ) (k : K) (t : ℤ) : lbOmkdUtilization w s d x k t =
      ∑ n : Fin N, if t ∈ slotInterval (s n k) (d n k) then w n k * x n k else 0 := rfl

/-- Primal feasibility predicate for the offline load-balancing LP `(P^lb)`. -/
def IsLbOmkdPrimalFeasible {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ)
    (q : K → ℕ) (C : K → ℝ) (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (x : Fin N → K → ℝ) : Prop :=
  (∀ n k, 0 ≤ x n k) ∧ (∀ n, ∑ k, x n k ≤ 1) ∧
  (∀ k, ∀ t ∈ T, lbOmkdUtilization w s d x k t ≤ C k) ∧
  (∀ k, ∀ i ∈ T, (∑ n : Fin N, if a n = i then x n k else 0) ≤ (q k : ℝ))

@[simp, grind =]
lemma isLbOmkdPrimalFeasible_iff {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ)
    (q : K → ℕ) (C : K → ℝ) (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (x : Fin N → K → ℝ) : IsLbOmkdPrimalFeasible T a q C w s d x ↔
      (∀ n k, 0 ≤ x n k) ∧ (∀ n, ∑ k, x n k ≤ 1) ∧
      (∀ k, ∀ t ∈ T, lbOmkdUtilization w s d x k t ≤ C k) ∧
      (∀ k, ∀ i ∈ T, (∑ n : Fin N, if a n = i then x n k else 0) ≤ (q k : ℝ)) := Iff.rfl

/-- Integral primal feasibility predicate for the offline load-balancing IP. -/
def IsLbOmkdIPFeasible {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ)
    (q : K → ℕ) (C : K → ℝ) (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (x : Fin N → K → ℝ) : Prop :=
  IsLbOmkdPrimalFeasible T a q C w s d x ∧ ∀ n k, x n k = 0 ∨ x n k = 1

@[simp, grind =]
lemma isLbOmkdIPFeasible_iff {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ)
    (q : K → ℕ) (C : K → ℝ) (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (x : Fin N → K → ℝ) : IsLbOmkdIPFeasible T a q C w s d x ↔
      IsLbOmkdPrimalFeasible T a q C w s d x ∧ ∀ n k, x n k = 0 ∨ x n k = 1 := Iff.rfl

/-- Dual feasibility predicate for the offline load-balancing LP `(D^lb)`. -/
def IsLbOmkdDualFeasible {K : Type*} {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ)
    (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (u : Fin N → ℝ) (p h : K → ℤ → ℝ) : Prop :=
  (∀ n, 0 ≤ u n) ∧ (∀ k, ∀ t ∈ T, 0 ≤ p k t) ∧ (∀ k, ∀ i ∈ T, 0 ≤ h k i) ∧
  (∀ n k, v n k ≤ u n + h k (a n) + w n k * ∑ t ∈ slotInterval (s n k) (d n k), p k t)

@[simp, grind =]
lemma isLbOmkdDualFeasible_iff {K : Type*} {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ)
    (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (u : Fin N → ℝ) (p h : K → ℤ → ℝ) : IsLbOmkdDualFeasible T a v w s d u p h ↔
      (∀ n, 0 ≤ u n) ∧ (∀ k, ∀ t ∈ T, 0 ≤ p k t) ∧ (∀ k, ∀ i ∈ T, 0 ≤ h k i) ∧
      (∀ n k, v n k ≤ u n + h k (a n) + w n k * ∑ t ∈ slotInterval (s n k) (d n k), p k t) :=
  Iff.rfl

/-- Weak LP duality between `(P^lb)` and `(D^lb)`. -/
theorem lbOmkd_weak_duality {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ)
    (q : K → ℕ) (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (x : Fin N → K → ℝ) (u : Fin N → ℝ) (p h : K → ℤ → ℝ) (ha : ∀ n, a n ∈ T)
    (hT : ∀ n k, slotInterval (s n k) (d n k) ⊆ T) (hx : IsLbOmkdPrimalFeasible T a q C w s d x)
    (hdual : IsLbOmkdDualFeasible T a v w s d u p h) :
    lbOmkdPrimalObj v x ≤ lbOmkdDualObj T C q u p h := by
  obtain ⟨hx_nn, hx_row, hx_cap, hx_batch⟩ := hx; obtain ⟨hu_nn, hp_nn, hh_nn, hdual_con⟩ := hdual
  rw [lbOmkdPrimalObj_def, lbOmkdDualObj_def]
  have h1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ Finset.sum_le_sum
    fun k (_ : k ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_right (hdual_con n k) (hx_nn n k)
  have hexp : ∀ n k, (u n + h k (a n) + w n k * ∑ t ∈ slotInterval (s n k) (d n k), p k t) *
      x n k = u n * x n k + x n k * h k (a n) +
        ∑ t ∈ slotInterval (s n k) (d n k), w n k * x n k * p k t := fun n k ↦ by
    have hsum : (w n k * ∑ t ∈ slotInterval (s n k) (d n k), p k t) * x n k =
        ∑ t ∈ slotInterval (s n k) (d n k), w n k * x n k * p k t := by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [add_mul, add_mul, hsum, mul_comm (h k (a n))]
  have hu_eq : (∑ n : Fin N, ∑ k : K, u n * x n k) = ∑ n : Fin N, u n * ∑ k : K, x n k :=
    Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum Finset.univ (x n) (u n)).symm
  have hh_eq : (∑ n : Fin N, ∑ k : K, x n k * h k (a n)) =
      ∑ k : K, ∑ i ∈ T, (∑ n : Fin N, if a n = i then x n k else 0) * h k i := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : ∀ n, x n k * h k (a n) = ∑ i ∈ T, if a n = i then x n k * h k i else 0 :=
      fun n ↦ by simp_rw [@eq_comm ℤ (a n)]; rw [Finset.sum_ite_eq' T (a n)]; simp [ha n]
    simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
  have hp_eq : (∑ n : Fin N, ∑ k : K, ∑ t ∈ slotInterval (s n k) (d n k),
      w n k * x n k * p k t) = ∑ k : K, ∑ t ∈ T, lbOmkdUtilization w s d x k t * p k t := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : ∀ n, (∑ t ∈ slotInterval (s n k) (d n k), w n k * x n k * p k t) =
        ∑ t ∈ T, if t ∈ slotInterval (s n k) (d n k) then w n k * x n k * p k t else 0 :=
      fun n ↦ by rw [Finset.sum_ite_mem T, Finset.inter_eq_right.mpr (hT n k)]
    simp_rw [hsub]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [lbOmkdUtilization_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
  have hu_le := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦
    mul_le_of_le_one_right (hu_nn n) (hx_row n)
  have hp_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (hx_cap k t ht) (hp_nn k t ht)
  have hh_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hx_batch k i hi) (hh_nn k i hi)
  simp_rw [hexp, Finset.sum_add_distrib] at h1; rw [hu_eq, hh_eq, hp_eq] at h1; linarith

/-! ### Algorithm 2 (`Alg_LB`) Parameters, State, and Execution -/

/-- Dual scaling exponent `γ_k = 2 * log(2 + 4 * (θmax_k / θmin_k) * (dmax_k / dmin_k))`. -/
noncomputable def lbGamma {K : Type*} (θmin θmax dmin dmax : K → ℝ) (k : K) : ℝ :=
  2 * Real.log (2 + 4 * (θmax k / θmin k) * (dmax k / dmin k))

/-- Definitional unfolding of `lbGamma`. -/
lemma lbGamma_def {K : Type*} (θmin θmax dmin dmax : K → ℝ) (k : K) :
    lbGamma θmin θmax dmin dmax k =
      2 * Real.log (2 + 4 * (θmax k / θmin k) * (dmax k / dmin k)) := rfl

/-- Maximum value-density fluctuation ratio `θbarMax = max_k (θmax_k / θmin_k)`. -/
noncomputable def lbThetaBarMax {K : Type*} [Fintype K] [Nonempty K] (θmin θmax : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ θmax k / θmin k

/-- Definitional unfolding of `lbThetaBarMax`. -/
lemma lbThetaBarMax_def {K : Type*} [Fintype K] [Nonempty K] (θmin θmax : K → ℝ) :
    lbThetaBarMax θmin θmax = Finset.univ.sup' Finset.univ_nonempty fun k ↦ θmax k / θmin k :=
  rfl

/-- Maximum duration fluctuation ratio `dbarMax = max_k (dmax_k / dmin_k)`. -/
noncomputable def lbDBarMax {K : Type*} [Fintype K] [Nonempty K] (dmin dmax : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ dmax k / dmin k

/-- Definitional unfolding of `lbDBarMax`. -/
lemma lbDBarMax_def {K : Type*} [Fintype K] [Nonempty K] (dmin dmax : K → ℝ) :
    lbDBarMax dmin dmax = Finset.univ.sup' Finset.univ_nonempty fun k ↦ dmax k / dmin k := rfl

/-- Maximum dual scaling parameter `γmax = max_k γ_k`. -/
noncomputable def lbGammaMax {K : Type*} [Fintype K] [Nonempty K]
    (θmin θmax dmin dmax : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (lbGamma θmin θmax dmin dmax)

/-- Definitional unfolding of `lbGammaMax`. -/
lemma lbGammaMax_def {K : Type*} [Fintype K] [Nonempty K] (θmin θmax dmin dmax : K → ℝ) :
    lbGammaMax θmin θmax dmin dmax =
      Finset.univ.sup' Finset.univ_nonempty (lbGamma θmin θmax dmin dmax) := rfl

/-- Primal-dual state `(x, u, p, h)` maintained across chronological batches of `Alg_LB`. -/
@[ext]
structure LbOmkdState (N : ℕ) (K : Type*) where
  /-- Primal assignment `x n k` of request `n` to resource `k`. -/
  x : Fin N → K → ℝ
  /-- Request dual variable `u n`. -/
  u : Fin N → ℝ
  /-- Time-slot dual price `p k t`. -/
  p : K → ℤ → ℝ
  /-- Per-batch cardinality dual variable `h k i`. -/
  h : K → ℤ → ℝ

/-- Initial zero primal-dual state of `Alg_LB`. -/
def algLbInitState (N : ℕ) (K : Type*) : LbOmkdState N K := ⟨0, 0, 0, 0⟩

/-- Definitional unfolding of `algLbInitState`. -/
lemma algLbInitState_def (N : ℕ) (K : Type*) : algLbInitState N K = ⟨0, 0, 0, 0⟩ := rfl

/-- Reduced profit `r_{nk} = v_{nk} - w_{nk} ∑_{t ∈ T_{nk}} p_{kt}` for batch `i`. -/
def algLbBatchReducedProfit {K : Type*} {N : ℕ} (a : Fin N → ℤ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (p : K → ℤ → ℝ)
    (i : ℤ) (n : {n : Fin N // a n = i}) (k : K) : ℝ :=
  v n.1 k - w n.1 k * ∑ t ∈ slotInterval (s n.1 k) (d n.1 k), p k t

/-- Definitional unfolding of `algLbBatchReducedProfit`. -/
lemma algLbBatchReducedProfit_def {K : Type*} {N : ℕ} (a : Fin N → ℤ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (p : K → ℤ → ℝ) (i : ℤ) (n : {n : Fin N // a n = i})
    (k : K) : algLbBatchReducedProfit a v w s d p i n k =
      v n.1 k - w n.1 k * ∑ t ∈ slotInterval (s n.1 k) (d n.1 k), p k t := rfl

/-- Sequential multiplicative-additive price update over requests in batch `i`. -/
noncomputable def algLbBatchPriceUpdate {K : Type*} {N : ℕ} (a : Fin N → ℤ)
    (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (θmin γ C : K → ℝ)
    (i : ℤ) (xBar : {n : Fin N // a n = i} → K → ℝ) (p : K → ℤ → ℝ) (k : K) (t : ℤ) : ℝ :=
  (List.finRange N).foldl (fun cur n ↦ if hn : a n = i then
    if xBar ⟨n, hn⟩ k = 1 ∧ t ∈ slotInterval (s n k) (d n k) then
      Real.exp (w n k * γ k / C k) * cur + θmin k * (Real.exp (w n k * γ k / C k) - 1)
    else cur else cur) (p k t)

/-- Definitional unfolding of `algLbBatchPriceUpdate`. -/
lemma algLbBatchPriceUpdate_def {K : Type*} {N : ℕ} (a : Fin N → ℤ) (w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (θmin γ C : K → ℝ) (i : ℤ)
    (xBar : {n : Fin N // a n = i} → K → ℝ) (p : K → ℤ → ℝ) (k : K) (t : ℤ) :
    algLbBatchPriceUpdate a w s d θmin γ C i xBar p k t =
      (List.finRange N).foldl (fun cur n ↦ if hn : a n = i then
        if xBar ⟨n, hn⟩ k = 1 ∧ t ∈ slotInterval (s n k) (d n k) then
          Real.exp (w n k * γ k / C k) * cur + θmin k * (Real.exp (w n k * γ k / C k) - 1)
        else cur else cur) (p k t) := rfl

/-- Single-batch update of `Alg_LB` at arrival time slot `i`. -/
noncomputable def algLbBatchStep {K : Type*} [Fintype K] {N : ℕ} (a : Fin N → ℤ) (q : K → ℕ)
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (θmin γ : K → ℝ)
    (st : LbOmkdState N K) (i : ℤ) : LbOmkdState N K :=
  let r := algLbBatchReducedProfit a v w s d st.p i; let xBar := batchPrimalOpt q r
  { x := fun n k ↦ if hn : a n = i then xBar ⟨n, hn⟩ k else st.x n k
    u := fun n ↦ if hn : a n = i then batchDualU q r ⟨n, hn⟩ else st.u n
    p := algLbBatchPriceUpdate a w s d θmin γ C i xBar st.p
    h := fun k j ↦ if j = i then batchDualH q r k else st.h k j }

/-- Definitional unfolding of `algLbBatchStep`. -/
lemma algLbBatchStep_def {K : Type*} [Fintype K] {N : ℕ} (a : Fin N → ℤ) (q : K → ℕ)
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (θmin γ : K → ℝ)
    (st : LbOmkdState N K) (i : ℤ) : algLbBatchStep a q C v w s d θmin γ st i =
      let r := algLbBatchReducedProfit a v w s d st.p i; let xBar := batchPrimalOpt q r
      { x := fun n k ↦ if hn : a n = i then xBar ⟨n, hn⟩ k else st.x n k
        u := fun n ↦ if hn : a n = i then batchDualU q r ⟨n, hn⟩ else st.u n
        p := algLbBatchPriceUpdate a w s d θmin γ C i xBar st.p
        h := fun k j ↦ if j = i then batchDualH q r k else st.h k j } := rfl

/-- Execution of `Alg_LB` after `step` chronological arrival slots in `T`. -/
noncomputable def algLbRun {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ)
    (a : Fin N → ℤ) (q : K → ℕ) (C : K → ℝ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (θmin γ : K → ℝ) : ℕ → LbOmkdState N K
  | 0 => algLbInitState N K
  | step + 1 => if hstep : step < T.card then algLbBatchStep a q C v w s d θmin γ
      (algLbRun T a q C v w s d θmin γ step) (T.orderIsoOfFin rfl ⟨step, hstep⟩).1
    else algLbRun T a q C v w s d θmin γ step

/-- Base step of `algLbRun` at `0`. -/
@[simp]
lemma algLbRun_zero {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ) (q : K → ℕ)
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (θmin γ : K → ℝ) :
    algLbRun T a q C v w s d θmin γ 0 = algLbInitState N K := rfl

/-- Inductive step of `algLbRun` at `step + 1`. -/
lemma algLbRun_succ {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ) (q : K → ℕ)
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (θmin γ : K → ℝ)
    (step : ℕ) : algLbRun T a q C v w s d θmin γ (step + 1) =
      if hstep : step < T.card then algLbBatchStep a q C v w s d θmin γ
        (algLbRun T a q C v w s d θmin γ step) (T.orderIsoOfFin rfl ⟨step, hstep⟩).1
      else algLbRun T a q C v w s d θmin γ step := rfl

/-- Terminal primal-dual state of `Alg_LB` after processing all slots in `T`. -/
noncomputable def algLbState {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ)
    (q : K → ℕ) (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : LbOmkdState N K :=
  algLbRun T a q C v w s d θmin (lbGamma θmin θmax dmin dmax) T.card

/-- Definitional unfolding of `algLbState`. -/
lemma algLbState_def {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ) (q : K → ℕ)
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : algLbState T a q C v w s d θmin θmax dmin dmax =
      algLbRun T a q C v w s d θmin (lbGamma θmin θmax dmin dmax) T.card := rfl

/-- Primal allocation produced by `Alg_LB`. -/
noncomputable def algLbPrimal {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ)
    (q : K → ℕ) (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : Fin N → K → ℝ :=
  (algLbState T a q C v w s d θmin θmax dmin dmax).x

/-- Definitional unfolding of `algLbPrimal`. -/
lemma algLbPrimal_def {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ) (q : K → ℕ)
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : algLbPrimal T a q C v w s d θmin θmax dmin dmax =
      (algLbState T a q C v w s d θmin θmax dmin dmax).x := rfl

/-- Request dual variables `u` produced by `Alg_LB`. -/
noncomputable def algLbDualU {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ)
    (q : K → ℕ) (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : Fin N → ℝ :=
  (algLbState T a q C v w s d θmin θmax dmin dmax).u

/-- Definitional unfolding of `algLbDualU`. -/
lemma algLbDualU_def {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ) (q : K → ℕ)
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : algLbDualU T a q C v w s d θmin θmax dmin dmax =
      (algLbState T a q C v w s d θmin θmax dmin dmax).u := rfl

/-- Time-slot dual prices `p` produced by `Alg_LB`. -/
noncomputable def algLbDualP {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ)
    (q : K → ℕ) (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : K → ℤ → ℝ :=
  (algLbState T a q C v w s d θmin θmax dmin dmax).p

/-- Definitional unfolding of `algLbDualP`. -/
lemma algLbDualP_def {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ) (q : K → ℕ)
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : algLbDualP T a q C v w s d θmin θmax dmin dmax =
      (algLbState T a q C v w s d θmin θmax dmin dmax).p := rfl

/-- Per-batch cardinality dual variables `h` produced by `Alg_LB`. -/
noncomputable def algLbDualH {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ)
    (q : K → ℕ) (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : K → ℤ → ℝ :=
  (algLbState T a q C v w s d θmin θmax dmin dmax).h

/-- Definitional unfolding of `algLbDualH`. -/
lemma algLbDualH_def {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ) (a : Fin N → ℤ) (q : K → ℕ)
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : algLbDualH T a q C v w s d θmin θmax dmin dmax =
      (algLbState T a q C v w s d θmin θmax dmin dmax).h := rfl

/-! ### Internal Batch-Update Helpers and Invariants -/

private lemma sum_dite_eq_subtype {N : ℕ} {α : Type*} [AddCommMonoid α]
    (a : Fin N → ℤ) (i : ℤ) (f : {n : Fin N // a n = i} → α) :
    (∑ n : Fin N, if hn : a n = i then f ⟨n, hn⟩ else 0) =
      ∑ n : {n : Fin N // a n = i}, f n := by
  have h : (∑ n : Fin N, if hn : a n = i then f ⟨n, hn⟩ else 0) =
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ a n = i),
        if hn : a n = i then f ⟨n, hn⟩ else 0 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> rfl
  rw [h]; refine Finset.sum_bij (fun n hn ↦ ⟨n, (Finset.mem_filter.mp hn).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val h)
    (fun n _ ↦ ⟨n.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, n.2⟩, rfl⟩)
    (fun n hn ↦ by split_ifs with h' <;> [rfl; exact False.elim (h' (Finset.mem_filter.mp hn).2)])

private noncomputable def affineExpStep (θmin γ C w cur : ℝ) : ℝ :=
  Real.exp (w * γ / C) * cur + θmin * (Real.exp (w * γ / C) - 1)

private lemma foldl_affineExpStep {α : Type*} (L : List α)
    (θmin γ C : ℝ) (g : α → ℝ) (cur : ℝ) (hC : C ≠ 0) :
    L.foldl (fun acc x ↦ affineExpStep θmin γ C (g x) acc) cur =
      affineExpStep θmin γ C (L.map g).sum cur := by
  induction L generalizing cur with
  | nil => simp [affineExpStep]
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; simp only [affineExpStep]
    have hexp : Real.exp ((tl.map g).sum * γ / C) * Real.exp (g hd * γ / C) =
        Real.exp ((g hd + (tl.map g).sum) * γ / C) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    calc Real.exp ((tl.map g).sum * γ / C) * (Real.exp (g hd * γ / C) * cur +
          θmin * (Real.exp (g hd * γ / C) - 1)) + θmin * (Real.exp ((tl.map g).sum * γ / C) - 1)
        = (Real.exp ((tl.map g).sum * γ / C) * Real.exp (g hd * γ / C)) * cur +
            θmin * (Real.exp ((tl.map g).sum * γ / C) * Real.exp (g hd * γ / C) - 1) := by ring
      _ = Real.exp ((g hd + (tl.map g).sum) * γ / C) * cur +
            θmin * (Real.exp ((g hd + (tl.map g).sum) * γ / C) - 1) := by rw [hexp]

private noncomputable def batchSlotWeight {K : Type*} {N : ℕ} (a : Fin N → ℤ)
    (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (i : ℤ) (xBar : {n : Fin N // a n = i} → K → ℝ) (k : K) (t : ℤ) : ℝ :=
  ∑ n : {n : Fin N // a n = i},
    if t ∈ slotInterval (s n.1 k) (d n.1 k) then w n.1 k * xBar n k else 0

private lemma batchSlotWeight_nonneg {K : Type*} {N : ℕ} (a : Fin N → ℤ)
    (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (i : ℤ) (xBar : {n : Fin N // a n = i} → K → ℝ) (k : K) (t : ℤ)
    (hw : ∀ n, 0 ≤ w n k) (hx : ∀ n, 0 ≤ xBar n k) :
    0 ≤ batchSlotWeight a w s d i xBar k t :=
  Finset.sum_nonneg fun n _ ↦ by split_ifs <;> [exact mul_nonneg (hw n.1) (hx n); exact le_rfl]

private lemma algLbBatchPriceUpdate_eq {K : Type*} {N : ℕ} (a : Fin N → ℤ)
    (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (θmin γ C : K → ℝ)
    (i : ℤ) (xBar : {n : Fin N // a n = i} → K → ℝ) (p : K → ℤ → ℝ) (k : K) (t : ℤ)
    (hC : C k ≠ 0) (hx_bin : ∀ n, xBar n k = 0 ∨ xBar n k = 1) :
    algLbBatchPriceUpdate a w s d θmin γ C i xBar p k t =
      affineExpStep (θmin k) (γ k) (C k) (batchSlotWeight a w s d i xBar k t) (p k t) := by
  rw [algLbBatchPriceUpdate_def]
  let g : Fin N → ℝ := fun n ↦ if hn : a n = i then
    if xBar ⟨n, hn⟩ k = 1 ∧ t ∈ slotInterval (s n k) (d n k) then w n k else 0 else 0
  have hstep : (fun (cur : ℝ) (n : Fin N) ↦ if hn : a n = i then
      if xBar ⟨n, hn⟩ k = 1 ∧ t ∈ slotInterval (s n k) (d n k) then
        Real.exp (w n k * γ k / C k) * cur + θmin k * (Real.exp (w n k * γ k / C k) - 1)
      else cur else cur) = (fun cur n ↦ affineExpStep (θmin k) (γ k) (C k) (g n) cur) := by
    ext cur n; simp only [g]; split_ifs <;> simp [affineExpStep]
  rw [hstep, foldl_affineExpStep (List.finRange N) (θmin k) (γ k) (C k) g (p k t) hC,
    ← Fin.sum_univ_def]; congr 1; rw [batchSlotWeight, ← sum_dite_eq_subtype a i]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : a n = i
  · have hg : g n = if xBar ⟨n, hn⟩ k = 1 ∧ t ∈ slotInterval (s n k) (d n k) then w n k else 0 :=
      dite_eq_left hn
    have hd : (if hn' : a n = i then
        if t ∈ slotInterval (s n k) (d n k) then w n k * xBar ⟨n, hn'⟩ k else 0 else 0) =
        if t ∈ slotInterval (s n k) (d n k) then w n k * xBar ⟨n, hn⟩ k else 0 := dite_eq_left hn
    rw [hg, hd]; rcases hx_bin ⟨n, hn⟩ with h0 | h1
    · simp [h0]
    · simp only [h1, true_and]; split_ifs <;> [rw [mul_one]; rfl]
  · dsimp only [g]; rw [dite_eq_right hn, dite_eq_right hn]

private lemma le_algLbBatchPriceUpdate {K : Type*} {N : ℕ} (a : Fin N → ℤ)
    (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (θmin γ C : K → ℝ)
    (i : ℤ) (xBar : {n : Fin N // a n = i} → K → ℝ) (p : K → ℤ → ℝ) (k : K) (t : ℤ)
    (hp : 0 ≤ p k t) (hw : ∀ n k, 0 ≤ w n k) (hγ : 0 ≤ γ k) (hC : 0 < C k)
    (hθ : 0 ≤ θmin k) (hx_bin : ∀ n, xBar n k = 0 ∨ xBar n k = 1) :
    p k t ≤ algLbBatchPriceUpdate a w s d θmin γ C i xBar p k t := by
  rw [algLbBatchPriceUpdate_eq a w s d θmin γ C i xBar p k t hC.ne' hx_bin]
  have hx0 : ∀ n, 0 ≤ xBar n k := fun n ↦ by
    rcases hx_bin n with h0 | h1 <;> [rw [h0]; · rw [h1]; exact zero_le_one]
  exact le_exp_update hp (batchSlotWeight_nonneg a w s d i xBar k t (fun n ↦ hw n k) hx0)
    hγ hC hθ

private lemma algLbUtilization_batch_add {K : Type*} {N : ℕ} (a : Fin N → ℤ)
    (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (i : ℤ) (x : Fin N → K → ℝ) (xBar : {n : Fin N // a n = i} → K → ℝ)
    (k : K) (t : ℤ) (hx0 : ∀ n, a n = i → x n k = 0) :
    lbOmkdUtilization w s d (fun n k' ↦ if hn : a n = i then xBar ⟨n, hn⟩ k' else x n k') k t =
      lbOmkdUtilization w s d x k t + batchSlotWeight a w s d i xBar k t := by
  rw [lbOmkdUtilization_def, lbOmkdUtilization_def, batchSlotWeight, ← sum_dite_eq_subtype a i,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : a n = i
  · rw [dite_eq_left hn]; split_ifs
    · rw [hx0 n hn]; ring
    · ring
  · simp only [hn, ↓reduceDIte, add_zero]

private lemma lbGamma_ge_one {K : Type*} (θmin θmax dmin dmax : K → ℝ) (k : K)
    (hθmin : 0 < θmin k) (hθ_le : θmin k ≤ θmax k)
    (hdmin : 0 < dmin k) (hd_le : dmin k ≤ dmax k) :
    1 ≤ lbGamma θmin θmax dmin dmax k := by
  rw [lbGamma_def]; have h1 := (one_le_div hθmin).mpr hθ_le; have h2 := (one_le_div hdmin).mpr hd_le
  have hprod : 1 ≤ (θmax k / θmin k) * (dmax k / dmin k) := by
    simpa using mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1)
  have hlog : 1 ≤ Real.log (2 + 4 * (θmax k / θmin k) * (dmax k / dmin k)) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  linarith

private structure AlgLbRunInv {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ)
    (a : Fin N → ℤ) (q : K → ℕ) (C : K → ℝ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (θmin γ : K → ℝ) (step : ℕ) : Prop where
  u_nonneg : ∀ n, 0 ≤ (algLbRun T a q C v w s d θmin γ step).u n
  p_nonneg : ∀ k t, 0 ≤ (algLbRun T a q C v w s d θmin γ step).p k t
  h_nonneg : ∀ k j, 0 ≤ (algLbRun T a q C v w s d θmin γ step).h k j
  x_bin : ∀ n k, (algLbRun T a q C v w s d θmin γ step).x n k = 0 ∨
    (algLbRun T a q C v w s d θmin γ step).x n k = 1
  p_eq : ∀ k t, (algLbRun T a q C v w s d θmin γ step).p k t =
    θmin k * (Real.exp (γ k * lbOmkdUtilization w s d
      (algLbRun T a q C v w s d θmin γ step).x k t / C k) - 1)
  dual_sat : ∀ n k, (∃ idx : Fin T.card, idx.1 < step ∧ (T.orderIsoOfFin rfl idx).1 = a n) →
    v n k ≤ (algLbRun T a q C v w s d θmin γ step).u n +
      (algLbRun T a q C v w s d θmin γ step).h k (a n) +
      w n k * ∑ t ∈ slotInterval (s n k) (d n k), (algLbRun T a q C v w s d θmin γ step).p k t
  unseen_xu : ∀ n k,
    (∀ idx : Fin T.card, idx.1 < step → (T.orderIsoOfFin rfl idx).1 ≠ a n) →
    (algLbRun T a q C v w s d θmin γ step).x n k = 0 ∧
      (algLbRun T a q C v w s d θmin γ step).u n = 0
  unseen_h : ∀ k j,
    (∀ idx : Fin T.card, idx.1 < step → (T.orderIsoOfFin rfl idx).1 ≠ j) →
    (algLbRun T a q C v w s d θmin γ step).h k j = 0
  x_row : ∀ n, ∑ k : K, (algLbRun T a q C v w s d θmin γ step).x n k ≤ 1
  x_batch : ∀ k j, j ∈ T →
    (∑ n : Fin N, if a n = j then (algLbRun T a q C v w s d θmin γ step).x n k else 0) ≤
      (q k : ℝ)

private lemma algLbRun_invariant {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ)
    (a : Fin N → ℤ) (q : K → ℕ) (C : K → ℝ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (θmin γ : K → ℝ)
    (hC : ∀ k, 0 < C k) (hw : ∀ n k, 0 ≤ w n k)
    (hθmin : ∀ k, 0 ≤ θmin k) (hγ : ∀ k, 0 ≤ γ k) (step : ℕ) :
    AlgLbRunInv T a q C v w s d θmin γ step := by
  induction step with
  | zero =>
    refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ Or.inl rfl,
      fun k t ↦ ?_, fun _ _ ⟨_, hlt, _⟩ ↦ False.elim (Nat.not_lt_zero _ hlt),
      fun _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ rfl, fun _ ↦ by simp [algLbInitState_def],
      fun _ _ _ ↦ by simp [algLbInitState_def]⟩
    have hz : lbOmkdUtilization w s d (algLbRun T a q C v w s d θmin γ 0).x k t = 0 := by
      simp [lbOmkdUtilization_def, algLbInitState_def]
    rw [hz]; simp [algLbInitState_def]
  | succ step ih =>
    by_cases hstep : step < T.card
    · set st := algLbRun T a q C v w s d θmin γ step; set idx : Fin T.card := ⟨step, hstep⟩
      set i : ℤ := (T.orderIsoOfFin rfl idx).1; set r := algLbBatchReducedProfit a v w s d st.p i
      set xBar := batchPrimalOpt q r; set uBar := batchDualU q r; set hBar := batchDualH q r
      have hsucc : algLbRun T a q C v w s d θmin γ (step + 1) =
          algLbBatchStep a q C v w s d θmin γ st i := by
        rw [algLbRun_succ]; exact dite_eq_left hstep
      have hunseen_i_xu : ∀ n k, a n = i → st.x n k = 0 ∧ st.u n = 0 := fun n k hn ↦
        ih.unseen_xu n k fun idx' _ heq ↦ by
          have hidx_eq : idx' = idx := (T.orderIsoOfFin rfl).injective (Subtype.ext (heq.trans hn))
          have hm_eq : idx'.1 = step := congrArg Fin.val hidx_eq; omega
      have hp_mono : ∀ k t, st.p k t ≤ (algLbRun T a q C v w s d θmin γ (step + 1)).p k t :=
        fun k t ↦ by
          rw [hsucc, algLbBatchStep_def]
          exact le_algLbBatchPriceUpdate a w s d θmin γ C i xBar st.p k t
            (ih.p_nonneg k t) hw (hγ k) (hC k) (hθmin k) (batchPrimalOpt_binary q r · k)
      have hw_sum_le : ∀ n k, w n k * ∑ t ∈ slotInterval (s n k) (d n k), st.p k t ≤
          w n k * ∑ t ∈ slotInterval (s n k) (d n k),
            (algLbRun T a q C v w s d θmin γ (step + 1)).p k t := fun n k ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hp_mono k t) (hw n k)
      refine ⟨?_, fun k t ↦ (ih.p_nonneg k t).trans (hp_mono k t), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro n; rw [hsucc, algLbBatchStep_def]; dsimp only
        split_ifs <;> [exact batchDualU_nonneg q r _; exact ih.u_nonneg n]
      · intro k j; rw [hsucc, algLbBatchStep_def]; dsimp only
        split_ifs <;> [exact batchDualH_nonneg q r k; exact ih.h_nonneg k j]
      · intro n k; rw [hsucc, algLbBatchStep_def]; dsimp only
        split_ifs <;> [exact batchPrimalOpt_binary q r _ k; exact ih.x_bin n k]
      · intro k t; rw [hsucc, algLbBatchStep_def]; dsimp only
        rw [algLbBatchPriceUpdate_eq a w s d θmin γ C i xBar st.p k t (hC k).ne'
          (batchPrimalOpt_binary q r · k), affineExpStep, ih.p_eq k t,
          exp_update_invariant (θmin k) (γ k) (lbOmkdUtilization w s d st.x k t)
            (batchSlotWeight a w s d i xBar k t) (C k) (hC k).ne',
          algLbUtilization_batch_add a w s d i st.x xBar k t (fun n hn ↦ (hunseen_i_xu n k hn).1)]
      · intro n k ⟨idx', hlt', heq'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with hlt_prev | rfl
        · have hne : a n ≠ i := fun hni ↦ by
            have hidx_eq : idx' = idx :=
              (T.orderIsoOfFin rfl).injective (Subtype.ext (heq'.trans hni))
            have hm_eq : idx'.1 = step := congrArg Fin.val hidx_eq; omega
          have hprev := ih.dual_sat n k ⟨idx', hlt_prev, heq'⟩
          rw [hsucc, algLbBatchStep_def]; dsimp only; rw [dite_eq_right hne, ite_eq_right hne]
          change v n k ≤ st.u n + st.h k (a n) + w n k * ∑ t ∈ slotInterval (s n k) (d n k),
            (algLbBatchStep a q C v w s d θmin γ st i).p k t
          rw [← hsucc]; linarith [hw_sum_le n k]
        · have hni : a n = i := heq'.symm
          rw [hsucc, algLbBatchStep_def]; dsimp only; rw [dite_eq_left hni, ite_eq_left hni]
          change v n k ≤ uBar ⟨n, hni⟩ + hBar k + w n k * ∑ t ∈ slotInterval (s n k) (d n k),
            (algLbBatchStep a q C v w s d θmin γ st i).p k t
          rw [← hsucc]
          by_cases hr_pos : 0 < r ⟨n, hni⟩ k
          · have hfeas := batchDual_feasible_of_pos q r hr_pos
            change v n k - w n k * ∑ t ∈ slotInterval (s n k) (d n k), st.p k t ≤
              uBar ⟨n, hni⟩ + hBar k at hfeas; linarith [hw_sum_le n k]
          · have hnot := not_lt.mp hr_pos
            change v n k - w n k * ∑ t ∈ slotInterval (s n k) (d n k), st.p k t ≤ 0 at hnot
            linarith [hw_sum_le n k, batchDualU_nonneg q r ⟨n, hni⟩, batchDualH_nonneg q r k]
      · intro n k hunseen
        have hne : a n ≠ i := (hunseen idx (Nat.lt_succ_self step)).symm
        rw [hsucc, algLbBatchStep_def]; dsimp only; rw [dite_eq_right hne, dite_eq_right hne]
        exact ih.unseen_xu n k fun idx' hlt' ↦ hunseen idx' (Nat.lt_succ_of_lt hlt')
      · intro k j hunseen
        have hne : j ≠ i := (hunseen idx (Nat.lt_succ_self step)).symm
        rw [hsucc, algLbBatchStep_def]; dsimp only; rw [ite_eq_right hne]
        exact ih.unseen_h k j fun idx' hlt' ↦ hunseen idx' (Nat.lt_succ_of_lt hlt')
      · intro n; rw [hsucc, algLbBatchStep_def]; dsimp only
        split_ifs with hn <;> [exact batchPrimalOpt_row_sum_le q r ⟨n, hn⟩; exact ih.x_row n]
      · intro k j hj; rw [hsucc, algLbBatchStep_def]; dsimp only
        by_cases hji : j = i
        · rw [hji]
          have hsub : (∑ n : Fin N,
              if a n = i then (if hn : a n = i then xBar ⟨n, hn⟩ k else st.x n k) else 0) =
              ∑ n : {n : Fin N // a n = i}, xBar n k := by
            rw [← sum_dite_eq_subtype a i]
            exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> rfl
          rw [hsub]; exact batchPrimalOpt_col_sum_le q r k
        · have hsub : (∑ n : Fin N,
              if a n = j then (if hn : a n = i then xBar ⟨n, hn⟩ k else st.x n k) else 0) =
              ∑ n : Fin N, if a n = j then st.x n k else 0 :=
            Finset.sum_congr rfl fun n _ ↦ by
              split_ifs with h1 h2 <;> [exact False.elim (hji (h1.symm.trans h2)); rfl; rfl]
          rw [hsub]; exact ih.x_batch k j hj
    · have hsucc : algLbRun T a q C v w s d θmin γ (step + 1) =
          algLbRun T a q C v w s d θmin γ step := by rw [algLbRun_succ]; exact dite_eq_right hstep
      refine ⟨fun n ↦ hsucc ▸ ih.u_nonneg n, fun k t ↦ hsucc ▸ ih.p_nonneg k t,
        fun k j ↦ hsucc ▸ ih.h_nonneg k j, fun n k ↦ hsucc ▸ ih.x_bin n k,
        fun k t ↦ hsucc ▸ ih.p_eq k t, fun n k ⟨idx', _, heq'⟩ ↦ hsucc ▸ ih.dual_sat n k
          ⟨idx', Nat.lt_of_lt_of_le idx'.2 (not_lt.mp hstep), heq'⟩,
        fun n k hunseen ↦ hsucc ▸ ih.unseen_xu n k
          (fun idx' hlt' ↦ hunseen idx' (Nat.lt_succ_of_lt hlt')),
        fun k j hunseen ↦ hsucc ▸ ih.unseen_h k j
          (fun idx' hlt' ↦ hunseen idx' (Nat.lt_succ_of_lt hlt')),
        fun n ↦ hsucc ▸ ih.x_row n, fun k j hj ↦ hsucc ▸ ih.x_batch k j hj⟩

private lemma algLbRun_x_eq_of_lt {K : Type*} [Fintype K] {N : ℕ} (T : Finset ℤ)
    (a : Fin N → ℤ) (q : K → ℕ) (C : K → ℝ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (θmin γ : K → ℝ)
    (idx : Fin T.card) (step : ℕ) (hstep : idx.1 < step) (n : Fin N) (k : K)
    (ha_eq : (T.orderIsoOfFin rfl idx).1 = a n) :
    (algLbRun T a q C v w s d θmin γ step).x n k =
      (algLbRun T a q C v w s d θmin γ (idx.1 + 1)).x n k := by
  induction step with
  | zero => exact False.elim (Nat.not_lt_zero _ hstep)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hstep with hlt | rfl
    · rw [algLbRun_succ]; split_ifs with hm
      · have hne : a n ≠ (T.orderIsoOfFin rfl ⟨m, hm⟩).1 := fun heq ↦ by
          have hidx_eq : idx = ⟨m, hm⟩ :=
            (T.orderIsoOfFin rfl).injective (Subtype.ext (ha_eq.trans heq))
          have hm_eq : idx.1 = m := congrArg Fin.val hidx_eq; omega
        rw [algLbBatchStep_def]; dsimp only; rw [dite_eq_right hne]; exact ih hlt
      · exact ih hlt
    · rfl

/-! ### Lemma 4: Dual Feasibility and Exponential Price Invariant -/

/-- Lemma 4: `Alg_LB` produces a dual feasible solution `(u, p, h)` for `(D^lb)` and maintains
the exact exponential price invariant `p_{kt} = θmin_k * (exp(γ_k * z_{kt} / C_k) - 1)`. -/
theorem algLb_dual_feasible_and_price {K : Type*} [Fintype K] {N : ℕ}
    (T : Finset ℤ) (a : Fin N → ℤ) (q : K → ℕ) (C : K → ℝ)
    (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ)
    (ha : ∀ n, a n ∈ T) (hC : ∀ k, 0 < C k) (hw : ∀ n k, 0 ≤ w n k)
    (hθmin : ∀ k, 0 < θmin k) (hθ_le : ∀ k, θmin k ≤ θmax k)
    (hdmin : ∀ k, 0 < dmin k) (hd_le : ∀ k, dmin k ≤ dmax k) :
    IsLbOmkdDualFeasible T a v w s d
      (algLbDualU T a q C v w s d θmin θmax dmin dmax)
      (algLbDualP T a q C v w s d θmin θmax dmin dmax)
      (algLbDualH T a q C v w s d θmin θmax dmin dmax) ∧
    ∀ k t, algLbDualP T a q C v w s d θmin θmax dmin dmax k t =
      θmin k * (Real.exp (lbGamma θmin θmax dmin dmax k * lbOmkdUtilization w s d
        (algLbPrimal T a q C v w s d θmin θmax dmin dmax) k t / C k) - 1) := by
  have hγ_nn : ∀ k, 0 ≤ lbGamma θmin θmax dmin dmax k := fun k ↦
    zero_le_one.trans (lbGamma_ge_one θmin θmax dmin dmax k (hθmin k) (hθ_le k) (hdmin k) (hd_le k))
  have hinv := algLbRun_invariant T a q C v w s d θmin (lbGamma θmin θmax dmin dmax)
    hC hw (fun k ↦ (hθmin k).le) hγ_nn T.card
  rw [algLbPrimal_def, algLbDualU_def, algLbDualP_def, algLbDualH_def, algLbState_def]
  refine ⟨⟨hinv.u_nonneg, fun k t _ ↦ hinv.p_nonneg k t, fun k i _ ↦ hinv.h_nonneg k i, ?_⟩,
    hinv.p_eq⟩
  intro n k; let idx : Fin T.card := (T.orderIsoOfFin rfl).symm ⟨a n, ha n⟩
  exact hinv.dual_sat n k ⟨idx, idx.2,
    congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply ⟨a n, ha n⟩)⟩

/-! ### Lemma 5: Per-Batch Primal and Dual Objective Changes -/

/-- Lemma 5: In a single batch iteration `i ∈ T` starting from an unprocessed batch state `st`,
(a) if no request in batch `i` is assigned, the state and both objectives are unchanged, and
(b) the dual objective increase satisfies `ΔD ≤ (2 * γmax / log 2) * ΔP` (and
`ΔD / ΔP ≤ 2 * γmax / log 2` whenever at least one request is assigned). -/
theorem algLb_batch_objective_change {K : Type*} [Fintype K] [Nonempty K] {N : ℕ}
    (T : Finset ℤ) (a : Fin N → ℤ) (q : K → ℕ) (C : K → ℝ)
    (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax ε : K → ℝ) (st : LbOmkdState N K) (i : ℤ)
    (hi : i ∈ T) (hq : ∀ k, 0 < q k) (hC : ∀ k, 0 < C k)
    (hv : ∀ n k, 0 ≤ v n k) (hw : ∀ n k, 0 ≤ w n k)
    (hT : ∀ n k, slotInterval (s n k) (d n k) ⊆ T)
    (hθmin : ∀ k, 0 < θmin k) (hθ_le : ∀ k, θmin k ≤ θmax k)
    (hθ_lower : ∀ n k, 0 < v n k → θmin k * (w n k * (d n k : ℝ)) ≤ v n k)
    (hdmin : ∀ k, 0 < dmin k) (hd_le : ∀ k, dmin k ≤ dmax k) (hw_le : ∀ n k, w n k ≤ ε k)
    (hε : ∀ k, ε k ≤ C k * Real.log 2 / ((q k : ℝ) * lbGamma θmin θmax dmin dmax k))
    (hp_nonneg : ∀ k t, 0 ≤ st.p k t) (hx0 : ∀ n k, a n = i → st.x n k = 0)
    (hu0 : ∀ n, a n = i → st.u n = 0) (hh0 : ∀ k, st.h k i = 0) :
    let γ := lbGamma θmin θmax dmin dmax
    let st' := algLbBatchStep a q C v w s d θmin γ st i
    let xBar := batchPrimalOpt q (algLbBatchReducedProfit a v w s d st.p i)
    let ΔP := lbOmkdPrimalObj v st'.x - lbOmkdPrimalObj v st.x
    let ΔD := lbOmkdDualObj T C q st'.u st'.p st'.h - lbOmkdDualObj T C q st.u st.p st.h
    ((∀ n k, xBar n k = 0) → st' = st ∧ ΔP = 0 ∧ ΔD = 0) ∧
    ΔD ≤ (2 * lbGammaMax θmin θmax dmin dmax / Real.log 2) * ΔP ∧
    ((∃ n k, xBar n k = 1) →
      0 < ΔP ∧ ΔD / ΔP ≤ 2 * lbGammaMax θmin θmax dmin dmax / Real.log 2) := by
  dsimp only; set γ := lbGamma θmin θmax dmin dmax
  set r := algLbBatchReducedProfit a v w s d st.p i
  set xBar := batchPrimalOpt q r; set uBar := batchDualU q r; set hBar := batchDualH q r
  set st' := algLbBatchStep a q C v w s d θmin γ st i
  have hγ_ge1 : ∀ k, 1 ≤ γ k := fun k ↦
    lbGamma_ge_one θmin θmax dmin dmax k (hθmin k) (hθ_le k) (hdmin k) (hd_le k)
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ zero_lt_one.trans_le (hγ_ge1 k)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hx_nn : ∀ n k, 0 ≤ xBar n k := fun n k ↦ by
    rcases batchPrimalOpt_binary q r n k with h0 | h1
    · change xBar n k = 0 at h0; rw [h0]
    · change xBar n k = 1 at h1; rw [h1]; exact zero_le_one
  have hΔP_eq : lbOmkdPrimalObj v st'.x - lbOmkdPrimalObj v st.x =
      ∑ n : {n : Fin N // a n = i}, ∑ k : K, v n.1 k * xBar n k := by
    rw [lbOmkdPrimalObj_def, lbOmkdPrimalObj_def, ← Finset.sum_sub_distrib,
      ← sum_dite_eq_subtype a i]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [st']; rw [algLbBatchStep_def]; dsimp only
    split_ifs with hn
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hx0 n k hn, mul_zero, sub_zero]
    · simp
  have hp_diff : ∀ k t, st'.p k t - st.p k t =
      (Real.exp (batchSlotWeight a w s d i xBar k t * γ k / C k) - 1) * (st.p k t + θmin k) :=
    fun k t ↦ by
      have hp' := algLbBatchPriceUpdate_eq a w s d θmin γ C i xBar st.p k t (hC k).ne'
        (batchPrimalOpt_binary q r · k)
      change st'.p k t = _ at hp'; rw [hp', affineExpStep]; ring
  have hΔD_eq : lbOmkdDualObj T C q st'.u st'.p st'.h - lbOmkdDualObj T C q st.u st.p st.h =
      (∑ n : {n : Fin N // a n = i}, ∑ k : K, r n k * xBar n k) +
        ∑ k : K, ∑ t ∈ T, C k * (st'.p k t - st.p k t) := by
    rw [lbOmkdDualObj_def, lbOmkdDualObj_def]
    have hu_diff : (∑ n : Fin N, st'.u n) - (∑ n : Fin N, st.u n) =
        ∑ n : {n : Fin N // a n = i}, uBar n := by
      rw [← Finset.sum_sub_distrib, ← sum_dite_eq_subtype a i]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [st']; rw [algLbBatchStep_def]; dsimp only
      split_ifs with hn <;> [rw [hu0 n hn, sub_zero]; simp]
    have hh_diff : (∑ k : K, ∑ j ∈ T, (q k : ℝ) * st'.h k j) -
        (∑ k : K, ∑ j ∈ T, (q k : ℝ) * st.h k j) = ∑ k : K, (q k : ℝ) * hBar k := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsum_i : (∑ j ∈ T, if j = i then (q k : ℝ) * hBar k else 0) = (q k : ℝ) * hBar k := by
        simp [hi]
      rw [← Finset.sum_sub_distrib, ← hsum_i]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [st']; rw [algLbBatchStep_def]; dsimp only
      split_ifs with hj
      · subst hj; rw [hh0 k, mul_zero, sub_zero]
      · simp
    have hp_sum_diff : (∑ k : K, ∑ t ∈ T, C k * st'.p k t) -
        (∑ k : K, ∑ t ∈ T, C k * st.p k t) = ∑ k : K, ∑ t ∈ T, C k * (st'.p k t - st.p k t) := by
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    have hstrong := batchPrimal_dual_strong_duality q r
    change ∑ n, ∑ k, r n k * xBar n k = (∑ n, uBar n) + ∑ k, (q k : ℝ) * hBar k at hstrong
    linarith
  have hΔD_le : lbOmkdDualObj T C q st'.u st'.p st'.h - lbOmkdDualObj T C q st.u st.p st.h ≤
      (2 * lbGammaMax θmin θmax dmin dmax / Real.log 2) *
        (lbOmkdPrimalObj v st'.x - lbOmkdPrimalObj v st.x) := by
    rw [hΔD_eq, hΔP_eq]
    have hp_bound : ∑ k : K, ∑ t ∈ T, C k * (st'.p k t - st.p k t) ≤
        ∑ k : K, (γ k / Real.log 2) * ∑ n : {n : Fin N // a n = i},
          (w n.1 k * (∑ t ∈ slotInterval (s n.1 k) (d n.1 k), st.p k t) +
            θmin k * (w n.1 k * (d n.1 k : ℝ))) * xBar n k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hW_le : ∀ t, batchSlotWeight a w s d i xBar k t * γ k ≤ C k * Real.log 2 := fun t ↦ by
        by_cases hne_B : Nonempty {n : Fin N // a n = i}
        · obtain ⟨n₀⟩ := hne_B; have hε_nn : 0 ≤ ε k := (hw n₀.1 k).trans (hw_le n₀.1 k)
          have hW_col : batchSlotWeight a w s d i xBar k t ≤ ε k * (q k : ℝ) := by
            have hcol := mul_le_mul_of_nonneg_left (batchPrimalOpt_col_sum_le q r k) hε_nn
            change ε k * ∑ n, xBar n k ≤ ε k * (q k : ℝ) at hcol
            rw [Finset.mul_sum] at hcol; rw [batchSlotWeight]
            refine (Finset.sum_le_sum fun n _ ↦ ?_).trans hcol
            split_ifs <;> [exact mul_le_mul_of_nonneg_right (hw_le n.1 k) (hx_nn n k);
              exact mul_nonneg hε_nn (hx_nn n k)]
          have hqγ_pos : 0 < (q k : ℝ) * γ k := mul_pos (Nat.cast_pos.mpr (hq k)) (hγ_pos k)
          calc batchSlotWeight a w s d i xBar k t * γ k ≤ ε k * ((q k : ℝ) * γ k) := by
                nlinarith [mul_le_mul_of_nonneg_right hW_col (hγ_pos k).le]
            _ ≤ (C k * Real.log 2 / ((q k : ℝ) * γ k)) * ((q k : ℝ) * γ k) :=
                mul_le_mul_of_nonneg_right (hε k) hqγ_pos.le
            _ = C k * Real.log 2 := div_mul_cancel₀ _ hqγ_pos.ne'
        · have hemp : IsEmpty {n : Fin N // a n = i} := not_nonempty_iff.mp hne_B
          have hW0 : batchSlotWeight a w s d i xBar k t = 0 := by simp [batchSlotWeight]
          rw [hW0, zero_mul]; exact mul_nonneg (hC k).le hlog2_pos.le
      have hsum_T : ∑ t ∈ T, C k * (st'.p k t - st.p k t) ≤ (γ k / Real.log 2) *
          ∑ t ∈ T, batchSlotWeight a w s d i xBar k t * (st.p k t + θmin k) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_; rw [hp_diff k t]
        have hexp := exp_div_sub_one_le (batchSlotWeight_nonneg a w s d i xBar k t
          (fun n ↦ hw n k) (fun n ↦ hx_nn n k)) (hγ_pos k).le (hC k) (hW_le t)
        have hcoeff_nn := mul_nonneg (hC k).le (add_nonneg (hp_nonneg k t) (hθmin k).le)
        have hCne : C k ≠ 0 := (hC k).ne'
        calc C k * ((Real.exp (batchSlotWeight a w s d i xBar k t * γ k / C k) - 1) *
              (st.p k t + θmin k))
            = C k * (st.p k t + θmin k) *
                (Real.exp (batchSlotWeight a w s d i xBar k t * γ k / C k) - 1) := by ring
          _ ≤ C k * (st.p k t + θmin k) *
                (batchSlotWeight a w s d i xBar k t * γ k / (C k * Real.log 2)) :=
              mul_le_mul_of_nonneg_left hexp hcoeff_nn
          _ = (γ k / Real.log 2) *
                (batchSlotWeight a w s d i xBar k t * (st.p k t + θmin k)) := by field_simp
      have hswap : (∑ t ∈ T, batchSlotWeight a w s d i xBar k t * (st.p k t + θmin k)) =
          ∑ n : {n : Fin N // a n = i},
            (w n.1 k * (∑ t ∈ slotInterval (s n.1 k) (d n.1 k), st.p k t) +
              θmin k * (w n.1 k * (d n.1 k : ℝ))) * xBar n k := by
        simp_rw [batchSlotWeight, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hite : ∀ t : ℤ, (if t ∈ slotInterval (s n.1 k) (d n.1 k) then
            w n.1 k * xBar n k else 0) * (st.p k t + θmin k) =
            if t ∈ slotInterval (s n.1 k) (d n.1 k) then
              (w n.1 k * xBar n k) * (st.p k t + θmin k) else 0 := fun t ↦ by split_ifs <;> ring
        simp_rw [hite]; rw [Finset.sum_ite_mem T, Finset.inter_eq_right.mpr (hT n.1 k),
          ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_slotInterval,
          nsmul_eq_mul]; ring
      rwa [hswap] at hsum_T
    have hsum_comb : (∑ n : {n : Fin N // a n = i}, ∑ k : K, r n k * xBar n k) +
        (∑ k : K, (γ k / Real.log 2) * ∑ n : {n : Fin N // a n = i},
          (w n.1 k * (∑ t ∈ slotInterval (s n.1 k) (d n.1 k), st.p k t) +
            θmin k * (w n.1 k * (d n.1 k : ℝ))) * xBar n k) =
        ∑ n : {n : Fin N // a n = i}, ∑ k : K, (r n k * xBar n k + (γ k / Real.log 2) *
          (w n.1 k * (∑ t ∈ slotInterval (s n.1 k) (d n.1 k), st.p k t) +
            θmin k * (w n.1 k * (d n.1 k : ℝ))) * xBar n k) := by
      have h1 : (∑ k : K, (γ k / Real.log 2) * ∑ n : {n : Fin N // a n = i},
          (w n.1 k * (∑ t ∈ slotInterval (s n.1 k) (d n.1 k), st.p k t) +
            θmin k * (w n.1 k * (d n.1 k : ℝ))) * xBar n k) =
          ∑ n : {n : Fin N // a n = i}, ∑ k : K,
            (γ k / Real.log 2) * (w n.1 k * (∑ t ∈ slotInterval (s n.1 k) (d n.1 k), st.p k t) +
              θmin k * (w n.1 k * (d n.1 k : ℝ))) * xBar n k := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1]; simp_rw [← Finset.sum_add_distrib]
    have hpoint : ∑ n : {n : Fin N // a n = i}, ∑ k : K, (r n k * xBar n k + (γ k / Real.log 2) *
          (w n.1 k * (∑ t ∈ slotInterval (s n.1 k) (d n.1 k), st.p k t) +
            θmin k * (w n.1 k * (d n.1 k : ℝ))) * xBar n k) ≤
        (2 * lbGammaMax θmin θmax dmin dmax / Real.log 2) *
          ∑ n : {n : Fin N // a n = i}, ∑ k : K, v n.1 k * xBar n k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rcases batchPrimalOpt_binary q r n k with hx_zero | hx_one
      · change xBar n k = 0 at hx_zero; simp [hx_zero]
      · change xBar n k = 1 at hx_one
        have hr_pos : 0 < r n k := by
          by_contra hr_le
          have hx0' := batchPrimalOpt_eq_zero_of_nonpos q r (not_lt.mp hr_le)
          change xBar n k = 0 at hx0'; linarith
        set Pnk := w n.1 k * ∑ t ∈ slotInterval (s n.1 k) (d n.1 k), st.p k t
        have hr_eq : r n k = v n.1 k - Pnk := algLbBatchReducedProfit_def a v w s d st.p i n k
        have hPnk_nn : 0 ≤ Pnk := mul_nonneg (hw n.1 k) (Finset.sum_nonneg fun t _ ↦ hp_nonneg k t)
        have hPnk_le : Pnk ≤ v n.1 k := by linarith
        have hΘ_le := hθ_lower n.1 k (by linarith)
        have ha1 := mul_le_mul_of_nonneg_left hPnk_le
          (sub_nonneg.mpr ((one_le_div hlog2_pos).mpr (hlog2_lt1.le.trans (hγ_ge1 k))))
        have ha2 := mul_le_mul_of_nonneg_left hΘ_le (div_nonneg (hγ_pos k).le hlog2_pos.le)
        have h4 : (2 * γ k / Real.log 2) * v n.1 k ≤
            (2 * lbGammaMax θmin θmax dmin dmax / Real.log 2) * v n.1 k :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (lbGamma θmin θmax dmin dmax) (Finset.mem_univ k))
            (by norm_num)) hlog2_pos.le) (hv n.1 k)
        have hlin1 : (v n.1 k - Pnk) * 1 + (γ k / Real.log 2) *
            (Pnk + θmin k * (w n.1 k * (d n.1 k : ℝ))) * 1 = v n.1 k +
            (γ k / Real.log 2 - 1) * Pnk +
            (γ k / Real.log 2) * (θmin k * (w n.1 k * (d n.1 k : ℝ))) := by ring
        have hlin2 : v n.1 k + (γ k / Real.log 2 - 1) * v n.1 k +
            (γ k / Real.log 2) * v n.1 k = (2 * γ k / Real.log 2) * v n.1 k := by ring
        rw [hx_one, mul_one, hr_eq]; linarith
    linarith
  refine ⟨?_, hΔD_le, ?_⟩
  · intro hx_all
    have hp_eq : st'.p = st.p := by
      ext k t
      have hp' := algLbBatchPriceUpdate_eq a w s d θmin γ C i xBar st.p k t (hC k).ne'
        (batchPrimalOpt_binary q r · k)
      have hW0 : batchSlotWeight a w s d i xBar k t = 0 := by
        rw [batchSlotWeight]; exact Finset.sum_eq_zero fun n _ ↦ by simp [hx_all n k]
      change st'.p k t = _ at hp'; rw [hp', hW0]; simp [affineExpStep]
    have hsum_uh0 : (∑ n : {n : Fin N // a n = i}, uBar n) + ∑ k : K, (q k : ℝ) * hBar k = 0 := by
      have hstrong := batchPrimal_dual_strong_duality q r
      change ∑ n, ∑ k, r n k * xBar n k = (∑ n, uBar n) + ∑ k, (q k : ℝ) * hBar k at hstrong
      rw [← hstrong]; exact Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        simp [hx_all n k]
    obtain ⟨hu_sum0, hh_sum0⟩ := (add_eq_zero_iff_of_nonneg
      (Finset.sum_nonneg fun n _ ↦ batchDualU_nonneg q r n)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (batchDualH_nonneg q r k))).mp
      hsum_uh0
    have huBar0 : ∀ n, uBar n = 0 := fun n ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ batchDualU_nonneg q r m)).mp hu_sum0
        n (Finset.mem_univ n)
    have hhBar0 : ∀ k, hBar k = 0 := fun k ↦
      ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦
        mul_nonneg (Nat.cast_nonneg _) (batchDualH_nonneg q r k'))).mp hh_sum0
        k (Finset.mem_univ k))).resolve_left (Nat.cast_pos.mpr (hq k)).ne')
    have hst_eq : st' = st := by
      ext n k
      · dsimp only [st']; rw [algLbBatchStep_def]; dsimp only
        split_ifs with hn <;> [exact (hx_all ⟨n, hn⟩ k).trans (hx0 n k hn).symm; rfl]
      · dsimp only [st']; rw [algLbBatchStep_def]; dsimp only
        split_ifs with hn <;> [exact (huBar0 ⟨n, hn⟩).trans (hu0 n hn).symm; rfl]
      · rw [hp_eq]
      · dsimp only [st']; rw [algLbBatchStep_def]; dsimp only
        split_ifs with hki
        · subst hki; exact (hhBar0 n).trans (hh0 n).symm
        · rfl
    rw [hst_eq, sub_self, sub_self]; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨n₀, k₀, hx1⟩
    have hr_pos : 0 < r n₀ k₀ := by
      by_contra hr_le
      have hx0' := batchPrimalOpt_eq_zero_of_nonpos q r (not_lt.mp hr_le)
      change xBar n₀ k₀ = 0 at hx0'; linarith
    have hv_pos : 0 < v n₀.1 k₀ := by
      have hr_eq : r n₀ k₀ =
          v n₀.1 k₀ - w n₀.1 k₀ * ∑ t ∈ slotInterval (s n₀.1 k₀) (d n₀.1 k₀), st.p k₀ t :=
        algLbBatchReducedProfit_def a v w s d st.p i n₀ k₀
      have hPnk_nn : 0 ≤ w n₀.1 k₀ * ∑ t ∈ slotInterval (s n₀.1 k₀) (d n₀.1 k₀), st.p k₀ t :=
        mul_nonneg (hw n₀.1 k₀) (Finset.sum_nonneg fun t _ ↦ hp_nonneg k₀ t)
      linarith
    have hΔP_pos : 0 < lbOmkdPrimalObj v st'.x - lbOmkdPrimalObj v st.x := by
      rw [hΔP_eq]
      have hterm_nn : ∀ n : {n : Fin N // a n = i}, ∀ k : K, 0 ≤ v n.1 k * xBar n k :=
        fun n k ↦ mul_nonneg (hv n.1 k) (hx_nn n k)
      have hterm_pos : 0 < v n₀.1 k₀ * xBar n₀ k₀ := by rw [hx1, mul_one]; exact hv_pos
      exact hterm_pos.trans_le ((Finset.single_le_sum (fun k _ ↦ hterm_nn n₀ k)
        (Finset.mem_univ k₀)).trans (Finset.single_le_sum
        (fun n _ ↦ Finset.sum_nonneg fun k _ ↦ hterm_nn n k) (Finset.mem_univ n₀)))
    exact ⟨hΔP_pos, (div_le_iff₀ hΔP_pos).mpr hΔD_le⟩

/-! ### Lemma 6: Primal Feasibility of `Alg_LB` -/

/-- Lemma 6: The primal allocation produced by `Alg_LB` satisfies `IsLbOmkdPrimalFeasible`. -/
theorem algLb_primal_feasible {K : Type*} [Fintype K] {N : ℕ}
    (T : Finset ℤ) (a : Fin N → ℤ) (q : K → ℕ) (C : K → ℝ)
    (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax ε : K → ℝ)
    (ha : ∀ n, a n ∈ T) (hq : ∀ k, 0 < q k) (hC : ∀ k, 0 < C k)
    (hw : ∀ n k, 0 ≤ w n k) (hθmin : ∀ k, 0 < θmin k) (hθ_le : ∀ k, θmin k ≤ θmax k)
    (hθ_upper : ∀ n k, v n k ≤ θmax k * (w n k * (d n k : ℝ)))
    (hdmin : ∀ k, 0 < dmin k) (hd_le : ∀ k, dmin k ≤ dmax k)
    (hd_min : ∀ n k, 0 < d n k → dmin k ≤ (d n k : ℝ))
    (hd_max : ∀ n k, (d n k : ℝ) ≤ dmax k) (hw_le : ∀ n k, w n k ≤ ε k)
    (hε : ∀ k, ε k ≤ C k * Real.log 2 / ((q k : ℝ) * lbGamma θmin θmax dmin dmax k)) :
    IsLbOmkdPrimalFeasible T a q C w s d
      (algLbPrimal T a q C v w s d θmin θmax dmin dmax) := by
  set γ := lbGamma θmin θmax dmin dmax
  have hγ_ge1 : ∀ k, 1 ≤ γ k := fun k ↦
    lbGamma_ge_one θmin θmax dmin dmax k (hθmin k) (hθ_le k) (hdmin k) (hd_le k)
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ zero_lt_one.trans_le (hγ_ge1 k)
  have hinv := algLbRun_invariant T a q C v w s d θmin γ
    hC hw (fun k ↦ (hθmin k).le) (fun k ↦ (hγ_pos k).le) T.card
  rw [algLbPrimal_def, algLbState_def]
  set x := (algLbRun T a q C v w s d θmin γ T.card).x
  refine ⟨fun n k ↦ ?_, hinv.x_row, fun k t₀ _ ↦ ?_, hinv.x_batch⟩
  · rcases hinv.x_bin n k with h0 | h1
    · change x n k = 0 at h0; rw [h0]
    · change x n k = 1 at h1; rw [h1]; exact zero_le_one
  · by_contra hnot
    have hgt : C k < lbOmkdUtilization w s d x k t₀ := lt_of_not_ge hnot
    let I : Finset (Fin N) :=
      Finset.univ.filter fun n ↦ x n k = 1 ∧ t₀ ∈ slotInterval (s n k) (d n k)
    have hutil_eq : lbOmkdUtilization w s d x k t₀ = ∑ n ∈ I, w n k := by
      rw [lbOmkdUtilization_def]
      refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans (Finset.sum_filter _ _).symm
      rcases hinv.x_bin n k with hx0 | hx1
      · change x n k = 0 at hx0
        have hnot : ¬(x n k = 1 ∧ t₀ ∈ slotInterval (s n k) (d n k)) := fun h ↦ by linarith [h.1]
        rw [ite_eq_right hnot, hx0, mul_zero, ite_self]
      · change x n k = 1 at hx1
        by_cases hmem : t₀ ∈ slotInterval (s n k) (d n k)
        · rw [ite_eq_left hmem, ite_eq_left ⟨hx1, hmem⟩, hx1, mul_one]
        · have hnot : ¬(x n k = 1 ∧ t₀ ∈ slotInterval (s n k) (d n k)) := fun h ↦ hmem h.2
          rw [ite_eq_right hmem, ite_eq_right hnot]
    obtain ⟨J, T₀, hJI, _, ht₀_T₀, hJ_sum, hsub, hT₀_card⟩ :=
      exists_half_overlap_finset_of_sum_gt I (fun n ↦ s n k) (fun n ↦ d n k) (fun n ↦ w n k)
        t₀ (C k) (dmin k) (hC k).le (fun n hn ↦ (Finset.mem_filter.mp hn).2.2)
        (fun n hn ↦ hd_min n k (pos_duration_of_mem_slotInterval (Finset.mem_filter.mp hn).2.2))
        (hutil_eq ▸ hgt)
    let Jpos : Finset (Fin N) := J.filter fun n ↦ 0 < w n k
    have hJpos_sum : ∑ n ∈ Jpos, w n k = ∑ n ∈ J, w n k := by
      dsimp only [Jpos]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ ↦ by
        split_ifs with hpos <;> [rfl; exact (le_antisymm (not_lt.mp hpos) (hw n k)).symm]
    have hJpos_ne : Jpos.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hJpos_sum
      linarith [hC k]
    let batchIdx : Fin N → Fin T.card := fun n ↦ (T.orderIsoOfFin rfl).symm ⟨a n, ha n⟩
    obtain ⟨n₀, hn₀_mem, hn₀_eq⟩ := Finset.exists_mem_eq_sup' hJpos_ne batchIdx
    set idx₀ : Fin T.card := Jpos.sup' hJpos_ne batchIdx
    set i₀ : ℤ := (T.orderIsoOfFin rfl idx₀).1
    have hn₀_i₀ : a n₀ = i₀ := by
      have h1 : idx₀ = batchIdx n₀ := hn₀_eq; dsimp only [i₀]; rw [h1]
      exact (congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply ⟨a n₀, ha n₀⟩)).symm
    let N' : Finset (Fin N) := Jpos.filter fun n ↦ a n = i₀
    have hN'_sub : N' ⊆ Jpos := Finset.filter_subset _ _
    have hN'_card : (N'.card : ℝ) ≤ (q k : ℝ) := by
      have hcard_sum : (N'.card : ℝ) = ∑ n ∈ N', if a n = i₀ then x n k else 0 := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn' := Finset.mem_filter.mp hn
        have hx1 := (Finset.mem_filter.mp (hJI (Finset.mem_filter.mp hn'.1).1)).2.1
        split_ifs with h1 <;> [rw [hx1, Nat.cast_one]; exact False.elim (h1 hn'.2)]
      have huniv_le : (∑ n ∈ N', if a n = i₀ then x n k else 0) ≤
          ∑ n : Fin N, if a n = i₀ then x n k else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun n ↦ by
          split_ifs
          · rcases hinv.x_bin n k with h0 | h1
            · change x n k = 0 at h0; rw [h0]
            · change x n k = 1 at h1; rw [h1]; exact zero_le_one
          · exact le_rfl
      exact hcard_sum.trans_le (huniv_le.trans (hinv.x_batch k i₀ (hn₀_i₀ ▸ ha n₀)))
    set st := algLbRun T a q C v w s d θmin γ idx₀.1
    have hinv_st := algLbRun_invariant T a q C v w s d θmin γ
      hC hw (fun k' ↦ (hθmin k').le) (fun k' ↦ (hγ_pos k').le) idx₀.1
    have hz_gt : ∀ t ∈ T₀, C k / 2 - C k * Real.log 2 / γ k < lbOmkdUtilization w s d st.x k t :=
      fun t ht ↦ by
        have hsdiff_le : ∑ n ∈ Jpos \ N', w n k ≤ lbOmkdUtilization w s d st.x k t := by
          rw [lbOmkdUtilization_def]
          have hsub_le : (∑ n ∈ Jpos \ N', w n k) ≤ ∑ n ∈ Jpos \ N',
              if t ∈ slotInterval (s n k) (d n k) then w n k * st.x n k else 0 := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [Finset.mem_sdiff] at hn; have hnJ : n ∈ J := (Finset.mem_filter.mp hn.1).1
            have hne_i₀ : a n ≠ i₀ := fun heq ↦ hn.2 (Finset.mem_filter.mpr ⟨hn.1, heq⟩)
            have hidx_ne : batchIdx n ≠ idx₀ := fun heq ↦ by
              have h1 : a n = (T.orderIsoOfFin rfl (batchIdx n)).1 :=
                (congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply ⟨a n, ha n⟩)).symm
              rw [heq] at h1; exact hne_i₀ h1
            have hidx_lt : (batchIdx n).1 < idx₀.1 :=
              lt_of_le_of_ne (Finset.le_sup' batchIdx hn.1) (fun h ↦ hidx_ne (Fin.ext h))
            have hx1 : st.x n k = 1 :=
              (algLbRun_x_eq_of_lt T a q C v w s d θmin γ (batchIdx n) idx₀.1 hidx_lt n k
                (congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply ⟨a n, ha n⟩))).trans
                ((algLbRun_x_eq_of_lt T a q C v w s d θmin γ (batchIdx n) T.card (batchIdx n).2
                  n k (congrArg Subtype.val
                    ((T.orderIsoOfFin rfl).apply_symm_apply ⟨a n, ha n⟩))).symm.trans
                  (Finset.mem_filter.mp (hJI hnJ)).2.1)
            split_ifs with hmem <;> [rw [hx1, mul_one]; exact False.elim (hmem (hsub n hnJ t ht))]
          have huniv : (∑ n ∈ Jpos \ N',
              if t ∈ slotInterval (s n k) (d n k) then w n k * st.x n k else 0) ≤
              ∑ n : Fin N, if t ∈ slotInterval (s n k) (d n k) then w n k * st.x n k else 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun n ↦ by
              have hx_nn_st : 0 ≤ st.x n k := by
                rcases hinv_st.x_bin n k with h0 | h1
                · change st.x n k = 0 at h0; rw [h0]
                · change st.x n k = 1 at h1; rw [h1]; exact zero_le_one
              split_ifs <;> [exact mul_nonneg (hw n k) hx_nn_st; exact le_rfl]
          exact hsub_le.trans huniv
        have hN'_sum : ∑ n ∈ N', w n k ≤ C k * Real.log 2 / γ k := by
          have hε_nn : 0 ≤ ε k := (hw n₀ k).trans (hw_le n₀ k)
          have hqne : (q k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hq k)).ne'
          calc ∑ n ∈ N', w n k ≤ ∑ _n ∈ N', ε k := Finset.sum_le_sum fun n _ ↦ hw_le n k
            _ = (N'.card : ℝ) * ε k := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (q k : ℝ) * ε k := mul_le_mul_of_nonneg_right hN'_card hε_nn
            _ ≤ (q k : ℝ) * (C k * Real.log 2 / ((q k : ℝ) * γ k)) :=
                mul_le_mul_of_nonneg_left (hε k) (Nat.cast_nonneg _)
            _ = C k * Real.log 2 / γ k := by field_simp
        have hsdiff_eq := Finset.sum_sdiff_eq_sub hN'_sub (f := fun n ↦ w n k)
        linarith
    let M : ℝ := (θmax k / θmin k) * (dmax k / dmin k)
    have hM_pos : 0 < M := mul_pos (div_pos (lt_of_lt_of_le (hθmin k) (hθ_le k)) (hθmin k))
      (div_pos (lt_of_lt_of_le (hdmin k) (hd_le k)) (hdmin k))
    have hγ_eq : Real.exp (γ k / 2 - Real.log 2) - 1 = 2 * M := by
      have harg : 2 + 4 * (θmax k / θmin k) * (dmax k / dmin k) = 2 + 4 * M := by
        dsimp only [M]; ring
      dsimp only [γ]; rw [lbGamma_def, harg]; exact exp_half_gamma_sub_one_eq M (by positivity)
    have hn₀J : n₀ ∈ J := (Finset.mem_filter.mp hn₀_mem).1
    have hprice_gt := sum_price_gt_of_overlap ht₀_T₀ (fun t ht ↦ hsub n₀ hn₀J t ht)
      (fun t _ ↦ hinv_st.p_nonneg k t) (hinv_st.p_eq k) hz_gt hT₀_card hγ_eq
      (hθmin k) (hγ_pos k) (hC k) hM_pos
    have hw₀_pos : 0 < w n₀ k := (Finset.mem_filter.mp hn₀_mem).2
    have hv_le : v n₀ k ≤ (θmin k * dmin k * M) * w n₀ k := by
      have hθmin_ne : θmin k ≠ 0 := (hθmin k).ne'
      have hdmin_ne : dmin k ≠ 0 := (hdmin k).ne'
      have hM_eq : θmin k * dmin k * M = θmax k * dmax k := by dsimp only [M]; field_simp
      have h1 := hθ_upper n₀ k
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd_max n₀ k) hw₀_pos.le)
        ((hθmin k).le.trans (hθ_le k))
      rw [hM_eq]; linarith
    have hr_neg : algLbBatchReducedProfit a v w s d st.p i₀ ⟨n₀, hn₀_i₀⟩ k ≤ 0 := by
      rw [algLbBatchReducedProfit_def]
      have hp_mul : (θmin k * dmin k * M) * w n₀ k <
          w n₀ k * ∑ t ∈ slotInterval (s n₀ k) (d n₀ k), st.p k t := by
        rw [mul_comm (w n₀ k)]; exact mul_lt_mul_of_pos_right hprice_gt hw₀_pos
      linarith
    have hx_zero_step : (algLbRun T a q C v w s d θmin γ (idx₀.1 + 1)).x n₀ k = 0 := by
      rw [algLbRun_succ]; split_ifs with hlt
      · dsimp only [algLbBatchStep]
        split_ifs with hn <;> [exact batchPrimalOpt_eq_zero_of_nonpos q _ hr_neg;
          exact False.elim (hn hn₀_i₀)]
      · exact False.elim (hlt idx₀.2)
    have hx_zero_end : x n₀ k = 0 :=
      (algLbRun_x_eq_of_lt T a q C v w s d θmin γ idx₀ T.card idx₀.2 n₀ k hn₀_i₀.symm).trans
        hx_zero_step
    have hx_one_end : x n₀ k = 1 := (Finset.mem_filter.mp (hJI hn₀J)).2.1
    linarith

/-! ### Theorem 2: Competitive Ratio of `Alg_LB` -/

/-- Theorem 2: Under `(A1)`–`(A3)` and `ε_k ≤ C_k * log 2 / (q_k * γ_k)`, `Alg_LB` outputs an
integral feasible solution for `(P^lb)` with competitive ratio bounded by
`4 * log(2 + 4 * θbarMax * dbarMax) / log 2` and
`(4 * log 6 / log 2) * (1 + log(θbarMax * dbarMax))`. -/
theorem thm2 {K : Type*} [Fintype K] [Nonempty K] {N : ℕ}
    (T : Finset ℤ) (a : Fin N → ℤ) (q : K → ℕ) (C : K → ℝ)
    (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax ε : K → ℝ)
    (ha : ∀ n, a n ∈ T) (hq : ∀ k, 0 < q k) (hC : ∀ k, 0 < C k)
    (hv : ∀ n k, 0 ≤ v n k) (hw : ∀ n k, 0 ≤ w n k)
    (hT : ∀ n k, slotInterval (s n k) (d n k) ⊆ T)
    (hθmin : ∀ k, 0 < θmin k) (hθ_le : ∀ k, θmin k ≤ θmax k)
    (hθ_lower : ∀ n k, 0 < v n k → θmin k * (w n k * (d n k : ℝ)) ≤ v n k)
    (hθ_upper : ∀ n k, v n k ≤ θmax k * (w n k * (d n k : ℝ)))
    (hdmin : ∀ k, 0 < dmin k) (hd_le : ∀ k, dmin k ≤ dmax k)
    (hd_min : ∀ n k, 0 < d n k → dmin k ≤ (d n k : ℝ))
    (hd_max : ∀ n k, (d n k : ℝ) ≤ dmax k) (hw_le : ∀ n k, w n k ≤ ε k)
    (hε : ∀ k, ε k ≤ C k * Real.log 2 / ((q k : ℝ) * lbGamma θmin θmax dmin dmax k)) :
    IsLbOmkdIPFeasible T a q C w s d (algLbPrimal T a q C v w s d θmin θmax dmin dmax) ∧
    (∀ xstar, IsLbOmkdPrimalFeasible T a q C w s d xstar →
      lbOmkdPrimalObj v xstar ≤
        (4 * Real.log (2 + 4 * lbThetaBarMax θmin θmax * lbDBarMax dmin dmax) / Real.log 2) *
          lbOmkdPrimalObj v (algLbPrimal T a q C v w s d θmin θmax dmin dmax)) ∧
    (∀ xstar, IsLbOmkdPrimalFeasible T a q C w s d xstar →
      lbOmkdPrimalObj v xstar ≤
        ((4 * Real.log 6 / Real.log 2) *
          (1 + Real.log (lbThetaBarMax θmin θmax * lbDBarMax dmin dmax))) *
          lbOmkdPrimalObj v (algLbPrimal T a q C v w s d θmin θmax dmin dmax)) := by
  set γ := lbGamma θmin θmax dmin dmax
  have hγ_nn : ∀ k, 0 ≤ γ k := fun k ↦
    zero_le_one.trans (lbGamma_ge_one θmin θmax dmin dmax k (hθmin k) (hθ_le k) (hdmin k) (hd_le k))
  have hfeas := algLb_primal_feasible T a q C v w s d θmin θmax dmin dmax ε
    ha hq hC hw hθmin hθ_le hθ_upper hdmin hd_le hd_min hd_max hw_le hε
  have hinv := algLbRun_invariant T a q C v w s d θmin γ hC hw (fun k ↦ (hθmin k).le) hγ_nn T.card
  have hip : IsLbOmkdIPFeasible T a q C w s d (algLbPrimal T a q C v w s d θmin θmax dmin dmax) :=
    ⟨hfeas, fun n k ↦ by rw [algLbPrimal_def, algLbState_def]; exact hinv.x_bin n k⟩
  have htele : ∀ step : ℕ,
      lbOmkdDualObj T C q (algLbRun T a q C v w s d θmin γ step).u
        (algLbRun T a q C v w s d θmin γ step).p (algLbRun T a q C v w s d θmin γ step).h ≤
      (2 * lbGammaMax θmin θmax dmin dmax / Real.log 2) *
        lbOmkdPrimalObj v (algLbRun T a q C v w s d θmin γ step).x := by
    intro step; induction step with
    | zero => simp [lbOmkdPrimalObj_def, lbOmkdDualObj_def, algLbInitState_def]
    | succ m ih =>
      rw [algLbRun_succ]; split_ifs with hm
      · set st := algLbRun T a q C v w s d θmin γ m
        set idx : Fin T.card := ⟨m, hm⟩; set i : ℤ := (T.orderIsoOfFin rfl idx).1
        have hinv_m := algLbRun_invariant T a q C v w s d θmin γ
          hC hw (fun k ↦ (hθmin k).le) hγ_nn m
        have hunseen_xu : ∀ n k, a n = i → st.x n k = 0 ∧ st.u n = 0 := fun n k hn ↦
          hinv_m.unseen_xu n k fun idx' _ heq ↦ by
            have hidx_eq : idx' = idx :=
              (T.orderIsoOfFin rfl).injective (Subtype.ext (heq.trans hn))
            have hm_eq : idx'.1 = m := congrArg Fin.val hidx_eq; omega
        have hunseen_h : ∀ k, st.h k i = 0 := fun k ↦
          hinv_m.unseen_h k i fun idx' _ heq ↦ by
            have hidx_eq : idx' = idx := (T.orderIsoOfFin rfl).injective (Subtype.ext heq)
            have hm_eq : idx'.1 = m := congrArg Fin.val hidx_eq; omega
        have hstep_le := (algLb_batch_objective_change T a q C v w s d θmin θmax dmin dmax ε st i
          (T.orderIsoOfFin rfl idx).2 hq hC hv hw hT hθmin hθ_le hθ_lower hdmin hd_le hw_le hε
          hinv_m.p_nonneg (fun n k hn ↦ (hunseen_xu n k hn).1)
          (fun n hn ↦ (hunseen_xu n (Classical.arbitrary K) hn).2) hunseen_h).2.1
        linarith
      · exact ih
  have hdual := (algLb_dual_feasible_and_price T a q C v w s d θmin θmax dmin dmax
    ha hC hw hθmin hθ_le hdmin hd_le).1
  have hγmax_le : lbGammaMax θmin θmax dmin dmax ≤
      2 * Real.log (2 + 4 * lbThetaBarMax θmin θmax * lbDBarMax dmin dmax) := by
    rw [lbGammaMax_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_; rw [lbGamma_def]
    have hθ_bar : θmax k / θmin k ≤ lbThetaBarMax θmin θmax :=
      Finset.le_sup' (fun k' ↦ θmax k' / θmin k') (Finset.mem_univ k)
    have hd_bar : dmax k / dmin k ≤ lbDBarMax dmin dmax :=
      Finset.le_sup' (fun k' ↦ dmax k' / dmin k') (Finset.mem_univ k)
    have hθ_nn : 0 ≤ θmax k / θmin k := div_nonneg ((hθmin k).le.trans (hθ_le k)) (hθmin k).le
    have hd_nn : 0 ≤ dmax k / dmin k := div_nonneg ((hdmin k).le.trans (hd_le k)) (hdmin k).le
    have hprod_le : (θmax k / θmin k) * (dmax k / dmin k) ≤
        lbThetaBarMax θmin θmax * lbDBarMax dmin dmax :=
      mul_le_mul hθ_bar hd_bar hd_nn (hθ_nn.trans hθ_bar)
    have harg_le : 2 + 4 * (θmax k / θmin k) * (dmax k / dmin k) ≤
        2 + 4 * lbThetaBarMax θmin θmax * lbDBarMax dmin dmax := by
      rw [mul_assoc 4, mul_assoc 4]; linarith
    have hlog_le := Real.log_le_log (by positivity) harg_le; linarith
  have hprimal_nn : 0 ≤ lbOmkdPrimalObj v (algLbPrimal T a q C v w s d θmin θmax dmin dmax) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv n k) (hfeas.1 n k)
  have hbound1 : ∀ xstar, IsLbOmkdPrimalFeasible T a q C w s d xstar →
      lbOmkdPrimalObj v xstar ≤
        (4 * Real.log (2 + 4 * lbThetaBarMax θmin θmax * lbDBarMax dmin dmax) / Real.log 2) *
          lbOmkdPrimalObj v (algLbPrimal T a q C v w s d θmin θmax dmin dmax) := by
    intro xstar hxstar
    have hweak := lbOmkd_weak_duality T a q C v w s d xstar
      (algLbDualU T a q C v w s d θmin θmax dmin dmax)
      (algLbDualP T a q C v w s d θmin θmax dmin dmax)
      (algLbDualH T a q C v w s d θmin θmax dmin dmax) ha hT hxstar hdual
    have htele_end := htele T.card
    rw [← algLbState_def, ← algLbPrimal_def, ← algLbDualU_def, ← algLbDualP_def,
      ← algLbDualH_def] at htele_end
    have hcr_le : 2 * lbGammaMax θmin θmax dmin dmax / Real.log 2 ≤
        4 * Real.log (2 + 4 * lbThetaBarMax θmin θmax * lbDBarMax dmin dmax) / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le
    exact hweak.trans (htele_end.trans (mul_le_mul_of_nonneg_right hcr_le hprimal_nn))
  have hprod_ge1 : 1 ≤ lbThetaBarMax θmin θmax * lbDBarMax dmin dmax := by
    obtain ⟨k₀⟩ := ‹Nonempty K›
    have h1 : 1 ≤ lbThetaBarMax θmin θmax := ((one_le_div (hθmin k₀)).mpr (hθ_le k₀)).trans
      (Finset.le_sup' (fun k ↦ θmax k / θmin k) (Finset.mem_univ k₀))
    have h2 : 1 ≤ lbDBarMax dmin dmax := ((one_le_div (hdmin k₀)).mpr (hd_le k₀)).trans
      (Finset.le_sup' (fun k ↦ dmax k / dmin k) (Finset.mem_univ k₀))
    simpa using mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1)
  have hcr := competitive_ratio_log_bound hprod_ge1; rw [← mul_assoc 4] at hcr
  exact ⟨hip, hbound1, fun xstar hxstar ↦
    (hbound1 xstar hxstar).trans (mul_le_mul_of_nonneg_right hcr hprimal_nn)⟩

/-- Pure logarithmic `O(log(θbarMax * dbarMax))` competitive ratio of `Alg_LB` whenever
`2 ≤ θbarMax * dbarMax`. -/
theorem thm2_pure_log {K : Type*} [Fintype K] [Nonempty K] {N : ℕ}
    (T : Finset ℤ) (a : Fin N → ℤ) (q : K → ℕ) (C : K → ℝ)
    (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax ε : K → ℝ)
    (ha : ∀ n, a n ∈ T) (hq : ∀ k, 0 < q k) (hC : ∀ k, 0 < C k)
    (hv : ∀ n k, 0 ≤ v n k) (hw : ∀ n k, 0 ≤ w n k)
    (hT : ∀ n k, slotInterval (s n k) (d n k) ⊆ T)
    (hθmin : ∀ k, 0 < θmin k) (hθ_le : ∀ k, θmin k ≤ θmax k)
    (hθ_lower : ∀ n k, 0 < v n k → θmin k * (w n k * (d n k : ℝ)) ≤ v n k)
    (hθ_upper : ∀ n k, v n k ≤ θmax k * (w n k * (d n k : ℝ)))
    (hdmin : ∀ k, 0 < dmin k) (hd_le : ∀ k, dmin k ≤ dmax k)
    (hd_min : ∀ n k, 0 < d n k → dmin k ≤ (d n k : ℝ))
    (hd_max : ∀ n k, (d n k : ℝ) ≤ dmax k) (hw_le : ∀ n k, w n k ≤ ε k)
    (hε : ∀ k, ε k ≤ C k * Real.log 2 / ((q k : ℝ) * lbGamma θmin θmax dmin dmax k))
    (hge2 : 2 ≤ lbThetaBarMax θmin θmax * lbDBarMax dmin dmax) :
    ∀ xstar, IsLbOmkdPrimalFeasible T a q C w s d xstar →
      lbOmkdPrimalObj v xstar ≤ ((4 * Real.log 6 / Real.log 2) * (1 / Real.log 2 + 1) *
        Real.log (lbThetaBarMax θmin θmax * lbDBarMax dmin dmax)) *
        lbOmkdPrimalObj v (algLbPrimal T a q C v w s d θmin θmax dmin dmax) := by
  have hmain := thm2 T a q C v w s d θmin θmax dmin dmax ε
    ha hq hC hv hw hT hθmin hθ_le hθ_lower hθ_upper hdmin hd_le hd_min hd_max hw_le hε
  have hprimal_nn : 0 ≤ lbOmkdPrimalObj v (algLbPrimal T a q C v w s d θmin θmax dmin dmax) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hv n k) (hmain.1.1.1 n k)
  have hcr := competitive_ratio_pure_log_bound hge2; rw [← mul_assoc 4] at hcr
  exact fun xstar hxstar ↦
    (hmain.2.1 xstar hxstar).trans (mul_le_mul_of_nonneg_right hcr hprimal_nn)

/-! ### Non-Vacuous Multi-Batch, Multi-Resource Witness -/

/-- Concrete multi-batch (`2` arrival slots), multi-request (`Fin 4`), multi-resource (`Fin 2`,
with `q 0 = 2`, `q 1 = 1`) witness proving all hypotheses of `thm2` and `thm2_pure_log` are
jointly consistent and yield strictly positive primal reward. -/
theorem lbOmkd_nonvacuous_witness :
    ∃ (T : Finset ℤ) (a : Fin 4 → ℤ) (q : Fin 2 → ℕ) (C : Fin 2 → ℝ)
      (v w : Fin 4 → Fin 2 → ℝ) (s : Fin 4 → Fin 2 → ℤ) (d : Fin 4 → Fin 2 → ℕ)
      (θmin θmax dmin dmax ε : Fin 2 → ℝ),
      q 0 = 2 ∧ q 1 = 1 ∧ (∀ n, a n ∈ T) ∧ (∀ k, 0 < q k) ∧ (∀ k, 0 < C k) ∧
      (∀ n k, 0 ≤ v n k) ∧ (∀ n k, 0 ≤ w n k) ∧
      (∀ n k, slotInterval (s n k) (d n k) ⊆ T) ∧
      (∀ k, 0 < θmin k) ∧ (∀ k, θmin k ≤ θmax k) ∧
      (∀ n k, 0 < v n k → θmin k * (w n k * (d n k : ℝ)) ≤ v n k) ∧
      (∀ n k, v n k ≤ θmax k * (w n k * (d n k : ℝ))) ∧
      (∀ k, 0 < dmin k) ∧ (∀ k, dmin k ≤ dmax k) ∧
      (∀ n k, 0 < d n k → dmin k ≤ (d n k : ℝ)) ∧ (∀ n k, (d n k : ℝ) ≤ dmax k) ∧
      (∀ n k, w n k ≤ ε k) ∧
      (∀ k, ε k ≤ C k * Real.log 2 / ((q k : ℝ) * lbGamma θmin θmax dmin dmax k)) ∧
      2 ≤ lbThetaBarMax θmin θmax * lbDBarMax dmin dmax ∧
      0 < lbOmkdPrimalObj v (algLbPrimal T a q C v w s d θmin θmax dmin dmax) := by
  let T : Finset ℤ := {0, 1, 2, 3}; let a : Fin 4 → ℤ := ![0, 0, 0, 1]
  let q : Fin 2 → ℕ := ![2, 1]; let C : Fin 2 → ℝ := ![100, 100]
  let v : Fin 4 → Fin 2 → ℝ := ![ ![2, 1], ![2, 2], ![1, 2], ![2, 2] ]
  let w : Fin 4 → Fin 2 → ℝ := fun _ _ ↦ 1
  let s : Fin 4 → Fin 2 → ℤ := ![ ![0, 0], ![0, 0], ![0, 0], ![1, 1] ]
  let d : Fin 4 → Fin 2 → ℕ := ![ ![1, 1], ![2, 2], ![1, 1], ![2, 2] ]
  let θmin : Fin 2 → ℝ := ![1, 1]; let θmax : Fin 2 → ℝ := ![2, 2]
  let dmin : Fin 2 → ℝ := ![1, 1]; let dmax : Fin 2 → ℝ := ![2, 2]; let ε : Fin 2 → ℝ := ![1, 1]
  have ha : ∀ n, a n ∈ T := fun n ↦ by fin_cases n <;> decide
  have hq : ∀ k, 0 < q k := fun k ↦ by fin_cases k <;> decide
  have hC : ∀ k, 0 < C k := fun k ↦ by fin_cases k <;> norm_num [C]
  have hv : ∀ n k, 0 ≤ v n k := fun n k ↦ by fin_cases n <;> fin_cases k <;> norm_num [v]
  have hw : ∀ n k, 0 ≤ w n k := fun _ _ ↦ zero_le_one
  have hT : ∀ n k, slotInterval (s n k) (d n k) ⊆ T := fun n k t ht ↦ by
    rw [mem_slotInterval_iff] at ht; simp only [T, Finset.mem_insert, Finset.mem_singleton]
    fin_cases n <;> fin_cases k <;> simp [s, d] at ht <;> omega
  have hθmin : ∀ k, 0 < θmin k := fun k ↦ by fin_cases k <;> norm_num [θmin]
  have hθ_le : ∀ k, θmin k ≤ θmax k := fun k ↦ by fin_cases k <;> norm_num [θmin, θmax]
  have hθ_lower : ∀ n k, 0 < v n k → θmin k * (w n k * (d n k : ℝ)) ≤ v n k := fun n k _ ↦ by
    fin_cases n <;> fin_cases k <;> norm_num [θmin, w, d, v]
  have hθ_upper : ∀ n k, v n k ≤ θmax k * (w n k * (d n k : ℝ)) := fun n k ↦ by
    fin_cases n <;> fin_cases k <;> norm_num [θmax, w, d, v]
  have hdmin : ∀ k, 0 < dmin k := fun k ↦ by fin_cases k <;> norm_num [dmin]
  have hd_le : ∀ k, dmin k ≤ dmax k := fun k ↦ by fin_cases k <;> norm_num [dmin, dmax]
  have hd_min : ∀ n k, 0 < d n k → dmin k ≤ (d n k : ℝ) := fun n k _ ↦ by
    fin_cases n <;> fin_cases k <;> norm_num [dmin, d]
  have hd_max : ∀ n k, (d n k : ℝ) ≤ dmax k := fun n k ↦ by
    fin_cases n <;> fin_cases k <;> norm_num [dmax, d]
  have hw_le : ∀ n k, w n k ≤ ε k := fun n k ↦ by fin_cases k <;> norm_num [w, ε]
  have hε : ∀ k, ε k ≤ C k * Real.log 2 / ((q k : ℝ) * lbGamma θmin θmax dmin dmax k) := by
    intro k
    have hγ_eq : lbGamma θmin θmax dmin dmax k = 2 * Real.log 18 := by
      rw [lbGamma_def]; fin_cases k <;> norm_num [θmin, θmax, dmin, dmax]
    rw [hγ_eq]; have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog18_le : Real.log 18 ≤ 5 * Real.log 2 := by
      simpa [Real.log_pow] using Real.log_le_log (by norm_num) (by norm_num : (18 : ℝ) ≤ 2 ^ 5)
    fin_cases k <;> · dsimp [ε, C, q]; rw [le_div_iff₀ (by positivity)]; norm_num; linarith
  have hθbar : lbThetaBarMax θmin θmax = 2 := by
    rw [lbThetaBarMax_def]
    exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ by
      fin_cases k <;> norm_num [θmin, θmax]) (le_trans (by norm_num [θmin, θmax])
      (Finset.le_sup' (fun k ↦ θmax k / θmin k) (Finset.mem_univ (0 : Fin 2))))
  have hdbar : lbDBarMax dmin dmax = 2 := by
    rw [lbDBarMax_def]
    exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ by
      fin_cases k <;> norm_num [dmin, dmax]) (le_trans (by norm_num [dmin, dmax])
      (Finset.le_sup' (fun k ↦ dmax k / dmin k) (Finset.mem_univ (0 : Fin 2))))
  have hge2 : 2 ≤ lbThetaBarMax θmin θmax * lbDBarMax dmin dmax := by rw [hθbar, hdbar]; norm_num
  have hthm := thm2 T a q C v w s d θmin θmax dmin dmax ε
    ha hq hC hv hw hT hθmin hθ_le hθ_lower hθ_upper hdmin hd_le hd_min hd_max hw_le hε
  let xstar : Fin 4 → Fin 2 → ℝ := fun n k ↦ if n = 0 ∧ k = 0 then 1 else 0
  have hxstar_feas : IsLbOmkdPrimalFeasible T a q C w s d xstar := by
    refine ⟨fun n k ↦ by simp only [xstar]; split_ifs <;> norm_num,
      fun n ↦ by fin_cases n <;> simp [xstar], fun k t _ ↦ ?_, fun k i _ ↦ ?_⟩
    · have hle : lbOmkdUtilization w s d xstar k t ≤ 1 := by
        rw [lbOmkdUtilization_def]; fin_cases k
        · simp [xstar, w, Fin.sum_univ_four]; split_ifs <;> norm_num
        · simp [xstar]
      exact hle.trans (by fin_cases k <;> norm_num [C])
    · have hle : (∑ n : Fin 4, if a n = i then xstar n k else 0) ≤ 1 := by
        fin_cases k
        · simp [xstar, Fin.sum_univ_four]; split_ifs <;> norm_num
        · simp [xstar]
      exact hle.trans (by fin_cases k <;> norm_num [q])
  have hxstar_obj : lbOmkdPrimalObj v xstar = 2 := by simp [lbOmkdPrimalObj_def, xstar, v]
  have hbound := hthm.2.1 xstar hxstar_feas; rw [hxstar_obj, hθbar, hdbar] at hbound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcr_pos : 0 < 4 * Real.log (2 + 4 * 2 * 2) / Real.log 2 := by
    have : 0 < Real.log (2 + 4 * 2 * 2) := Real.log_pos (by norm_num); positivity
  have hprimal_pos : 0 < lbOmkdPrimalObj v (algLbPrimal T a q C v w s d θmin θmax dmin dmax) := by
    by_contra hle; have h1 := mul_nonpos_of_nonneg_of_nonpos hcr_pos.le (not_lt.mp hle); linarith
  exact ⟨T, a, q, C, v, w, s, d, θmin, θmax, dmin, dmax, ε,
    rfl, rfl, ha, hq, hC, hv, hw, hT, hθmin, hθ_le, hθ_lower, hθ_upper,
    hdmin, hd_le, hd_min, hd_max, hw_le, hε, hge2, hprimal_pos⟩

end Papers.arxiv_2510_04737
