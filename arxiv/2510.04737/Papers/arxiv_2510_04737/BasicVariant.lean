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

public import Papers.arxiv_2510_04737.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Basic Variant of Online Multiple Resource Allocation with Departures

This module formalizes the offline integer/linear programming formulations, dual program, weak LP
duality, exponential primal-dual online algorithm, competitive-ratio analysis, and non-vacuity
witness for the basic Online Multiple Resource Allocation with Departures problem
(`arXiv:2510.04737v1`, Section 4).

## Main declarations

- `omkdPrimalObj`, `omkdDualObj`, `omkdUtilization`, `IsOmkdPrimalFeasible`,
  `IsOmkdIPFeasible`, `IsOmkdDualFeasible`, `omkd_weak_duality`: offline LP/IP/dual formulations
  and weak LP duality.
- `omkdGamma`, `omkdThetaBarMax`, `omkdDBarMax`, `OmkdState`, `omkdStep`, `omkdRun`, `alg1Primal`,
  `alg1DualU`, `alg1DualP`: exponential primal-dual online algorithm.
- `alg1_dual_feasible_and_price`: dual feasibility and exponential price-utilization invariant.
- `alg1_step_objective_change`: per-step primal-dual objective ratio bound.
- `alg1_primal_feasible`: integral primal feasibility via interval-halving overlap.
- `thm1`, `thm1_pure_log`: logarithmic competitive-ratio bounds under standard Lean axioms.
- `omkd_nonvacuous_witness`: multi-request, multi-resource witness inhabiting all hypotheses.

## Source correspondence

- `main_manuscript.tex`: Section 4,
  Programs `(IP)`, `(P)`, `(D)`, Algorithm 1, Lemma 1,
  Lemma 2, Lemma 3, and Theorem 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_04737

/-! ### Offline Integer, Linear, and Dual Programs -/

/-- Primal objective value `∑ n, ∑ k, v n k * x n k` for the basic `OMKD` problem. -/
def omkdPrimalObj {N : ℕ} {K : Type*} [Fintype K]
    (v x : Fin N → K → ℝ) : ℝ :=
  ∑ n : Fin N, ∑ k : K, v n k * x n k

/-- Definitional unfolding of `omkdPrimalObj`. -/
lemma omkdPrimalObj_def {N : ℕ} {K : Type*} [Fintype K]
    (v x : Fin N → K → ℝ) :
    omkdPrimalObj v x = ∑ n : Fin N, ∑ k : K, v n k * x n k :=
  rfl

/-- Dual objective value `(∑ n, u n) + ∑ k, ∑ t ∈ T, C k * p k t` for the basic `OMKD` LP. -/
def omkdDualObj {N : ℕ} {K : Type*} [Fintype K]
    (T : Finset ℤ) (C : K → ℝ) (u : Fin N → ℝ) (p : K → ℤ → ℝ) : ℝ :=
  (∑ n : Fin N, u n) + ∑ k : K, ∑ t ∈ T, C k * p k t

/-- Definitional unfolding of `omkdDualObj`. -/
lemma omkdDualObj_def {N : ℕ} {K : Type*} [Fintype K]
    (T : Finset ℤ) (C : K → ℝ) (u : Fin N → ℝ) (p : K → ℤ → ℝ) :
    omkdDualObj T C u p = (∑ n : Fin N, u n) + ∑ k : K, ∑ t ∈ T, C k * p k t :=
  rfl

/-- Resource utilization `z_{kt} = ∑_{n : t ∈ T_{nk}} w_{nk} x_{nk}` at slot `t` of `k`. -/
def omkdUtilization {N : ℕ} {K : Type*}
    (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (x : Fin N → K → ℝ) (k : K) (t : ℤ) : ℝ :=
  ∑ n : Fin N, if t ∈ slotInterval (s n k) (d n k) then w n k * x n k else 0

/-- Definitional unfolding of `omkdUtilization`. -/
lemma omkdUtilization_def {N : ℕ} {K : Type*}
    (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (x : Fin N → K → ℝ) (k : K) (t : ℤ) :
    omkdUtilization w s d x k t =
      ∑ n : Fin N, if t ∈ slotInterval (s n k) (d n k) then w n k * x n k else 0 :=
  rfl

/-- Feasibility for the LP relaxation `(P)` of `OMKD`. -/
def IsOmkdPrimalFeasible {N : ℕ} {K : Type*} [Fintype K]
    (T : Finset ℤ) (C : K → ℝ) (w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (x : Fin N → K → ℝ) : Prop :=
  (∀ n k, 0 ≤ x n k) ∧
  (∀ n, ∑ k : K, x n k ≤ 1) ∧
  (∀ k, ∀ t ∈ T, omkdUtilization w s d x k t ≤ C k)

/-- Definitional unfolding of `IsOmkdPrimalFeasible`. -/
lemma isOmkdPrimalFeasible_def {N : ℕ} {K : Type*} [Fintype K]
    (T : Finset ℤ) (C : K → ℝ) (w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (x : Fin N → K → ℝ) :
    IsOmkdPrimalFeasible T C w s d x =
      ((∀ n k, 0 ≤ x n k) ∧
      (∀ n, ∑ k : K, x n k ≤ 1) ∧
      (∀ k, ∀ t ∈ T, omkdUtilization w s d x k t ≤ C k)) :=
  rfl

/-- Characterization of `IsOmkdPrimalFeasible`. -/
@[simp, grind =]
lemma isOmkdPrimalFeasible_iff {N : ℕ} {K : Type*} [Fintype K]
    (T : Finset ℤ) (C : K → ℝ) (w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (x : Fin N → K → ℝ) :
    IsOmkdPrimalFeasible T C w s d x ↔
      (∀ n k, 0 ≤ x n k) ∧
      (∀ n, ∑ k : K, x n k ≤ 1) ∧
      (∀ k, ∀ t ∈ T, omkdUtilization w s d x k t ≤ C k) :=
  Iff.rfl

/-- Feasibility for the binary integer program `(IP)` of `OMKD`. -/
def IsOmkdIPFeasible {N : ℕ} {K : Type*} [Fintype K]
    (T : Finset ℤ) (C : K → ℝ) (w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (x : Fin N → K → ℝ) : Prop :=
  IsOmkdPrimalFeasible T C w s d x ∧ ∀ n k, x n k = 0 ∨ x n k = 1

/-- Definitional unfolding of `IsOmkdIPFeasible`. -/
lemma isOmkdIPFeasible_def {N : ℕ} {K : Type*} [Fintype K]
    (T : Finset ℤ) (C : K → ℝ) (w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (x : Fin N → K → ℝ) :
    IsOmkdIPFeasible T C w s d x =
      (IsOmkdPrimalFeasible T C w s d x ∧ ∀ n k, x n k = 0 ∨ x n k = 1) :=
  rfl

/-- Characterization of `IsOmkdIPFeasible`. -/
@[simp, grind =]
lemma isOmkdIPFeasible_iff {N : ℕ} {K : Type*} [Fintype K]
    (T : Finset ℤ) (C : K → ℝ) (w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ) (x : Fin N → K → ℝ) :
    IsOmkdIPFeasible T C w s d x ↔
      IsOmkdPrimalFeasible T C w s d x ∧ ∀ n k, x n k = 0 ∨ x n k = 1 :=
  Iff.rfl

/-- Feasibility for the dual LP `(D)` of `OMKD`. -/
def IsOmkdDualFeasible {N : ℕ} {K : Type*}
    (T : Finset ℤ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (u : Fin N → ℝ) (p : K → ℤ → ℝ) : Prop :=
  (∀ n, 0 ≤ u n) ∧
  (∀ k, ∀ t ∈ T, 0 ≤ p k t) ∧
  (∀ n k, v n k ≤ u n + w n k * ∑ t ∈ slotInterval (s n k) (d n k), p k t)

/-- Definitional unfolding of `IsOmkdDualFeasible`. -/
lemma isOmkdDualFeasible_def {N : ℕ} {K : Type*}
    (T : Finset ℤ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (u : Fin N → ℝ) (p : K → ℤ → ℝ) :
    IsOmkdDualFeasible T v w s d u p =
      ((∀ n, 0 ≤ u n) ∧
      (∀ k, ∀ t ∈ T, 0 ≤ p k t) ∧
      (∀ n k, v n k ≤ u n + w n k * ∑ t ∈ slotInterval (s n k) (d n k), p k t)) :=
  rfl

/-- Characterization of `IsOmkdDualFeasible`. -/
@[simp, grind =]
lemma isOmkdDualFeasible_iff {N : ℕ} {K : Type*}
    (T : Finset ℤ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (u : Fin N → ℝ) (p : K → ℤ → ℝ) :
    IsOmkdDualFeasible T v w s d u p ↔
      (∀ n, 0 ≤ u n) ∧
      (∀ k, ∀ t ∈ T, 0 ≤ p k t) ∧
      (∀ n k, v n k ≤ u n + w n k * ∑ t ∈ slotInterval (s n k) (d n k), p k t) :=
  Iff.rfl

/-- Weak LP duality for `OMKD`: every primal feasible `x` and dual feasible `(u, p)` satisfy
`omkdPrimalObj v x ≤ omkdDualObj T C u p`. -/
theorem omkd_weak_duality {N : ℕ} {K : Type*} [Fintype K]
    (T : Finset ℤ) (C : K → ℝ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (x : Fin N → K → ℝ) (u : Fin N → ℝ) (p : K → ℤ → ℝ)
    (hsub : ∀ n k, slotInterval (s n k) (d n k) ⊆ T)
    (hx : IsOmkdPrimalFeasible T C w s d x)
    (hup : IsOmkdDualFeasible T v w s d u p) :
    omkdPrimalObj v x ≤ omkdDualObj T C u p := by
  classical
  rcases hx with ⟨hx_nonneg, hx_row, hx_cap⟩
  rcases hup with ⟨hu_nonneg, hp_nonneg, hdual⟩
  have h1 : omkdPrimalObj v x ≤
      ∑ n : Fin N, ∑ k : K,
        (u n + w n k * ∑ t ∈ slotInterval (s n k) (d n k), p k t) * x n k := by
    rw [omkdPrimalObj_def]
    exact Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (hdual n k) (hx_nonneg n k)
  have hsplit :
      (∑ n : Fin N, ∑ k : K,
        (u n + w n k * ∑ t ∈ slotInterval (s n k) (d n k), p k t) * x n k) =
      (∑ n : Fin N, u n * ∑ k : K, x n k) +
      (∑ k : K, ∑ t ∈ T, omkdUtilization w s d x k t * p k t) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hswap : (∑ n : Fin N, w n k * (∑ t ∈ slotInterval (s n k) (d n k), p k t) * x n k) =
        ∑ n : Fin N, ∑ t ∈ T,
          (if t ∈ slotInterval (s n k) (d n k) then w n k * x n k * p k t else 0) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfilt : T.filter (fun t ↦ t ∈ slotInterval (s n k) (d n k)) =
          slotInterval (s n k) (d n k) := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right]
        exact hsub n k
      rw [hfilt, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [omkdUtilization_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> ring
  have h2 : (∑ n : Fin N, u n * ∑ k : K, x n k) ≤ ∑ n : Fin N, u n := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    simpa using mul_le_mul_of_nonneg_left (hx_row n) (hu_nonneg n)
  have h3 : (∑ k : K, ∑ t ∈ T, omkdUtilization w s d x k t * p k t) ≤
      ∑ k : K, ∑ t ∈ T, C k * p k t :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun t ht ↦
      mul_le_mul_of_nonneg_right (hx_cap k t ht) (hp_nonneg k t ht)
  rw [omkdDualObj_def]
  linarith

/-! ### Exponential Primal-Dual Online Algorithm -/

/-- Dual scaling exponent `γ_k = 2 * log(2 + 4 * (θmax k / θmin k) * (dmax k / dmin k))`. -/
noncomputable def omkdGamma {K : Type*}
    (θmin θmax dmin dmax : K → ℝ) (k : K) : ℝ :=
  2 * Real.log (2 + 4 * (θmax k / θmin k) * (dmax k / dmin k))

/-- Definitional unfolding of `omkdGamma`. -/
lemma omkdGamma_def {K : Type*}
    (θmin θmax dmin dmax : K → ℝ) (k : K) :
    omkdGamma θmin θmax dmin dmax k =
      2 * Real.log (2 + 4 * (θmax k / θmin k) * (dmax k / dmin k)) :=
  rfl

/-- Maximum value-density fluctuation ratio `θ̄^{max} = max_k (θmax k / θmin k)`. -/
noncomputable def omkdThetaBarMax {K : Type*} [Fintype K] [Nonempty K]
    (θmin θmax : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ θmax k / θmin k

/-- Definitional unfolding of `omkdThetaBarMax`. -/
lemma omkdThetaBarMax_def {K : Type*} [Fintype K] [Nonempty K]
    (θmin θmax : K → ℝ) :
    omkdThetaBarMax θmin θmax =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ θmax k / θmin k :=
  rfl

/-- Maximum duration fluctuation ratio `d̄^{max} = max_k (dmax k / dmin k)`. -/
noncomputable def omkdDBarMax {K : Type*} [Fintype K] [Nonempty K]
    (dmin dmax : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ dmax k / dmin k

/-- Definitional unfolding of `omkdDBarMax`. -/
lemma omkdDBarMax_def {K : Type*} [Fintype K] [Nonempty K]
    (dmin dmax : K → ℝ) :
    omkdDBarMax dmin dmax =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ dmax k / dmin k :=
  rfl

/-- Multiplicative price update factor `μ_{nk} = exp(w_{nk} * γ_k / C_k)`. -/
noncomputable def omkdMu {N : ℕ} {K : Type*}
    (C : K → ℝ) (w : Fin N → K → ℝ) (γ : K → ℝ) (n : Fin N) (k : K) : ℝ :=
  Real.exp (w n k * γ k / C k)

/-- Definitional unfolding of `omkdMu`. -/
lemma omkdMu_def {N : ℕ} {K : Type*}
    (C : K → ℝ) (w : Fin N → K → ℝ) (γ : K → ℝ) (n : Fin N) (k : K) :
    omkdMu C w γ n k = Real.exp (w n k * γ k / C k) :=
  rfl

/-- Additive price update term `β_{nk} = θmin_k * (μ_{nk} - 1)`. -/
noncomputable def omkdBeta {N : ℕ} {K : Type*}
    (θmin C : K → ℝ) (w : Fin N → K → ℝ) (γ : K → ℝ) (n : Fin N) (k : K) : ℝ :=
  θmin k * (omkdMu C w γ n k - 1)

/-- Definitional unfolding of `omkdBeta`. -/
lemma omkdBeta_def {N : ℕ} {K : Type*}
    (θmin C : K → ℝ) (w : Fin N → K → ℝ) (γ : K → ℝ) (n : Fin N) (k : K) :
    omkdBeta θmin C w γ n k = θmin k * (omkdMu C w γ n k - 1) :=
  rfl

/-- Primal-dual algorithm state `(x, u, p)` for `N` requests and resource type `K`. -/
@[ext]
structure OmkdState (N : ℕ) (K : Type*) where
  /-- Primal assignment variables `x_{nk}`. -/
  x : Fin N → K → ℝ
  /-- Request dual utility variables `u_n`. -/
  u : Fin N → ℝ
  /-- Time-slot resource dual prices `p_{kt}`. -/
  p : K → ℤ → ℝ

/-- Initial zero state `(0, 0, 0)` of the online algorithm. -/
def omkdInit (N : ℕ) (K : Type*) : OmkdState N K :=
  ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩

/-- Definitional unfolding of `omkdInit`. -/
lemma omkdInit_def (N : ℕ) (K : Type*) :
    omkdInit N K = ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0⟩ :=
  rfl

/-- Resource `k* = argmax_k (v_{nk} - w_{nk} ∑_{t ∈ T_{nk}} p_{kt})` maximizing net utility. -/
noncomputable def omkdKStar {N : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (p : K → ℤ → ℝ) (n : Fin N) : K :=
  argmaxFinset fun k ↦ v n k - w n k * ∑ t ∈ slotInterval (s n k) (d n k), p k t

/-- Definitional unfolding of `omkdKStar`. -/
lemma omkdKStar_def {N : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (p : K → ℤ → ℝ) (n : Fin N) :
    omkdKStar v w s d p n =
      argmaxFinset fun k ↦ v n k - w n k * ∑ t ∈ slotInterval (s n k) (d n k), p k t :=
  rfl

/-- Maximum net utility `v_{n k*} - w_{n k*} ∑_{t ∈ T_{n k*}} p_{k* t}` for request `n`. -/
noncomputable def omkdMargin {N : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (p : K → ℤ → ℝ) (n : Fin N) : ℝ :=
  let kStar := omkdKStar v w s d p n
  v n kStar - w n kStar * ∑ t ∈ slotInterval (s n kStar) (d n kStar), p kStar t

/-- Definitional unfolding of `omkdMargin`. -/
lemma omkdMargin_def {N : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (p : K → ℤ → ℝ) (n : Fin N) :
    omkdMargin v w s d p n =
      let kStar := omkdKStar v w s d p n
      v n kStar - w n kStar * ∑ t ∈ slotInterval (s n kStar) (d n kStar), p kStar t :=
  rfl

/-- Single online step of the basic `OMKD` primal-dual algorithm upon arrival of request `n`. -/
noncomputable def omkdStep {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin : K → ℝ) (γ : K → ℝ) (st : OmkdState N K) (n : Fin N) : OmkdState N K :=
  let kStar := omkdKStar v w s d st.p n
  let margin := omkdMargin v w s d st.p n
  if 0 < margin then
    { x := fun n' k ↦ if n' = n then (if k = kStar then 1 else 0) else st.x n' k
      u := fun n' ↦ if n' = n then margin else st.u n'
      p := fun k t ↦
        if k = kStar ∧ t ∈ slotInterval (s n kStar) (d n kStar) then
          omkdMu C w γ n kStar * st.p kStar t + omkdBeta θmin C w γ n kStar
        else st.p k t }
  else st

/-- Definitional unfolding of `omkdStep`. -/
lemma omkdStep_def {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin : K → ℝ) (γ : K → ℝ) (st : OmkdState N K) (n : Fin N) :
    omkdStep C v w s d θmin γ st n =
      let kStar := omkdKStar v w s d st.p n
      let margin := omkdMargin v w s d st.p n
      if 0 < margin then
        { x := fun n' k ↦ if n' = n then (if k = kStar then 1 else 0) else st.x n' k
          u := fun n' ↦ if n' = n then margin else st.u n'
          p := fun k t ↦
            if k = kStar ∧ t ∈ slotInterval (s n kStar) (d n kStar) then
              omkdMu C w γ n kStar * st.p kStar t + omkdBeta θmin C w γ n kStar
            else st.p k t }
      else st :=
  rfl

/-- State after processing the first `m` requests `0, ..., min m N - 1`. -/
noncomputable def omkdRun {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin : K → ℝ) (γ : K → ℝ) : ℕ → OmkdState N K
  | 0 => omkdInit N K
  | m + 1 =>
    let st := omkdRun C v w s d θmin γ m
    if h : m < N then omkdStep C v w s d θmin γ st ⟨m, h⟩ else st

/-- Definitional unfolding of `omkdRun` at `0`. -/
lemma omkdRun_zero {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin : K → ℝ) (γ : K → ℝ) :
    omkdRun C v w s d θmin γ 0 = omkdInit N K :=
  rfl

/-- Definitional unfolding of `omkdRun` at `m + 1`. -/
lemma omkdRun_succ {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin : K → ℝ) (γ : K → ℝ) (m : ℕ) :
    omkdRun C v w s d θmin γ (m + 1) =
      let st := omkdRun C v w s d θmin γ m
      if h : m < N then omkdStep C v w s d θmin γ st ⟨m, h⟩ else st :=
  rfl

/-- Final primal assignment `x` produced by Algorithm 1. -/
noncomputable def alg1Primal {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : Fin N → K → ℝ :=
  (omkdRun C v w s d θmin (omkdGamma θmin θmax dmin dmax) N).x

/-- Definitional unfolding of `alg1Primal`. -/
lemma alg1Primal_def {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) :
    alg1Primal C v w s d θmin θmax dmin dmax =
      (omkdRun C v w s d θmin (omkdGamma θmin θmax dmin dmax) N).x :=
  rfl

/-- Final dual request utility vector `u` produced by Algorithm 1. -/
noncomputable def alg1DualU {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : Fin N → ℝ :=
  (omkdRun C v w s d θmin (omkdGamma θmin θmax dmin dmax) N).u

/-- Definitional unfolding of `alg1DualU`. -/
lemma alg1DualU_def {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) :
    alg1DualU C v w s d θmin θmax dmin dmax =
      (omkdRun C v w s d θmin (omkdGamma θmin θmax dmin dmax) N).u :=
  rfl

/-- Final dual time-slot price vector `p` produced by Algorithm 1. -/
noncomputable def alg1DualP {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) : K → ℤ → ℝ :=
  (omkdRun C v w s d θmin (omkdGamma θmin θmax dmin dmax) N).p

/-- Definitional unfolding of `alg1DualP`. -/
lemma alg1DualP_def {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ) :
    alg1DualP C v w s d θmin θmax dmin dmax =
      (omkdRun C v w s d θmin (omkdGamma θmin θmax dmin dmax) N).p :=
  rfl

/-! ### Run Invariants, Dual Feasibility, and Step Objective Analysis -/

private lemma one_le_omkdGamma {K : Type*}
    (θmin θmax dmin dmax : K → ℝ)
    (hθmin : ∀ k, 0 < θmin k) (hθle : ∀ k, θmin k ≤ θmax k)
    (hdmin : ∀ k, 0 < dmin k) (hdle : ∀ k, dmin k ≤ dmax k) (k : K) :
    1 ≤ omkdGamma θmin θmax dmin dmax k := by
  rw [omkdGamma_def]
  have hθ1 : 1 ≤ θmax k / θmin k := (one_le_div (hθmin k)).mpr (hθle k)
  have hd1 : 1 ≤ dmax k / dmin k := (one_le_div (hdmin k)).mpr (hdle k)
  have harg : (4 : ℝ) ≤ 2 + 4 * (θmax k / θmin k) * (dmax k / dmin k) := by nlinarith
  have hexp1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have hlog4 : (1 : ℝ) ≤ 2 * Real.log 2 := by
    have h1 : (1 : ℝ) ≤ Real.log (2 ^ 2 : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by norm_num; exact hexp1)
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlog_le : Real.log 2 ≤ Real.log (2 + 4 * (θmax k / θmin k) * (dmax k / dmin k)) :=
    Real.log_le_log (by norm_num) (by linarith)
  linarith

private lemma omkdUtilization_update_eq {N : ℕ} {K : Type*} [DecidableEq K]
    (w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (x : Fin N → K → ℝ) (n₀ : Fin N) (kStar : K) (k : K) (t : ℤ)
    (hx0 : ∀ k', x n₀ k' = 0) :
    omkdUtilization w s d
        (fun n' k' ↦ if n' = n₀ then (if k' = kStar then 1 else 0) else x n' k') k t =
      if k = kStar ∧ t ∈ slotInterval (s n₀ kStar) (d n₀ kStar) then
        omkdUtilization w s d x k t + w n₀ kStar
      else omkdUtilization w s d x k t := by
  classical
  simp only [omkdUtilization_def]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n₀),
    ← Finset.add_sum_erase Finset.univ (fun n ↦ if t ∈ slotInterval (s n k) (d n k)
      then w n k * x n k else 0) (Finset.mem_univ n₀)]
  have hrest :
      (∑ n ∈ Finset.univ.erase n₀,
        if t ∈ slotInterval (s n k) (d n k) then
          w n k * (if n = n₀ then (if k = kStar then 1 else 0) else x n k)
        else 0) =
      ∑ n ∈ Finset.univ.erase n₀,
        if t ∈ slotInterval (s n k) (d n k) then w n k * x n k else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp [Finset.ne_of_mem_erase hn]
  rw [hrest]
  simp only [↓reduceIte, hx0 k, mul_zero, ite_self, zero_add]
  by_cases hk : k = kStar
  · subst hk
    by_cases ht : t ∈ slotInterval (s n₀ k) (d n₀ k)
    · simp [ht, add_comm]
    · simp [ht]
  · simp [hk]

private lemma omkdStep_x {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin γ : K → ℝ) (st : OmkdState N K) (n n' : Fin N) (k : K) :
    (omkdStep C v w s d θmin γ st n).x n' k =
      if 0 < omkdMargin v w s d st.p n then
        (if n' = n then (if k = omkdKStar v w s d st.p n then 1 else 0) else st.x n' k)
      else st.x n' k := by
  rw [omkdStep_def]
  split_ifs <;> simp [*]

private lemma omkdStep_u {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin γ : K → ℝ) (st : OmkdState N K) (n n' : Fin N) :
    (omkdStep C v w s d θmin γ st n).u n' =
      if 0 < omkdMargin v w s d st.p n then
        (if n' = n then omkdMargin v w s d st.p n else st.u n')
      else st.u n' := by
  rw [omkdStep_def]
  split_ifs <;> simp [*]

private lemma omkdStep_p {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin γ : K → ℝ) (st : OmkdState N K) (n : Fin N) (k : K) (t : ℤ) :
    (omkdStep C v w s d θmin γ st n).p k t =
      if 0 < omkdMargin v w s d st.p n then
        (if k = omkdKStar v w s d st.p n ∧
            t ∈ slotInterval (s n (omkdKStar v w s d st.p n))
              (d n (omkdKStar v w s d st.p n)) then
          omkdMu C w γ n (omkdKStar v w s d st.p n) *
            st.p (omkdKStar v w s d st.p n) t +
            omkdBeta θmin C w γ n (omkdKStar v w s d st.p n)
        else st.p k t)
      else st.p k t := by
  by_cases hm : 0 < omkdMargin v w s d st.p n <;> simp only [omkdStep_def, hm, ↓reduceIte]

private lemma omkdStep_p_mono {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin γ : K → ℝ) (st : OmkdState N K) (n : Fin N)
    (hC : ∀ k, 0 < C k) (hw : ∀ n' k, 0 ≤ w n' k) (hγ : ∀ k, 0 ≤ γ k)
    (hθmin : ∀ k, 0 ≤ θmin k) (hp : ∀ k t, 0 ≤ st.p k t) :
    ∀ k t, st.p k t ≤ (omkdStep C v w s d θmin γ st n).p k t := by
  intro k t
  rw [omkdStep_p]
  by_cases hm : 0 < omkdMargin v w s d st.p n
  · simp only [hm, ↓reduceIte]
    by_cases hk : k = omkdKStar v w s d st.p n ∧
        t ∈ slotInterval (s n (omkdKStar v w s d st.p n))
          (d n (omkdKStar v w s d st.p n))
    · simp only [hk]
      rcases hk with ⟨rfl, _⟩
      rw [omkdMu_def, omkdBeta_def]
      exact le_exp_update (hp _ t) (hw n _) (hγ _) (hC _) (hθmin _)
    · simp only [hk, ↓reduceIte, le_rfl]
  · simp only [hm, ↓reduceIte, le_rfl]

private lemma omkdRun_invariants {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin γ : K → ℝ)
    (hC : ∀ k, 0 < C k) (hw : ∀ n k, 0 ≤ w n k) (hγ : ∀ k, 0 ≤ γ k)
    (hθmin : ∀ k, 0 ≤ θmin k) (m : ℕ) :
    let st := omkdRun C v w s d θmin γ m
    (∀ n k, st.x n k = 0 ∨ st.x n k = 1) ∧
    (∀ n, ∑ k : K, st.x n k ≤ 1) ∧
    (∀ n : Fin N, m ≤ (n : ℕ) → (∀ k, st.x n k = 0) ∧ st.u n = 0) ∧
    (∀ n : Fin N, (n : ℕ) < m → 0 ≤ st.u n ∧
      ∀ k, v n k ≤ st.u n + w n k * ∑ t ∈ slotInterval (s n k) (d n k), st.p k t) ∧
    (∀ k t, 0 ≤ st.p k t) ∧
    (∀ k t, st.p k t = θmin k * (Real.exp (γ k * omkdUtilization w s d st.x k t / C k) - 1)) := by
  induction m with
  | zero =>
    rw [omkdRun_zero, omkdInit_def]
    refine ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ by simp, fun _ _ ↦ ⟨fun _ ↦ rfl, rfl⟩,
      fun n hn ↦ absurd hn (Nat.not_lt_zero _), fun _ _ ↦ le_rfl, fun k t ↦ ?_⟩
    simp [omkdUtilization_def]
  | succ m ih =>
    rcases ih with ⟨ih_bin, ih_row, ih_ge, ih_lt, ih_p, ih_inv⟩
    rw [omkdRun_succ]
    dsimp only
    split_ifs with hm
    · set st := omkdRun C v w s d θmin γ m
      set n₀ : Fin N := ⟨m, hm⟩
      set kStar := omkdKStar v w s d st.p n₀
      set margin := omkdMargin v w s d st.p n₀
      set st' := omkdStep C v w s d θmin γ st n₀
      have hpmono : ∀ k t, st.p k t ≤ st'.p k t :=
        omkdStep_p_mono C v w s d θmin γ st n₀ hC hw hγ hθmin ih_p
      have hp_next : ∀ k t, 0 ≤ st'.p k t :=
        fun k t ↦ (ih_p k t).trans (hpmono k t)
      have hlt_next : ∀ n : Fin N, (n : ℕ) < m + 1 →
          0 ≤ st'.u n ∧
          ∀ k, v n k ≤ st'.u n + w n k * ∑ t ∈ slotInterval (s n k) (d n k), st'.p k t := by
        intro n hn
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hnlt | hneq
        · have hn_ne : n ≠ n₀ := Fin.ne_of_val_ne hnlt.ne
          have hu_eq : st'.u n = st.u n := by
            simp only [st', omkdStep_u]
            split_ifs <;> rfl
          rw [hu_eq]
          refine ⟨(ih_lt n hnlt).1, fun k ↦ ?_⟩
          have hsum_le :
              ∑ t ∈ slotInterval (s n k) (d n k), st.p k t ≤
              ∑ t ∈ slotInterval (s n k) (d n k), st'.p k t :=
            Finset.sum_le_sum fun t _ ↦ hpmono k t
          nlinarith [(ih_lt n hnlt).2 k, hw n k]
        · have hn_eq : n = n₀ := Fin.ext hneq
          subst hn_eq
          have hmargin_ge : ∀ k,
              v n₀ k - w n₀ k * ∑ t ∈ slotInterval (s n₀ k) (d n₀ k), st.p k t ≤ margin :=
            fun k ↦ le_argmaxFinset
              (fun k' ↦ v n₀ k' - w n₀ k' * ∑ t ∈ slotInterval (s n₀ k') (d n₀ k'), st.p k' t) k
          by_cases hpos : 0 < omkdMargin v w s d st.p n₀
          · have hu_eq : st'.u n₀ = margin := by
              simp only [st', omkdStep_u, hpos, ↓reduceIte]
              rfl
            refine ⟨hu_eq ▸ hpos.le, fun k ↦ ?_⟩
            have hsum_le :
                ∑ t ∈ slotInterval (s n₀ k) (d n₀ k), st.p k t ≤
                ∑ t ∈ slotInterval (s n₀ k) (d n₀ k), st'.p k t :=
              Finset.sum_le_sum fun t _ ↦ hpmono k t
            have hk_le := hmargin_ge k
            rw [hu_eq]
            nlinarith [hw n₀ k]
          · have hu_eq : st'.u n₀ = st.u n₀ := by
              simp only [st', omkdStep_u, hpos, ↓reduceIte]
            have hu0 : st.u n₀ = 0 := (ih_ge n₀ le_rfl).2
            rw [hu_eq, hu0]
            refine ⟨le_rfl, fun k ↦ ?_⟩
            have hsum_le :
                ∑ t ∈ slotInterval (s n₀ k) (d n₀ k), st.p k t ≤
                ∑ t ∈ slotInterval (s n₀ k) (d n₀ k), st'.p k t :=
              Finset.sum_le_sum fun t _ ↦ hpmono k t
            have hk_le := hmargin_ge k
            nlinarith [hw n₀ k]
      by_cases hpos : 0 < omkdMargin v w s d st.p n₀
      · have hx_eq : ∀ n k, st'.x n k =
            if n = n₀ then (if k = omkdKStar v w s d st.p n₀ then 1 else 0) else st.x n k :=
          fun n k ↦ by simp only [st', omkdStep_x, hpos, ↓reduceIte]
        have hu_eq : ∀ n, st'.u n =
            if n = n₀ then omkdMargin v w s d st.p n₀ else st.u n :=
          fun n ↦ by simp only [st', omkdStep_u, hpos, ↓reduceIte]
        have hbin_next : ∀ n k, st'.x n k = 0 ∨ st'.x n k = 1 := by
          intro n k
          rw [hx_eq]
          split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact ih_bin n k
        have hrow_next : ∀ n, ∑ k : K, st'.x n k ≤ 1 := by
          intro n
          simp_rw [hx_eq]
          by_cases hn : n = n₀
          · subst hn
            simp [Finset.sum_ite_eq']
          · simp [hn, ih_row n]
        have hge_next : ∀ n : Fin N, m + 1 ≤ (n : ℕ) → (∀ k, st'.x n k = 0) ∧ st'.u n = 0 := by
          intro n hn
          have hn_ne : n ≠ n₀ := by
            intro h
            apply_fun Fin.val at h
            simp only [n₀] at h
            omega
          have hle : m ≤ (n : ℕ) := Nat.le_of_succ_le hn
          refine ⟨fun k ↦ ?_, ?_⟩
          · rw [hx_eq]
            simp [hn_ne, (ih_ge n hle).1 k]
          · rw [hu_eq]
            simp [hn_ne, (ih_ge n hle).2]
        have hinv_next : ∀ k t,
            st'.p k t = θmin k * (Real.exp (γ k * omkdUtilization w s d st'.x k t / C k) - 1) := by
          intro k t
          have hp_eq : st'.p k t =
              if k = omkdKStar v w s d st.p n₀ ∧
                  t ∈ slotInterval (s n₀ (omkdKStar v w s d st.p n₀))
                    (d n₀ (omkdKStar v w s d st.p n₀)) then
                omkdMu C w γ n₀ (omkdKStar v w s d st.p n₀) *
                  st.p (omkdKStar v w s d st.p n₀) t +
                  omkdBeta θmin C w γ n₀ (omkdKStar v w s d st.p n₀)
              else st.p k t := by
            simp only [st', omkdStep_p, hpos, ↓reduceIte]
          have hx_fun : st'.x =
              fun n' k' ↦ if n' = n₀ then (if k' = omkdKStar v w s d st.p n₀ then 1 else 0)
                else st.x n' k' :=
            funext fun n' ↦ funext fun k' ↦ hx_eq n' k'
          rw [hp_eq, hx_fun, omkdUtilization_update_eq w s d st.x n₀
            (omkdKStar v w s d st.p n₀) k t (ih_ge n₀ le_rfl).1]
          split_ifs with hk
          · rcases hk with ⟨rfl, _⟩
            simp only [omkdMu_def, omkdBeta_def]
            have hprev := ih_inv (omkdKStar v w s d st.p n₀) t
            dsimp only [st] at hprev ⊢
            rw [hprev, exp_update_invariant]
            exact (hC _).ne'
          · exact ih_inv k t
        exact ⟨hbin_next, hrow_next, hge_next, hlt_next, hp_next, hinv_next⟩
      · have hst' : st' = st := by
          simp only [st', omkdStep_def, hpos, ↓reduceIte]
        rw [hst'] at hlt_next ⊢
        exact ⟨ih_bin, ih_row, fun n hn ↦ ih_ge n (Nat.le_of_succ_le hn), hlt_next, ih_p, ih_inv⟩
    · refine ⟨ih_bin, ih_row, fun n hn ↦ ih_ge n (Nat.le_of_succ_le hn), fun n hn ↦ ?_,
        ih_p, ih_inv⟩
      have hnlt : (n : ℕ) < m := by omega
      exact ih_lt n hnlt

private lemma omkdRun_x_eq_of_lt {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin γ : K → ℝ) (n : Fin N) (k : K) (m : ℕ) (hnm : (n : ℕ) < m) :
    (omkdRun C v w s d θmin γ m).x n k =
      (omkdRun C v w s d θmin γ ((n : ℕ) + 1)).x n k := by
  induction m with
  | zero => exact absurd hnm (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hnm with hlt | heq
    · rw [omkdRun_succ]
      dsimp only
      split_ifs with hm
      · have hn_ne : n ≠ ⟨m, hm⟩ := Fin.ne_of_val_ne hlt.ne
        have hstep :
            (omkdStep C v w s d θmin γ (omkdRun C v w s d θmin γ m) ⟨m, hm⟩).x n k =
              (omkdRun C v w s d θmin γ m).x n k := by
          rw [omkdStep_x]
          split_ifs <;> rfl
        rw [hstep, ih hlt]
      · exact ih hlt
    · rw [← heq]

private lemma omkdRun_x_eq_one_iff {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin γ : K → ℝ)
    (hC : ∀ k, 0 < C k) (hw : ∀ n k, 0 ≤ w n k) (hγ : ∀ k, 0 ≤ γ k)
    (hθmin : ∀ k, 0 ≤ θmin k) (n : Fin N) (k : K) :
    (omkdRun C v w s d θmin γ N).x n k = 1 ↔
      0 < omkdMargin v w s d (omkdRun C v w s d θmin γ n).p n ∧
      omkdKStar v w s d (omkdRun C v w s d θmin γ n).p n = k := by
  rw [omkdRun_x_eq_of_lt C v w s d θmin γ n k N n.isLt, omkdRun_succ]
  dsimp only
  have hx0 : (omkdRun C v w s d θmin γ n).x n k = 0 :=
    (omkdRun_invariants C v w s d θmin γ hC hw hγ hθmin n).2.2.1 n le_rfl |>.1 k
  split_ifs with hlt
  · have hfin : (⟨↑n, hlt⟩ : Fin N) = n := Fin.eta n hlt
    rw [hfin, omkdStep_x]
    split_ifs with hm hk
    · simp [hm, hk]
    · simp [hm, Ne.symm hk]
    · simp [hm, hx0]
  · exact absurd n.isLt hlt

/-- Dual feasibility and exact exponential price-utilization invariant for Algorithm 1. -/
theorem alg1_dual_feasible_and_price
    {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (T : Finset ℤ) (C : K → ℝ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax : K → ℝ)
    (hC : ∀ k, 0 < C k) (hw : ∀ n k, 0 ≤ w n k)
    (hθmin : ∀ k, 0 < θmin k) (hθle : ∀ k, θmin k ≤ θmax k)
    (hdmin : ∀ k, 0 < dmin k) (hdle : ∀ k, dmin k ≤ dmax k) :
    IsOmkdDualFeasible T v w s d
      (alg1DualU C v w s d θmin θmax dmin dmax)
      (alg1DualP C v w s d θmin θmax dmin dmax) ∧
    ∀ k t,
      alg1DualP C v w s d θmin θmax dmin dmax k t =
        θmin k * (Real.exp (omkdGamma θmin θmax dmin dmax k *
          omkdUtilization w s d (alg1Primal C v w s d θmin θmax dmin dmax) k t / C k) - 1) := by
  set γ := omkdGamma θmin θmax dmin dmax
  have hγ : ∀ k, 0 ≤ γ k :=
    fun k ↦ le_trans zero_le_one (one_le_omkdGamma θmin θmax dmin dmax hθmin hθle hdmin hdle k)
  have hinv := omkdRun_invariants C v w s d θmin γ hC hw hγ (fun k ↦ (hθmin k).le) N
  rcases hinv with ⟨_, _, _, hlt, hp, hexp⟩
  rw [alg1DualU_def, alg1DualP_def, alg1Primal_def, isOmkdDualFeasible_iff]
  refine ⟨⟨fun n ↦ (hlt n n.isLt).1, fun k t _ ↦ hp k t, fun n k ↦ (hlt n n.isLt).2 k⟩, hexp⟩

/-- Per-step primal and dual objective change for Algorithm 1. -/
theorem alg1_step_objective_change
    {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (T : Finset ℤ) (C : K → ℝ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax ε : K → ℝ) (n : Fin N)
    (hC : ∀ k, 0 < C k) (hw : ∀ n' k, 0 ≤ w n' k)
    (hA1 : ∀ n' k, θmin k * w n' k * (d n' k : ℝ) ≤ v n' k ∧
      v n' k ≤ θmax k * w n' k * (d n' k : ℝ))
    (hθmin : ∀ k, 0 < θmin k) (hθle : ∀ k, θmin k ≤ θmax k)
    (hdmin : ∀ k, 0 < dmin k) (hdle : ∀ k, dmin k ≤ dmax k)
    (hwε : ∀ n' k, w n' k ≤ ε k) :
    let γ := omkdGamma θmin θmax dmin dmax
    let st := omkdRun C v w s d θmin γ n
    let st' := omkdStep C v w s d θmin γ st n
    let kStar := omkdKStar v w s d st.p n
    let margin := omkdMargin v w s d st.p n
    (margin ≤ 0 →
      omkdPrimalObj v st'.x - omkdPrimalObj v st.x = 0 ∧
      omkdDualObj T C st'.u st'.p - omkdDualObj T C st.u st.p = 0) ∧
    (0 < margin → ε kStar ≤ C kStar * Real.log 2 / γ kStar →
      omkdDualObj T C st'.u st'.p - omkdDualObj T C st.u st.p ≤
        (2 * γ kStar / Real.log 2) * (omkdPrimalObj v st'.x - omkdPrimalObj v st.x)) := by
  intro γ st st' kStar margin
  have hγ1 : ∀ k, 1 ≤ γ k := one_le_omkdGamma θmin θmax dmin dmax hθmin hθle hdmin hdle
  have hγ0 : ∀ k, 0 ≤ γ k := fun k ↦ le_trans zero_le_one (hγ1 k)
  have hinv := omkdRun_invariants C v w s d θmin γ hC hw hγ0 (fun k ↦ (hθmin k).le) n
  have hx0 : ∀ k, st.x n k = 0 := (hinv.2.2.1 n le_rfl).1
  have hu0 : st.u n = 0 := (hinv.2.2.1 n le_rfl).2
  have hp0 : ∀ k t, 0 ≤ st.p k t := hinv.2.2.2.2.1
  refine ⟨fun hle ↦ ?_, fun hpos hε ↦ ?_⟩
  · have hst' : st' = st := by
      simp only [st', omkdStep_def]
      have hnot : ¬ 0 < omkdMargin v w s d st.p n := not_lt.mpr hle
      simp only [hnot, ↓reduceIte]
    rw [hst', sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  · have hx_fun : st'.x =
        fun n' k ↦ if n' = n then (if k = kStar then 1 else 0) else st.x n' k := by
      ext n' k
      simp only [st', omkdStep_x]
      have hpos' : 0 < omkdMargin v w s d st.p n := hpos
      simp only [hpos', ↓reduceIte, kStar]
    have hu_fun : st'.u = fun n' ↦ if n' = n then margin else st.u n' := by
      ext n'
      simp only [st', omkdStep_u]
      have hpos' : 0 < omkdMargin v w s d st.p n := hpos
      simp only [hpos', ↓reduceIte, margin]
    have hp_fun : st'.p = fun k t ↦
        if k = kStar ∧ t ∈ slotInterval (s n kStar) (d n kStar) then
          omkdMu C w γ n kStar * st.p kStar t + omkdBeta θmin C w γ n kStar
        else st.p k t := by
      ext k t
      simp only [st', omkdStep_p]
      have hpos' : 0 < omkdMargin v w s d st.p n := hpos
      simp only [hpos', ↓reduceIte, kStar]
    have hΔP : omkdPrimalObj v st'.x - omkdPrimalObj v st.x = v n kStar := by
      rw [omkdPrimalObj_def, omkdPrimalObj_def, hx_fun]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
        ← Finset.add_sum_erase Finset.univ (fun n' ↦ ∑ k : K, v n' k * st.x n' k)
          (Finset.mem_univ n)]
      have hrest :
          (∑ n' ∈ Finset.univ.erase n,
            ∑ k : K, v n' k * (if n' = n then (if k = kStar then 1 else 0) else st.x n' k)) =
          ∑ n' ∈ Finset.univ.erase n, ∑ k : K, v n' k * st.x n' k := by
        refine Finset.sum_congr rfl fun n' hn' ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Finset.ne_of_mem_erase hn']
      rw [hrest]
      simp [hx0, Finset.sum_ite_eq']
    set S : ℝ := ∑ t ∈ slotInterval (s n kStar) (d n kStar), st.p kStar t
    set μ : ℝ := omkdMu C w γ n kStar
    set β : ℝ := omkdBeta θmin C w γ n kStar
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun t _ ↦ hp0 kStar t
    have hμ1 : 1 ≤ μ := Real.one_le_exp (div_nonneg (mul_nonneg (hw n kStar) (hγ0 kStar))
      (hC kStar).le)
    have hβ0 : 0 ≤ β := mul_nonneg (hθmin kStar).le (sub_nonneg.mpr hμ1)
    have hΔD : omkdDualObj T C st'.u st'.p - omkdDualObj T C st.u st.p ≤
        v n kStar + (C kStar * (μ - 1) - w n kStar) * S +
          C kStar * β * (d n kStar : ℝ) := by
      rw [omkdDualObj_def, omkdDualObj_def, hu_fun, hp_fun]
      have hu_diff :
          (∑ n' : Fin N, if n' = n then margin else st.u n') - (∑ n' : Fin N, st.u n') =
            v n kStar - w n kStar * S := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
          ← Finset.add_sum_erase Finset.univ st.u (Finset.mem_univ n)]
        have hrest : (∑ n' ∈ Finset.univ.erase n, if n' = n then margin else st.u n') =
            ∑ n' ∈ Finset.univ.erase n, st.u n' :=
          Finset.sum_congr rfl fun n' hn' ↦ by simp [Finset.ne_of_mem_erase hn']
        rw [hrest, hu0]
        simp [margin, omkdMargin_def, kStar, S]
      set Islot := slotInterval (s n kStar) (d n kStar)
      have hp_diff :
          (∑ k : K, ∑ t ∈ T, C k *
            (if k = kStar ∧ t ∈ Islot then μ * st.p kStar t + β else st.p k t)) -
          (∑ k : K, ∑ t ∈ T, C k * st.p k t) ≤
            C kStar * (μ - 1) * S + C kStar * β * (d n kStar : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kStar),
          ← Finset.add_sum_erase Finset.univ (fun k ↦ ∑ t ∈ T, C k * st.p k t)
            (Finset.mem_univ kStar)]
        have hrest :
            (∑ k ∈ Finset.univ.erase kStar, ∑ t ∈ T, C k *
              (if k = kStar ∧ t ∈ Islot then μ * st.p kStar t + β else st.p k t)) =
            ∑ k ∈ Finset.univ.erase kStar, ∑ t ∈ T, C k * st.p k t :=
          Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun t _ ↦ by
            simp [Finset.ne_of_mem_erase hk]
        rw [hrest]
        have hsub_le :
            (∑ t ∈ T, C kStar *
              (if kStar = kStar ∧ t ∈ Islot then μ * st.p kStar t + β else st.p kStar t)) -
            (∑ t ∈ T, C kStar * st.p kStar t) ≤
            ∑ t ∈ Islot, C kStar * ((μ - 1) * st.p kStar t + β) := by
          rw [← Finset.sum_sub_distrib]
          have hite :
              (∑ t ∈ T, (C kStar *
                (if kStar = kStar ∧ t ∈ Islot then μ * st.p kStar t + β else st.p kStar t) -
                C kStar * st.p kStar t)) =
              ∑ t ∈ T, if t ∈ Islot then C kStar * ((μ - 1) * st.p kStar t + β) else 0 := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases ht : t ∈ Islot <;> simp [ht]
            ring
          rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun t _ _ ↦ ?_
          exact mul_nonneg (hC kStar).le (add_nonneg (mul_nonneg (sub_nonneg.mpr hμ1)
            (hp0 kStar t)) hβ0)
        have hcalc : (∑ t ∈ Islot, C kStar * ((μ - 1) * st.p kStar t + β)) =
            C kStar * (μ - 1) * S + C kStar * β * (d n kStar : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Islot, card_slotInterval, nsmul_eq_mul]
          simp only [S]
          ring
        linarith
      linarith
    rw [hΔP]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rcases eq_or_lt_of_le (hw n kStar) with hw0 | hwpos
    · have hμ_eq1 : μ = 1 := by simp [μ, omkdMu_def, ← hw0]
      have hβ_eq0 : β = 0 := by simp [β, omkdBeta_def, omkdMu_def, ← hw0]
      have hv_pos : 0 < v n kStar := by
        have hm' : v n kStar - w n kStar * S = margin := rfl
        rw [← hw0, zero_mul, sub_zero] at hm'
        rwa [hm']
      have hratio_ge1 : 1 ≤ 2 * γ kStar / Real.log 2 := by
        rw [one_le_div hlog2]
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        linarith [hγ1 kStar]
      have hle_v : v n kStar + (C kStar * (μ - 1) - w n kStar) * S +
          C kStar * β * (d n kStar : ℝ) = v n kStar := by
        rw [hμ_eq1, hβ_eq0, ← hw0]
        ring
      have hmul := le_mul_of_one_le_left hv_pos.le hratio_ge1
      linarith
    · have hwS : w n kStar * S ≤ v n kStar := by
        have hm' : v n kStar - w n kStar * S = margin := rfl
        linarith
      have hCμw : 0 ≤ C kStar * (μ - 1) - w n kStar := by
        have h1 := one_add_div_le_exp_mul (hw n kStar) (hγ1 kStar) (hC kStar)
        have h2 : w n kStar / C kStar ≤ μ - 1 := by
          simp only [μ, omkdMu_def]
          linarith
        have h3 := (div_le_iff₀ (hC kStar)).mp h2
        linarith
      have hwd : w n kStar * (θmin kStar * (d n kStar : ℝ)) ≤ v n kStar := by
        have h := (hA1 n kStar).1
        linarith
      have hwΔD : w n kStar * (omkdDualObj T C st'.u st'.p - omkdDualObj T C st.u st.p) ≤
          2 * C kStar * (μ - 1) * v n kStar := by
        have hmul1 :
            w n kStar * (omkdDualObj T C st'.u st'.p - omkdDualObj T C st.u st.p) ≤
            w n kStar * (v n kStar + (C kStar * (μ - 1) - w n kStar) * S +
              C kStar * β * (d n kStar : ℝ)) :=
          mul_le_mul_of_nonneg_left hΔD hwpos.le
        have hterm1 : (C kStar * (μ - 1) - w n kStar) * (w n kStar * S) ≤
            (C kStar * (μ - 1) - w n kStar) * v n kStar :=
          mul_le_mul_of_nonneg_left hwS hCμw
        have hterm2 : C kStar * (μ - 1) * (w n kStar * (θmin kStar * (d n kStar : ℝ))) ≤
            C kStar * (μ - 1) * v n kStar :=
          mul_le_mul_of_nonneg_left hwd (mul_nonneg (hC kStar).le (sub_nonneg.mpr hμ1))
        have hexpand :
            w n kStar * (v n kStar + (C kStar * (μ - 1) - w n kStar) * S +
              C kStar * β * (d n kStar : ℝ)) =
            w n kStar * v n kStar + (C kStar * (μ - 1) - w n kStar) * (w n kStar * S) +
              C kStar * (μ - 1) * (w n kStar * (θmin kStar * (d n kStar : ℝ))) := by
          simp only [β, omkdBeta_def]
          ring
        linarith
      have hμ_bound : μ - 1 ≤ w n kStar * γ kStar / (C kStar * Real.log 2) := by
        simp only [μ, omkdMu_def]
        refine exp_div_sub_one_le hwpos.le (hγ0 kStar) (hC kStar) ?_
        have hγpos : 0 < γ kStar := lt_of_lt_of_le zero_lt_one (hγ1 kStar)
        have hε' : ε kStar * γ kStar ≤ C kStar * Real.log 2 := (le_div_iff₀ hγpos).mp hε
        exact (mul_le_mul_of_nonneg_right (hwε n kStar) (hγ0 kStar)).trans hε'
      have hv_nonneg : 0 ≤ v n kStar := by
        have hm' : v n kStar - w n kStar * S = margin := rfl
        have h0 : 0 ≤ w n kStar * S := mul_nonneg hwpos.le hS0
        linarith
      have hfinal : 2 * C kStar * (μ - 1) * v n kStar ≤
          w n kStar * ((2 * γ kStar / Real.log 2) * v n kStar) := by
        have hmul2 : 2 * C kStar * (μ - 1) * v n kStar ≤
            2 * C kStar * (w n kStar * γ kStar / (C kStar * Real.log 2)) * v n kStar := by
          have h2C : 0 ≤ 2 * C kStar := by linarith [hC kStar]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hμ_bound h2C) hv_nonneg
        have heq : 2 * C kStar * (w n kStar * γ kStar / (C kStar * Real.log 2)) * v n kStar =
            w n kStar * ((2 * γ kStar / Real.log 2) * v n kStar) := by
          have hCne : C kStar ≠ 0 := (hC kStar).ne'
          field_simp
        linarith
      exact le_of_mul_le_mul_left (hwΔD.trans hfinal) hwpos

private lemma alg1_utilization_le
    {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (C : K → ℝ) (v w : Fin N → K → ℝ) (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax ε : K → ℝ)
    (hC : ∀ k, 0 < C k) (hw : ∀ n k, 0 ≤ w n k)
    (hA1 : ∀ n k, θmin k * w n k * (d n k : ℝ) ≤ v n k ∧
      v n k ≤ θmax k * w n k * (d n k : ℝ))
    (hA2 : ∀ n k, dmin k ≤ (d n k : ℝ) ∧ (d n k : ℝ) ≤ dmax k)
    (hA3 : ∀ n k, w n k ≤ ε k ∧ ε k ≤ C k)
    (hθmin : ∀ k, 0 < θmin k) (hθle : ∀ k, θmin k ≤ θmax k)
    (hdmin : ∀ k, 0 < dmin k) (hdle : ∀ k, dmin k ≤ dmax k)
    (hε : ∀ k, ε k ≤ C k * Real.log 2 / omkdGamma θmin θmax dmin dmax k)
    (k : K) (t₀ : ℤ) :
    omkdUtilization w s d (alg1Primal C v w s d θmin θmax dmin dmax) k t₀ ≤ C k := by
  by_contra hlt
  rw [not_le] at hlt
  set γ := omkdGamma θmin θmax dmin dmax
  set x := alg1Primal C v w s d θmin θmax dmin dmax
  have hγ1 : ∀ k', 1 ≤ γ k' := one_le_omkdGamma θmin θmax dmin dmax hθmin hθle hdmin hdle
  have hγ0 : ∀ k', 0 ≤ γ k' := fun k' ↦ le_trans zero_le_one (hγ1 k')
  have hinvN := omkdRun_invariants C v w s d θmin γ hC hw hγ0 (fun k' ↦ (hθmin k').le) N
  have hx_bin : ∀ n k', x n k' = 0 ∨ x n k' = 1 := hinvN.1
  let I : Finset (Fin N) :=
    Finset.univ.filter fun n ↦ x n k = 1 ∧ t₀ ∈ slotInterval (s n k) (d n k)
  have hutil_eq : omkdUtilization w s d x k t₀ = ∑ n ∈ I, w n k := by
    rw [omkdUtilization_def]
    have hite :
        (∑ n : Fin N, if t₀ ∈ slotInterval (s n k) (d n k) then w n k * x n k else 0) =
        ∑ n : Fin N, if n ∈ I then w n k else 0 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ht : t₀ ∈ slotInterval (s n k) (d n k)
      · rcases hx_bin n k with h0 | h1
        · simp [h0, ht]
        · simp [h1, ht]
      · simp [ht]
    rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hutil_eq] at hlt
  obtain ⟨J, T₀, hJI, _, ht₀, hJsum, hsub_T₀, hcard_T₀⟩ :=
    exists_half_overlap_finset_of_sum_gt I (fun n ↦ s n k) (fun n ↦ d n k) (fun n ↦ w n k)
      t₀ (C k) (dmin k) (hC k).le (fun n hn ↦ (Finset.mem_filter.mp hn).2.2)
      (fun n _ ↦ (hA2 n k).1) hlt
  let Jpos : Finset (Fin N) := J.filter fun n ↦ 0 < w n k
  have hJpos_sum : ∑ n ∈ Jpos, w n k = ∑ n ∈ J, w n k := by
    rw [← Finset.sum_filter_add_sum_filter_not J (fun n ↦ 0 < w n k) (fun n ↦ w n k)]
    have hzero : ∑ n ∈ J.filter (fun n ↦ ¬ 0 < w n k), w n k = 0 :=
      Finset.sum_eq_zero fun n hn ↦
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hn).2) (hw n k)
    rw [hzero, add_zero]
  have hJpos_ne : Jpos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hJpos_sum
    linarith [hC k]
  obtain ⟨n₀, hn₀_mem, hn₀_eq⟩ := Finset.exists_mem_eq_sup' hJpos_ne id
  have hn₀_w : 0 < w n₀ k := (Finset.mem_filter.mp hn₀_mem).2
  have hn₀_J : n₀ ∈ J := (Finset.mem_filter.mp hn₀_mem).1
  have hn₀_I : n₀ ∈ I := hJI hn₀_J
  have hn₀_x : x n₀ k = 1 := (Finset.mem_filter.mp hn₀_I).2.1
  obtain ⟨hmargin_pos, hkStar_eq⟩ :=
    (omkdRun_x_eq_one_iff C v w s d θmin γ hC hw hγ0 (fun k' ↦ (hθmin k').le) n₀ k).mp hn₀_x
  set st₀ := omkdRun C v w s d θmin γ n₀
  have hinv₀ := omkdRun_invariants C v w s d θmin γ hC hw hγ0 (fun k' ↦ (hθmin k').le) n₀
  have hz_gt : ∀ t ∈ T₀, C k / 2 - C k * Real.log 2 / γ k < omkdUtilization w s d st₀.x k t := by
    intro t ht
    have hsub_sum : ∑ n ∈ Jpos.erase n₀, w n k ≤ omkdUtilization w s d st₀.x k t := by
      have hite :
          ∑ n ∈ Jpos.erase n₀, w n k =
          ∑ n : Fin N, if n ∈ Jpos.erase n₀ then w n k else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hite, omkdUtilization_def]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      split_ifs with hn_mem ht_int
      · have hn_ne : n ≠ n₀ := Finset.ne_of_mem_erase hn_mem
        have hn_Jpos : n ∈ Jpos := Finset.mem_of_mem_erase hn_mem
        have hn_le : (n : ℕ) ≤ (n₀ : ℕ) :=
          (Finset.le_sup' (f := id) hn_Jpos).trans_eq hn₀_eq
        have hn_lt : (n : ℕ) < (n₀ : ℕ) := lt_of_le_of_ne hn_le (Fin.val_ne_of_ne hn_ne)
        have hn_J : n ∈ J := (Finset.mem_filter.mp hn_Jpos).1
        have hn_I : n ∈ I := hJI hn_J
        have hn_xN : x n k = 1 := (Finset.mem_filter.mp hn_I).2.1
        have hn_x₀ : st₀.x n k = 1 := by
          dsimp only [st₀]
          rw [omkdRun_x_eq_of_lt C v w s d θmin γ n k n₀ hn_lt,
            ← omkdRun_x_eq_of_lt C v w s d θmin γ n k N n.isLt]
          exact hn_xN
        rw [hn_x₀, mul_one]
      · exact absurd (hsub_T₀ n (Finset.mem_filter.mp (Finset.mem_of_mem_erase hn_mem)).1 t ht)
          ht_int
      · rcases hinv₀.1 n k with h0 | h1
        · rw [h0, mul_zero]
        · rw [h1, mul_one]
          exact hw n k
      · exact le_rfl
    have herase_eq : ∑ n ∈ Jpos.erase n₀, w n k = (∑ n ∈ Jpos, w n k) - w n₀ k := by
      rw [← Finset.add_sum_erase Jpos (fun n ↦ w n k) hn₀_mem]
      ring
    have hw_le_ε : w n₀ k ≤ ε k := (hA3 n₀ k).1
    have hε_le : ε k ≤ C k * Real.log 2 / γ k := hε k
    linarith
  set M : ℝ := (θmax k / θmin k) * (dmax k / dmin k)
  have hθmax_pos : 0 < θmax k := lt_of_lt_of_le (hθmin k) (hθle k)
  have hdmax_pos : 0 < dmax k := lt_of_lt_of_le (hdmin k) (hdle k)
  have hM_pos : 0 < M := mul_pos (div_pos hθmax_pos (hθmin k)) (div_pos hdmax_pos (hdmin k))
  have hγ_eq : Real.exp (γ k / 2 - Real.log 2) - 1 = 2 * M := by
    simp only [γ, omkdGamma_def, M]
    rw [mul_assoc 4 (θmax k / θmin k) (dmax k / dmin k)]
    exact exp_half_gamma_sub_one_eq M (by linarith [hM_pos])
  have hprice_lt := sum_price_gt_of_overlap ht₀ (fun t ht ↦ hsub_T₀ n₀ hn₀_J t ht)
    (fun t _ ↦ hinv₀.2.2.2.2.1 k t) (hinv₀.2.2.2.2.2 k) hz_gt hcard_T₀ hγ_eq
    (hθmin k) (lt_of_lt_of_le zero_lt_one (hγ1 k)) (hC k) hM_pos
  have hθdM : θmin k * dmin k * M = θmax k * dmax k := by
    simp only [M]
    have h1 : θmin k ≠ 0 := (hθmin k).ne'
    have h2 : dmin k ≠ 0 := (hdmin k).ne'
    field_simp
  have hv_le : v n₀ k ≤ w n₀ k * (θmax k * dmax k) := by
    have h1 := (hA1 n₀ k).2
    have h2 := (hA2 n₀ k).2
    have h3 : θmax k * w n₀ k * (d n₀ k : ℝ) ≤ θmax k * w n₀ k * dmax k :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hθmax_pos.le (hw n₀ k))
    linarith
  have hmul_lt : w n₀ k * (θmax k * dmax k) <
      w n₀ k * ∑ t ∈ slotInterval (s n₀ k) (d n₀ k), st₀.p k t := by
    rw [← hθdM]
    exact mul_lt_mul_of_pos_left hprice_lt hn₀_w
  have hmargin_lt : omkdMargin v w s d st₀.p n₀ < 0 := by
    rw [omkdMargin_def]
    dsimp only
    rw [hkStar_eq]
    linarith
  exact absurd hmargin_pos (not_lt.mpr hmargin_lt.le)

/-- Integral primal feasibility of Algorithm 1. -/
theorem alg1_primal_feasible
    {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (T : Finset ℤ) (C : K → ℝ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax ε : K → ℝ)
    (hC : ∀ k, 0 < C k) (hw : ∀ n k, 0 ≤ w n k)
    (hA1 : ∀ n k, θmin k * w n k * (d n k : ℝ) ≤ v n k ∧
      v n k ≤ θmax k * w n k * (d n k : ℝ))
    (hA2 : ∀ n k, dmin k ≤ (d n k : ℝ) ∧ (d n k : ℝ) ≤ dmax k)
    (hA3 : ∀ n k, w n k ≤ ε k ∧ ε k ≤ C k)
    (hθmin : ∀ k, 0 < θmin k) (hθle : ∀ k, θmin k ≤ θmax k)
    (hdmin : ∀ k, 0 < dmin k) (hdle : ∀ k, dmin k ≤ dmax k)
    (hε : ∀ k, ε k ≤ C k * Real.log 2 / omkdGamma θmin θmax dmin dmax k) :
    IsOmkdIPFeasible T C w s d (alg1Primal C v w s d θmin θmax dmin dmax) := by
  set γ := omkdGamma θmin θmax dmin dmax
  have hγ0 : ∀ k, 0 ≤ γ k := fun k ↦
    le_trans zero_le_one (one_le_omkdGamma θmin θmax dmin dmax hθmin hθle hdmin hdle k)
  have hinv := omkdRun_invariants C v w s d θmin γ hC hw hγ0 (fun k ↦ (hθmin k).le) N
  rw [isOmkdIPFeasible_iff, isOmkdPrimalFeasible_iff, alg1Primal_def]
  refine ⟨⟨fun n k ↦ ?_, hinv.2.1, fun k t _ ↦ ?_⟩, hinv.1⟩
  · rcases hinv.1 n k with h0 | h1
    · rw [h0]
    · rw [h1]
      exact zero_le_one
  · exact alg1_utilization_le C v w s d θmin θmax dmin dmax ε hC hw hA1 hA2 hA3
      hθmin hθle hdmin hdle hε k t

/-! ### Main Competitive-Ratio Theorem and Non-Vacuity Witness -/

private lemma omkdGamma_le_global {K : Type*} [Fintype K] [Nonempty K]
    (θmin θmax dmin dmax : K → ℝ)
    (hθmin : ∀ k, 0 < θmin k) (hθle : ∀ k, θmin k ≤ θmax k)
    (hdmin : ∀ k, 0 < dmin k) (hdle : ∀ k, dmin k ≤ dmax k) (k : K) :
    omkdGamma θmin θmax dmin dmax k ≤
      2 * Real.log (2 + 4 * omkdThetaBarMax θmin θmax * omkdDBarMax dmin dmax) := by
  rw [omkdGamma_def]
  have hθ_le : θmax k / θmin k ≤ omkdThetaBarMax θmin θmax :=
    Finset.le_sup' (fun k' ↦ θmax k' / θmin k') (Finset.mem_univ k)
  have hd_le : dmax k / dmin k ≤ omkdDBarMax dmin dmax :=
    Finset.le_sup' (fun k' ↦ dmax k' / dmin k') (Finset.mem_univ k)
  have hθ0 : 0 ≤ θmax k / θmin k := div_nonneg (lt_of_lt_of_le (hθmin k) (hθle k)).le
    (hθmin k).le
  have hd0 : 0 ≤ dmax k / dmin k := div_nonneg (lt_of_lt_of_le (hdmin k) (hdle k)).le
    (hdmin k).le
  have hθbar0 : 0 ≤ omkdThetaBarMax θmin θmax := hθ0.trans hθ_le
  have hprod : (θmax k / θmin k) * (dmax k / dmin k) ≤
      omkdThetaBarMax θmin θmax * omkdDBarMax dmin dmax :=
    mul_le_mul hθ_le hd_le hd0 hθbar0
  have harg_pos : 0 < 2 + 4 * (θmax k / θmin k) * (dmax k / dmin k) := by
    have hmul0 : 0 ≤ (θmax k / θmin k) * (dmax k / dmin k) := mul_nonneg hθ0 hd0
    linarith
  have hlog_le :
      Real.log (2 + 4 * (θmax k / θmin k) * (dmax k / dmin k)) ≤
      Real.log (2 + 4 * omkdThetaBarMax θmin θmax * omkdDBarMax dmin dmax) :=
    Real.log_le_log harg_pos (by linarith)
  linarith

private lemma alg1_dual_le_alpha_primal
    {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (T : Finset ℤ) (C : K → ℝ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax ε : K → ℝ)
    (hC : ∀ k, 0 < C k) (hw : ∀ n k, 0 ≤ w n k)
    (hA1 : ∀ n k, θmin k * w n k * (d n k : ℝ) ≤ v n k ∧
      v n k ≤ θmax k * w n k * (d n k : ℝ))
    (hA3 : ∀ n k, w n k ≤ ε k ∧ ε k ≤ C k)
    (hθmin : ∀ k, 0 < θmin k) (hθle : ∀ k, θmin k ≤ θmax k)
    (hdmin : ∀ k, 0 < dmin k) (hdle : ∀ k, dmin k ≤ dmax k)
    (hε : ∀ k, ε k ≤ C k * Real.log 2 / omkdGamma θmin θmax dmin dmax k) :
    let γ := omkdGamma θmin θmax dmin dmax
    let st := omkdRun C v w s d θmin γ N
    let α := 4 * Real.log (2 + 4 * omkdThetaBarMax θmin θmax * omkdDBarMax dmin dmax) /
      Real.log 2
    omkdDualObj T C st.u st.p ≤ α * omkdPrimalObj v st.x := by
  intro γ st α
  have hγ1 : ∀ k, 1 ≤ γ k := one_le_omkdGamma θmin θmax dmin dmax hθmin hθle hdmin hdle
  have hγ0 : ∀ k, 0 ≤ γ k := fun k ↦ le_trans zero_le_one (hγ1 k)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprefix : ∀ m : ℕ, m ≤ N →
      let stm := omkdRun C v w s d θmin γ m
      omkdDualObj T C stm.u stm.p ≤ α * omkdPrimalObj v stm.x := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [omkdRun_zero, omkdInit_def, omkdDualObj_def, omkdPrimalObj_def]
    | succ m ih =>
      intro hm_le
      have hm : m < N := Nat.lt_of_succ_le hm_le
      have ih' := ih (Nat.le_of_succ_le hm_le)
      dsimp only at ih' ⊢
      rw [omkdRun_succ]
      dsimp only
      split_ifs
      set n : Fin N := ⟨m, hm⟩
      set stm := omkdRun C v w s d θmin γ m
      set st' := omkdStep C v w s d θmin γ stm n
      have hstep := alg1_step_objective_change T C v w s d θmin θmax dmin dmax ε n
        hC hw hA1 hθmin hθle hdmin hdle (fun n' k ↦ (hA3 n' k).1)
      have hnval : (n : ℕ) = m := rfl
      dsimp only at hstep
      rw [hnval] at hstep
      by_cases hpos : 0 < omkdMargin v w s d stm.p n
      · have hle_step := hstep.2 hpos (hε _)
        set kStar := omkdKStar v w s d stm.p n
        have hγ_le := omkdGamma_le_global θmin θmax dmin dmax hθmin hθle hdmin hdle kStar
        have hratio_le : 2 * γ kStar / Real.log 2 ≤ α := by
          have hnum : 2 * γ kStar ≤
              4 * Real.log (2 + 4 * omkdThetaBarMax θmin θmax * omkdDBarMax dmin dmax) := by
            linarith
          exact div_le_div_of_nonneg_right hnum hlog2.le
        have hΔP_nonneg : 0 ≤ omkdPrimalObj v st'.x - omkdPrimalObj v stm.x := by
          have hx_le : ∀ n' k, stm.x n' k ≤ st'.x n' k := by
            intro n' k
            simp only [st', omkdStep_x, hpos, ↓reduceIte]
            by_cases hn' : n' = n
            · simp only [hn', ↓reduceIte]
              have hinv_m := omkdRun_invariants C v w s d θmin γ hC hw hγ0
                (fun k' ↦ (hθmin k').le) m
              have hx0 : stm.x n k = 0 := (hinv_m.2.2.1 n le_rfl).1 k
              rw [hx0]
              split_ifs <;> norm_num
            · simp only [hn', ↓reduceIte, le_rfl]
          have hv_nonneg : ∀ n' k, 0 ≤ v n' k := fun n' k ↦ by
            have h1 := (hA1 n' k).1
            have h2 : 0 ≤ θmin k * w n' k * (d n' k : ℝ) :=
              mul_nonneg (mul_nonneg (hθmin k).le (hw n' k)) (Nat.cast_nonneg _)
            linarith
          rw [omkdPrimalObj_def, omkdPrimalObj_def, sub_nonneg]
          exact Finset.sum_le_sum fun n' _ ↦ Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hx_le n' k) (hv_nonneg n' k)
        have hmul_le :
            (2 * γ kStar / Real.log 2) * (omkdPrimalObj v st'.x - omkdPrimalObj v stm.x) ≤
            α * (omkdPrimalObj v st'.x - omkdPrimalObj v stm.x) :=
          mul_le_mul_of_nonneg_right hratio_le hΔP_nonneg
        linarith
      · have hzero := hstep.1 (not_lt.mp hpos)
        have hdu : omkdDualObj T C st'.u st'.p = omkdDualObj T C stm.u stm.p :=
          sub_eq_zero.mp hzero.2
        have hpr : omkdPrimalObj v st'.x = omkdPrimalObj v stm.x :=
          sub_eq_zero.mp hzero.1
        rw [hdu, hpr]
        exact ih'
  exact hprefix N le_rfl

/-- Theorem 1: Algorithm 1 produces an integral primal feasible solution achieving a logarithmic
competitive ratio `O(log(θ̄^{max} * d̄^{max}))`. -/
theorem thm1
    {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (T : Finset ℤ) (C : K → ℝ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax ε : K → ℝ)
    (hsub : ∀ n k, slotInterval (s n k) (d n k) ⊆ T)
    (hC : ∀ k, 0 < C k) (hw : ∀ n k, 0 ≤ w n k)
    (hA1 : ∀ n k, θmin k * w n k * (d n k : ℝ) ≤ v n k ∧
      v n k ≤ θmax k * w n k * (d n k : ℝ))
    (hA2 : ∀ n k, dmin k ≤ (d n k : ℝ) ∧ (d n k : ℝ) ≤ dmax k)
    (hA3 : ∀ n k, w n k ≤ ε k ∧ ε k ≤ C k)
    (hθmin : ∀ k, 0 < θmin k) (hθle : ∀ k, θmin k ≤ θmax k)
    (hdmin : ∀ k, 0 < dmin k) (hdle : ∀ k, dmin k ≤ dmax k)
    (hε : ∀ k, ε k ≤ C k * Real.log 2 / omkdGamma θmin θmax dmin dmax k) :
    IsOmkdIPFeasible T C w s d (alg1Primal C v w s d θmin θmax dmin dmax) ∧
    ∀ xStar : Fin N → K → ℝ, IsOmkdPrimalFeasible T C w s d xStar →
      omkdPrimalObj v xStar ≤
        (4 * Real.log (2 + 4 * omkdThetaBarMax θmin θmax * omkdDBarMax dmin dmax) / Real.log 2) *
          omkdPrimalObj v (alg1Primal C v w s d θmin θmax dmin dmax) ∧
      omkdPrimalObj v xStar ≤
        ((4 * Real.log 6 / Real.log 2) *
          (1 + Real.log (omkdThetaBarMax θmin θmax * omkdDBarMax dmin dmax))) *
          omkdPrimalObj v (alg1Primal C v w s d θmin θmax dmin dmax) := by
  have hip : IsOmkdIPFeasible T C w s d (alg1Primal C v w s d θmin θmax dmin dmax) :=
    alg1_primal_feasible T C v w s d θmin θmax dmin dmax ε
      hC hw hA1 hA2 hA3 hθmin hθle hdmin hdle hε
  refine ⟨hip, fun xStar hxStar ↦ ?_⟩
  have hdual : IsOmkdDualFeasible T v w s d
      (alg1DualU C v w s d θmin θmax dmin dmax)
      (alg1DualP C v w s d θmin θmax dmin dmax) :=
    (alg1_dual_feasible_and_price T C v w s d θmin θmax dmin dmax
      hC hw hθmin hθle hdmin hdle).1
  have hweak : omkdPrimalObj v xStar ≤
      omkdDualObj T C (alg1DualU C v w s d θmin θmax dmin dmax)
        (alg1DualP C v w s d θmin θmax dmin dmax) :=
    omkd_weak_duality T C v w s d xStar
      (alg1DualU C v w s d θmin θmax dmin dmax)
      (alg1DualP C v w s d θmin θmax dmin dmax) hsub hxStar hdual
  have hdual_le := alg1_dual_le_alpha_primal T C v w s d θmin θmax dmin dmax ε
    hC hw hA1 hA3 hθmin hθle hdmin hdle hε
  rw [alg1DualU_def, alg1DualP_def] at hweak
  have h1 : omkdPrimalObj v xStar ≤
      (4 * Real.log (2 + 4 * omkdThetaBarMax θmin θmax * omkdDBarMax dmin dmax) / Real.log 2) *
        omkdPrimalObj v (alg1Primal C v w s d θmin θmax dmin dmax) := by
    rw [alg1Primal_def]
    exact hweak.trans hdual_le
  refine ⟨h1, ?_⟩
  set k₀ : K := Classical.arbitrary K
  have hθ1 : 1 ≤ omkdThetaBarMax θmin θmax :=
    ((one_le_div (hθmin k₀)).mpr (hθle k₀)).trans
      (Finset.le_sup' (fun k ↦ θmax k / θmin k) (Finset.mem_univ k₀))
  have hd1 : 1 ≤ omkdDBarMax dmin dmax :=
    ((one_le_div (hdmin k₀)).mpr (hdle k₀)).trans
      (Finset.le_sup' (fun k ↦ dmax k / dmin k) (Finset.mem_univ k₀))
  have hprod1 : 1 ≤ omkdThetaBarMax θmin θmax * omkdDBarMax dmin dmax :=
    one_le_mul_of_one_le_of_one_le hθ1 hd1
  have hcr := competitive_ratio_log_bound hprod1
  rw [← mul_assoc] at hcr
  have hprimal_nonneg :
      0 ≤ omkdPrimalObj v (alg1Primal C v w s d θmin θmax dmin dmax) := by
    rw [omkdPrimalObj_def]
    refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (hip.1.1 n k)
    have hA1' := (hA1 n k).1
    have hpos' : 0 ≤ θmin k * w n k * (d n k : ℝ) :=
      mul_nonneg (mul_nonneg (hθmin k).le (hw n k)) (Nat.cast_nonneg _)
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right hcr hprimal_nonneg)

/-- Pure `O(log(θ̄^{max} * d̄^{max}))` competitive-ratio bound for Algorithm 1 when
`2 ≤ θ̄^{max} * d̄^{max}`. -/
theorem thm1_pure_log
    {N : ℕ} {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (T : Finset ℤ) (C : K → ℝ) (v w : Fin N → K → ℝ)
    (s : Fin N → K → ℤ) (d : Fin N → K → ℕ)
    (θmin θmax dmin dmax ε : K → ℝ)
    (hsub : ∀ n k, slotInterval (s n k) (d n k) ⊆ T)
    (hC : ∀ k, 0 < C k) (hw : ∀ n k, 0 ≤ w n k)
    (hA1 : ∀ n k, θmin k * w n k * (d n k : ℝ) ≤ v n k ∧
      v n k ≤ θmax k * w n k * (d n k : ℝ))
    (hA2 : ∀ n k, dmin k ≤ (d n k : ℝ) ∧ (d n k : ℝ) ≤ dmax k)
    (hA3 : ∀ n k, w n k ≤ ε k ∧ ε k ≤ C k)
    (hθmin : ∀ k, 0 < θmin k) (hθle : ∀ k, θmin k ≤ θmax k)
    (hdmin : ∀ k, 0 < dmin k) (hdle : ∀ k, dmin k ≤ dmax k)
    (hε : ∀ k, ε k ≤ C k * Real.log 2 / omkdGamma θmin θmax dmin dmax k)
    (hge2 : 2 ≤ omkdThetaBarMax θmin θmax * omkdDBarMax dmin dmax)
    (xStar : Fin N → K → ℝ) (hxStar : IsOmkdPrimalFeasible T C w s d xStar) :
    omkdPrimalObj v xStar ≤
      ((4 * Real.log 6 / Real.log 2) * (1 / Real.log 2 + 1) *
        Real.log (omkdThetaBarMax θmin θmax * omkdDBarMax dmin dmax)) *
        omkdPrimalObj v (alg1Primal C v w s d θmin θmax dmin dmax) := by
  have hthm := thm1 T C v w s d θmin θmax dmin dmax ε
    hsub hC hw hA1 hA2 hA3 hθmin hθle hdmin hdle hε
  have h1 := (hthm.2 xStar hxStar).1
  have hcr := competitive_ratio_pure_log_bound hge2
  rw [← mul_assoc] at hcr
  have hprimal_nonneg : 0 ≤ omkdPrimalObj v (alg1Primal C v w s d θmin θmax dmin dmax) := by
    rw [omkdPrimalObj_def]
    refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (hthm.1.1.1 n k)
    have hA1' := (hA1 n k).1
    have hpos' : 0 ≤ θmin k * w n k * (d n k : ℝ) :=
      mul_nonneg (mul_nonneg (hθmin k).le (hw n k)) (Nat.cast_nonneg _)
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right hcr hprimal_nonneg)

/-- Concrete multi-request (`Fin 3`), multi-resource (`Fin 2`, distinct capacities `100` and `150`,
durations `2` and `4`, value densities `1` and `2`, so `θ̄^{max} = 2`, `d̄^{max} = 2`, and
`2 ≤ θ̄^{max} * d̄^{max}`) non-vacuity witness showing all hypotheses of `thm1` and
`thm1_pure_log` are jointly inhabited and yield strictly positive online reward. -/
theorem omkd_nonvacuous_witness :
    ∃ (T : Finset ℤ) (C : Fin 2 → ℝ) (v w : Fin 3 → Fin 2 → ℝ)
      (s : Fin 3 → Fin 2 → ℤ) (d : Fin 3 → Fin 2 → ℕ)
      (θmin θmax dmin dmax ε : Fin 2 → ℝ),
      C 0 = 100 ∧ C 1 = 150 ∧
      (∃ n k, d n k = 2) ∧ (∃ n k, d n k = 4) ∧
      (∃ n k, v n k = 1 * w n k * (d n k : ℝ)) ∧
      (∃ n k, v n k = 2 * w n k * (d n k : ℝ)) ∧
      omkdThetaBarMax θmin θmax = 2 ∧
      omkdDBarMax dmin dmax = 2 ∧
      (∀ n k, slotInterval (s n k) (d n k) ⊆ T) ∧
      (∀ k, 0 < C k) ∧
      (∀ n k, 0 ≤ w n k) ∧
      (∀ n k, θmin k * w n k * (d n k : ℝ) ≤ v n k ∧
        v n k ≤ θmax k * w n k * (d n k : ℝ)) ∧
      (∀ n k, dmin k ≤ (d n k : ℝ) ∧ (d n k : ℝ) ≤ dmax k) ∧
      (∀ n k, w n k ≤ ε k ∧ ε k ≤ C k) ∧
      (∀ k, 0 < θmin k) ∧
      (∀ k, θmin k ≤ θmax k) ∧
      (∀ k, 0 < dmin k) ∧
      (∀ k, dmin k ≤ dmax k) ∧
      (∀ k, ε k ≤ C k * Real.log 2 / omkdGamma θmin θmax dmin dmax k) ∧
      2 ≤ omkdThetaBarMax θmin θmax * omkdDBarMax dmin dmax ∧
      0 < omkdPrimalObj v (alg1Primal C v w s d θmin θmax dmin dmax) := by
  let T : Finset ℤ := Finset.Ico 0 6
  let C : Fin 2 → ℝ := ![100, 150]
  let θmin : Fin 2 → ℝ := ![1, 1]
  let θmax : Fin 2 → ℝ := ![2, 2]
  let dmin : Fin 2 → ℝ := ![2, 2]
  let dmax : Fin 2 → ℝ := ![4, 4]
  let ε : Fin 2 → ℝ := ![10, 15]
  let w : Fin 3 → Fin 2 → ℝ := ![![5, 8], ![6, 10], ![4, 7]]
  let d : Fin 3 → Fin 2 → ℕ := ![![2, 4], ![4, 2], ![2, 4]]
  let v : Fin 3 → Fin 2 → ℝ := ![![20, 32], ![24, 40], ![16, 56]]
  let s : Fin 3 → Fin 2 → ℤ := ![![0, 0], ![1, 1], ![2, 2]]
  have hθbar : omkdThetaBarMax θmin θmax = 2 := by
    rw [omkdThetaBarMax_def]
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by fin_cases k <;> simp [θmin, θmax]) ?_
    have h0 := Finset.le_sup' (fun k ↦ θmax k / θmin k) (Finset.mem_univ (0 : Fin 2))
    have heq : θmax 0 / θmin 0 = 2 := by simp [θmin, θmax]
    linarith
  have hdbar : omkdDBarMax dmin dmax = 2 := by
    rw [omkdDBarMax_def]
    refine le_antisymm
      (Finset.sup'_le _ _ fun k _ ↦ by fin_cases k <;> simp [dmin, dmax] <;> norm_num) ?_
    have h0 := Finset.le_sup' (fun k ↦ dmax k / dmin k) (Finset.mem_univ (0 : Fin 2))
    have heq : dmax 0 / dmin 0 = 2 := by
      dsimp [dmin, dmax]
      norm_num
    linarith
  have hCpos : ∀ k, 0 < C k := fun k ↦ by fin_cases k <;> norm_num [C]
  have hw0 : ∀ n k, 0 ≤ w n k := fun n k ↦ by fin_cases n <;> fin_cases k <;> norm_num [w]
  have hθpos : ∀ k, 0 < θmin k := fun k ↦ by fin_cases k <;> norm_num [θmin]
  have hθle : ∀ k, θmin k ≤ θmax k := fun k ↦ by fin_cases k <;> norm_num [θmin, θmax]
  have hdpos : ∀ k, 0 < dmin k := fun k ↦ by fin_cases k <;> norm_num [dmin]
  have hdle : ∀ k, dmin k ≤ dmax k := fun k ↦ by fin_cases k <;> norm_num [dmin, dmax]
  refine ⟨T, C, v, w, s, d, θmin, θmax, dmin, dmax, ε,
    by norm_num [C], by norm_num [C], ⟨0, 0, rfl⟩, ⟨0, 1, rfl⟩,
    ⟨0, 1, by norm_num [v, w, d]⟩, ⟨0, 0, by norm_num [v, w, d]⟩,
    hθbar, hdbar, ?_, hCpos, hw0, ?_, ?_, ?_, hθpos, hθle, hdpos, hdle, ?_, ?_, ?_⟩
  · intro n k t ht
    rw [mem_slotInterval_iff] at ht
    rw [Finset.mem_Ico]
    fin_cases n <;> fin_cases k <;> simp [s, d] at ht ⊢ <;> omega
  · intro n k; fin_cases n <;> fin_cases k <;> norm_num [θmin, θmax, w, d, v]
  · intro n k; fin_cases n <;> fin_cases k <;> norm_num [dmin, dmax, d]
  · intro n k; fin_cases n <;> fin_cases k <;> norm_num [w, ε, C]
  · intro k
    have hγ_eq : omkdGamma θmin θmax dmin dmax k = 2 * Real.log 18 := by
      rw [omkdGamma_def]; fin_cases k <;> simp [θmin, θmax, dmin, dmax] <;> norm_num
    rw [hγ_eq, le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
    have hlog18 : Real.log 18 ≤ 5 * Real.log 2 := by
      have hpow : (5 : ℝ) * Real.log 2 = Real.log (2 ^ 5 : ℝ) := by rw [Real.log_pow]; norm_num
      rw [hpow]; exact Real.log_le_log (by norm_num) (by norm_num)
    fin_cases k <;> simp [ε, C] <;> linarith
  · rw [hθbar, hdbar]; norm_num
  · set γ := omkdGamma θmin θmax dmin dmax
    have hγ0 : ∀ k, 0 ≤ γ k := fun k ↦
      le_trans zero_le_one (one_le_omkdGamma θmin θmax dmin dmax hθpos hθle hdpos hdle k)
    have hinv := omkdRun_invariants C v w s d θmin γ hCpos hw0 hγ0 (fun k ↦ (hθpos k).le) 3
    have hp_init : ∀ k t, (omkdRun C v w s d θmin γ 0).p k t = 0 := fun _ _ ↦ rfl
    have hmargin_pos : 0 < omkdMargin v w s d (omkdRun C v w s d θmin γ 0).p 0 := by
      have hle := le_argmaxFinset
        (fun k ↦ v 0 k - w 0 k * ∑ t ∈ slotInterval (s 0 k) (d 0 k),
          (omkdRun C v w s d θmin γ 0).p k t) 0
      simp only [hp_init, Finset.sum_const_zero, mul_zero, sub_zero] at hle
      have hv00 : (0 : ℝ) < v 0 0 := by norm_num [v]
      have hm_eq : omkdMargin v w s d (omkdRun C v w s d θmin γ 0).p 0 =
          v 0 (omkdKStar v w s d (omkdRun C v w s d θmin γ 0).p 0) := by
        rw [omkdMargin_def]
        simp [hp_init]
      rw [omkdKStar_def] at hm_eq
      simp only [hp_init, Finset.sum_const_zero, mul_zero, sub_zero] at hm_eq
      linarith
    set k₀ := omkdKStar v w s d (omkdRun C v w s d θmin γ 0).p 0
    have hx0k₀ : alg1Primal C v w s d θmin θmax dmin dmax 0 k₀ = 1 := by
      rw [alg1Primal_def]
      exact (omkdRun_x_eq_one_iff C v w s d θmin γ hCpos hw0 hγ0
        (fun k ↦ (hθpos k).le) 0 k₀).mpr ⟨hmargin_pos, rfl⟩
    have hterm_nonneg : ∀ n k, 0 ≤ v n k * alg1Primal C v w s d θmin θmax dmin dmax n k := by
      intro n k
      have hv0 : 0 ≤ v n k := by fin_cases n <;> fin_cases k <;> norm_num [v]
      rw [alg1Primal_def]
      rcases hinv.1 n k with h | h <;> rw [h] <;> norm_num [hv0]
    have hle_row : v 0 k₀ * alg1Primal C v w s d θmin θmax dmin dmax 0 k₀ ≤
        ∑ k : Fin 2, v 0 k * alg1Primal C v w s d θmin θmax dmin dmax 0 k :=
      Finset.single_le_sum (fun k _ ↦ hterm_nonneg 0 k) (Finset.mem_univ k₀)
    have hle_total : (∑ k : Fin 2, v 0 k * alg1Primal C v w s d θmin θmax dmin dmax 0 k) ≤
        omkdPrimalObj v (alg1Primal C v w s d θmin θmax dmin dmax) := by
      rw [omkdPrimalObj_def]
      exact Finset.single_le_sum (fun n _ ↦ Finset.sum_nonneg fun k _ ↦ hterm_nonneg n k)
        (Finset.mem_univ (0 : Fin 3))
    have hv0k₀ : 0 < v 0 k₀ := by
      rcases k₀ with ⟨val, hval⟩
      have hcases : val = 0 ∨ val = 1 := by omega
      rcases hcases with rfl | rfl <;> norm_num [v]
    rw [hx0k₀, mul_one] at hle_row
    linarith

end Papers.arxiv_2510_04737

