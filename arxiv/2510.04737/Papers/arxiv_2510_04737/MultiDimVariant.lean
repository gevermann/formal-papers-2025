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

/-!
# Multi-Dimensional Multiple Knapsack Variant (`MdOMKD`)

Formalizes Section 6 of Amidu, Elbassioni, and Gabor (`arXiv:2510.04737v1`)
on Multi-Dimensional Online Multiple Knapsack with Departures (`MdOMKD`).

## Main declarations

- **Offline LP `(P^mmd)`, IP, and Dual `(D^mmd)`**: `mdOmkdPrimalObj`, `mdOmkdDualObj`,
  `mdOmkdUtilization`, `IsMdOmkdPrimalFeasible`, `IsMdOmkdIPFeasible`, `IsMdOmkdDualFeasible`,
  `mdOmkd_weak_duality`.
- **Algorithm 4 (`Alg_4`)**: `mdGamma`, `mdRhoBarMax`, `mdDBarMax`, `mdXiMax`, `mdGammaMax`,
  `mdMu`, `mdBeta`, `MdOmkdState`, `mdOmkdInitState`, `mdReducedProfit`, `alg4ChoiceK`,
  `alg4Margin`, `alg4Step`, `alg4RunUpTo`, `alg4Run`, `alg4Primal`, `alg4DualU`, `alg4DualP`.
- **Competitive Analysis (Lemmas 13–15 & Theorem 3)**: `alg4_dual_feasible_and_price`,
  `alg4_step_objective_change`, `alg4_primal_feasible`, `thm_4`, `thm_4_pure_log`.
- **Intended-Domain Witness**: `mdOmkd_nonvacuous_witness`.

## Source correspondence

- `main_manuscript.tex`: Section 6,
  formulations `(P^{\text{mmd}})` and `(D^{\text{mmd}})`, Algorithm 4,
  Theorem 3, and Lemmas 13–15 (`\label{Lemma13}`–`\label{Lemma15}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_04737

/-! ### Offline LP `(P^mmd)`, IP, Dual `(D^mmd)`, and Weak Duality -/

/-- Primal objective value `∑ n, ∑ k, v n k * x n k` of `(P^mmd)`. -/
def mdOmkdPrimalObj {K : Type*} [Fintype K] {N : ℕ} (v x : Fin N → K → ℝ) : ℝ :=
  ∑ n : Fin N, ∑ k : K, v n k * x n k
/-- Definitional unfolding of `mdOmkdPrimalObj`. -/
lemma mdOmkdPrimalObj_def {K : Type*} [Fintype K] {N : ℕ} (v x : Fin N → K → ℝ) :
    mdOmkdPrimalObj v x = ∑ n : Fin N, ∑ k : K, v n k * x n k := rfl

/-- Dual objective value `(∑ n, u n) + ∑ k, ∑ m, ∑ t ∈ T, C k m * p k m t` of `(D^mmd)`. -/
def mdOmkdDualObj {K : Type*} [Fintype K] (M : K → Type*) [∀ k, Fintype (M k)] {N : ℕ}
    (T : Finset ℤ) (C : (k : K) → M k → ℝ) (u : Fin N → ℝ) (p : (k : K) → M k → ℤ → ℝ) : ℝ :=
  (∑ n : Fin N, u n) + ∑ k : K, ∑ m : M k, ∑ t ∈ T, C k m * p k m t
/-- Definitional unfolding of `mdOmkdDualObj`. -/
lemma mdOmkdDualObj_def {K : Type*} [Fintype K] (M : K → Type*) [∀ k, Fintype (M k)] {N : ℕ}
    (T : Finset ℤ) (C : (k : K) → M k → ℝ) (u : Fin N → ℝ) (p : (k : K) → M k → ℤ → ℝ) :
    mdOmkdDualObj M T C u p =
      (∑ n : Fin N, u n) + ∑ k : K, ∑ m : M k, ∑ t ∈ T, C k m * p k m t := rfl

/-- Total capacity utilization on dimension `m` of resource `k` at time slot `t`. -/
def mdOmkdUtilization {K : Type*} {M : K → Type*} {N : ℕ} (w : Fin N → (k : K) → M k → ℝ)
    (s : Fin N → (k : K) → M k → ℤ) (d : Fin N → (k : K) → M k → ℕ)
    (x : Fin N → K → ℝ) (k : K) (m : M k) (t : ℤ) : ℝ :=
  ∑ n : Fin N, if t ∈ slotInterval (s n k m) (d n k m) then w n k m * x n k else 0
/-- Definitional unfolding of `mdOmkdUtilization`. -/
lemma mdOmkdUtilization_def {K : Type*} {M : K → Type*} {N : ℕ} (w : Fin N → (k : K) → M k → ℝ)
    (s : Fin N → (k : K) → M k → ℤ) (d : Fin N → (k : K) → M k → ℕ)
    (x : Fin N → K → ℝ) (k : K) (m : M k) (t : ℤ) : mdOmkdUtilization w s d x k m t =
      ∑ n : Fin N, if t ∈ slotInterval (s n k m) (d n k m) then w n k m * x n k else 0 := rfl

/-- Primal LP feasibility for `(P^mmd)`. -/
def IsMdOmkdPrimalFeasible {K : Type*} [Fintype K] {M : K → Type*} {N : ℕ} (T : Finset ℤ)
    (C : (k : K) → M k → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (x : Fin N → K → ℝ) : Prop :=
  (∀ n k, 0 ≤ x n k) ∧ (∀ n, ∑ k : K, x n k ≤ 1) ∧
    (∀ k m, ∀ t ∈ T, mdOmkdUtilization w s d x k m t ≤ C k m)
/-- Equivalence unfolding `IsMdOmkdPrimalFeasible`. -/
@[simp, grind =]
lemma isMdOmkdPrimalFeasible_iff {K : Type*} [Fintype K] {M : K → Type*} {N : ℕ} (T : Finset ℤ)
    (C : (k : K) → M k → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (x : Fin N → K → ℝ) :
    IsMdOmkdPrimalFeasible T C w s d x ↔ (∀ n k, 0 ≤ x n k) ∧
      (∀ n, ∑ k : K, x n k ≤ 1) ∧ (∀ k m, ∀ t ∈ T, mdOmkdUtilization w s d x k m t ≤ C k m) :=
  Iff.rfl

/-- Integer programming feasibility (`{0, 1}` assignment) for `(P^mmd)`. -/
def IsMdOmkdIPFeasible {K : Type*} [Fintype K] {M : K → Type*} {N : ℕ} (T : Finset ℤ)
    (C : (k : K) → M k → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (x : Fin N → K → ℝ) : Prop :=
  IsMdOmkdPrimalFeasible T C w s d x ∧ ∀ n k, x n k = 0 ∨ x n k = 1
/-- Equivalence unfolding `IsMdOmkdIPFeasible`. -/
@[simp, grind =]
lemma isMdOmkdIPFeasible_iff {K : Type*} [Fintype K] {M : K → Type*} {N : ℕ} (T : Finset ℤ)
    (C : (k : K) → M k → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (x : Fin N → K → ℝ) : IsMdOmkdIPFeasible T C w s d x ↔
      IsMdOmkdPrimalFeasible T C w s d x ∧ ∀ n k, x n k = 0 ∨ x n k = 1 := Iff.rfl

/-- Dual LP feasibility for `(D^mmd)`. -/
def IsMdOmkdDualFeasible {K : Type*} {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (T : Finset ℤ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (u : Fin N → ℝ) (p : (k : K) → M k → ℤ → ℝ) : Prop :=
  (∀ n, 0 ≤ u n) ∧ (∀ k m, ∀ t ∈ T, 0 ≤ p k m t) ∧
    (∀ n k, v n k ≤ u n + ∑ m : M k, ∑ t ∈ slotInterval (s n k m) (d n k m), w n k m * p k m t)
/-- Equivalence unfolding `IsMdOmkdDualFeasible`. -/
@[simp, grind =]
lemma isMdOmkdDualFeasible_iff {K : Type*} {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ}
    (T : Finset ℤ) (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ)
    (s : Fin N → (k : K) → M k → ℤ) (d : Fin N → (k : K) → M k → ℕ)
    (u : Fin N → ℝ) (p : (k : K) → M k → ℤ → ℝ) :
    IsMdOmkdDualFeasible T v w s d u p ↔ (∀ n, 0 ≤ u n) ∧ (∀ k m, ∀ t ∈ T, 0 ≤ p k m t) ∧
      (∀ n k, v n k ≤ u n + ∑ m : M k, ∑ t ∈ slotInterval (s n k m) (d n k m), w n k m * p k m t) :=
  Iff.rfl

/-- Weak LP duality between `(P^mmd)` and `(D^mmd)`. -/
theorem mdOmkd_weak_duality {K : Type*} [Fintype K] {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ}
    (T : Finset ℤ) (C : (k : K) → M k → ℝ) (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ)
    (s : Fin N → (k : K) → M k → ℤ) (d : Fin N → (k : K) → M k → ℕ)
    (x : Fin N → K → ℝ) (u : Fin N → ℝ) (p : (k : K) → M k → ℤ → ℝ)
    (hsub : ∀ n k m, slotInterval (s n k m) (d n k m) ⊆ T)
    (hx : IsMdOmkdPrimalFeasible T C w s d x) (hup : IsMdOmkdDualFeasible T v w s d u p) :
    mdOmkdPrimalObj v x ≤ mdOmkdDualObj M T C u p := by
  classical
  rcases hx with ⟨hx_nn, hx_row, hx_cap⟩; rcases hup with ⟨hu_nn, hp_nn, hdual⟩
  have h1 : mdOmkdPrimalObj v x ≤ ∑ n : Fin N, ∑ k : K,
      (u n + ∑ m : M k, ∑ t ∈ slotInterval (s n k m) (d n k m), w n k m * p k m t) * x n k :=
    Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (hdual n k) (hx_nn n k)
  have hre : (∑ n : Fin N, ∑ k : K,
        (u n + ∑ m : M k, ∑ t ∈ slotInterval (s n k m) (d n k m), w n k m * p k m t) * x n k) =
      (∑ n : Fin N, u n * ∑ k : K, x n k) + ∑ k : K, ∑ m : M k, ∑ n : Fin N,
        ∑ t ∈ slotInterval (s n k m) (d n k m), p k m t * (w n k m * x n k) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hu : (∑ n : Fin N, u n * ∑ k : K, x n k) ≤ ∑ n : Fin N, u n := Finset.sum_le_sum
    fun n _ ↦ (mul_le_mul_of_nonneg_left (hx_row n) (hu_nn n)).trans_eq (mul_one _)
  have hp : (∑ k : K, ∑ m : M k, ∑ n : Fin N,
        ∑ t ∈ slotInterval (s n k m) (d n k m), p k m t * (w n k m * x n k)) ≤
      ∑ k : K, ∑ m : M k, ∑ t ∈ T, C k m * p k m t := by
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
    have hsw : (∑ n : Fin N, ∑ t ∈ slotInterval (s n k m) (d n k m),
        p k m t * (w n k m * x n k)) = ∑ t ∈ T, p k m t * mdOmkdUtilization w s d x k m t := by
      have hi : ∀ n : Fin N, (∑ t ∈ slotInterval (s n k m) (d n k m),
          p k m t * (w n k m * x n k)) = ∑ t ∈ T, if t ∈ slotInterval (s n k m) (d n k m) then
            p k m t * (w n k m * x n k) else 0 := fun n ↦ by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext t; simp only [Finset.mem_filter]; exact ⟨fun ht ↦ ⟨hsub n k m ht, ht⟩, fun ht ↦ ht.2⟩
      simp_rw [hi]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [mdOmkdUtilization_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    rw [hsw]; exact Finset.sum_le_sum fun t ht ↦
      (mul_le_mul_of_nonneg_left (hx_cap k m t ht) (hp_nn k m t ht)).trans_eq (mul_comm _ _)
  rw [mdOmkdDualObj_def]; linarith

/-! ### Algorithm 4 Parameters, State, and Execution -/

/-- Exponential scaling parameter `γ_k` for resource `k`. -/
noncomputable def mdGamma {K : Type*} (ρmin ρmax dmin dmax ξmax : K → ℝ) (k : K) : ℝ :=
  2 * Real.log (4 * (ρmax k / ρmin k) * (dmax k / dmin k) * ξmax k + 2)
/-- Definitional unfolding of `mdGamma`. -/
lemma mdGamma_def {K : Type*} (ρmin ρmax dmin dmax ξmax : K → ℝ) (k : K) :
    mdGamma ρmin ρmax dmin dmax ξmax k =
      2 * Real.log (4 * (ρmax k / ρmin k) * (dmax k / dmin k) * ξmax k + 2) := rfl

/-- Maximum value-density fluctuation ratio `max_{k ∈ K} (ρmax k / ρmin k)`. -/
noncomputable def mdRhoBarMax {K : Type*} [Fintype K] [Nonempty K] (ρmin ρmax : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ ρmax k / ρmin k
/-- Definitional unfolding of `mdRhoBarMax`. -/
lemma mdRhoBarMax_def {K : Type*} [Fintype K] [Nonempty K] (ρmin ρmax : K → ℝ) :
    mdRhoBarMax ρmin ρmax = Finset.univ.sup' Finset.univ_nonempty fun k ↦ ρmax k / ρmin k := rfl

/-- Maximum duration fluctuation ratio `max_{k ∈ K} (dmax k / dmin k)`. -/
noncomputable def mdDBarMax {K : Type*} [Fintype K] [Nonempty K] (dmin dmax : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ dmax k / dmin k
/-- Definitional unfolding of `mdDBarMax`. -/
lemma mdDBarMax_def {K : Type*} [Fintype K] [Nonempty K] (dmin dmax : K → ℝ) :
    mdDBarMax dmin dmax = Finset.univ.sup' Finset.univ_nonempty fun k ↦ dmax k / dmin k := rfl

/-- Maximum total-demand fluctuation `max_{k ∈ K} ξmax k`. -/
noncomputable def mdXiMax {K : Type*} [Fintype K] [Nonempty K] (ξmax : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty ξmax
/-- Definitional unfolding of `mdXiMax`. -/
lemma mdXiMax_def {K : Type*} [Fintype K] [Nonempty K] (ξmax : K → ℝ) :
    mdXiMax ξmax = Finset.univ.sup' Finset.univ_nonempty ξmax := rfl

/-- Maximum exponential scaling parameter `max_{k ∈ K} mdGamma ρmin ρmax dmin dmax ξmax k`. -/
noncomputable def mdGammaMax {K : Type*} [Fintype K] [Nonempty K]
    (ρmin ρmax dmin dmax ξmax : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (mdGamma ρmin ρmax dmin dmax ξmax)
/-- Definitional unfolding of `mdGammaMax`. -/
lemma mdGammaMax_def {K : Type*} [Fintype K] [Nonempty K] (ρmin ρmax dmin dmax ξmax : K → ℝ) :
    mdGammaMax ρmin ρmax dmin dmax ξmax =
      Finset.univ.sup' Finset.univ_nonempty (mdGamma ρmin ρmax dmin dmax ξmax) := rfl

/-- Multiplicative price update factor `μ_{nkm} = exp(w_{nkm} * γ_k / C_{km})`. -/
noncomputable def mdMu {K : Type*} {M : K → Type*} {N : ℕ} (C : (k : K) → M k → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (n : Fin N) (k : K) (m : M k) : ℝ :=
  Real.exp (w n k m * mdGamma ρmin ρmax dmin dmax ξmax k / C k m)
/-- Definitional unfolding of `mdMu`. -/
lemma mdMu_def {K : Type*} {M : K → Type*} {N : ℕ} (C : (k : K) → M k → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (n : Fin N) (k : K) (m : M k) : mdMu C w ρmin ρmax dmin dmax ξmax n k m =
      Real.exp (w n k m * mdGamma ρmin ρmax dmin dmax ξmax k / C k m) := rfl

/-- Additive price update increment `β_{nkm} = ρmin_k * (μ_{nkm} - 1)`. -/
noncomputable def mdBeta {K : Type*} {M : K → Type*} {N : ℕ} (C : (k : K) → M k → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (n : Fin N) (k : K) (m : M k) : ℝ :=
  ρmin k * (mdMu C w ρmin ρmax dmin dmax ξmax n k m - 1)
/-- Definitional unfolding of `mdBeta`. -/
lemma mdBeta_def {K : Type*} {M : K → Type*} {N : ℕ} (C : (k : K) → M k → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (n : Fin N) (k : K) (m : M k) : mdBeta C w ρmin ρmax dmin dmax ξmax n k m =
      ρmin k * (mdMu C w ρmin ρmax dmin dmax ξmax n k m - 1) := rfl

/-- Algorithm state `(x, u, p)` for the multi-dimensional multiple knapsack primal-dual
algorithm. -/
@[ext]
structure MdOmkdState (N : ℕ) (K : Type*) (M : K → Type*) where
  /-- Assignment variables `x_{nk}`. -/
  x : Fin N → K → ℝ
  /-- Request utility dual variables `u_n`. -/
  u : Fin N → ℝ
  /-- Time-slot price dual variables `p_{kmt}`. -/
  p : (k : K) → M k → ℤ → ℝ

/-- Initial zero state `(0, 0, 0)` of the primal-dual algorithm. -/
def mdOmkdInitState (N : ℕ) (K : Type*) (M : K → Type*) : MdOmkdState N K M :=
  { x := 0, u := 0, p := 0 }
/-- Definitional unfolding of `mdOmkdInitState`. -/
lemma mdOmkdInitState_def (N : ℕ) (K : Type*) (M : K → Type*) :
    mdOmkdInitState N K M = { x := 0, u := 0, p := 0 } := rfl
@[simp, grind =] lemma mdOmkdInitState_x (N : ℕ) (K : Type*) (M : K → Type*) (n : Fin N) (k : K) :
    (mdOmkdInitState N K M).x n k = 0 := rfl
@[simp, grind =] lemma mdOmkdInitState_u (N : ℕ) (K : Type*) (M : K → Type*) (n : Fin N) :
    (mdOmkdInitState N K M).u n = 0 := rfl
@[simp, grind =] lemma mdOmkdInitState_p (N : ℕ) (K : Type*) (M : K → Type*)
    (k : K) (m : M k) (t : ℤ) : (mdOmkdInitState N K M).p k m t = 0 := rfl

/-- Reduced profit `v_{nk} - ∑ m, ∑ t ∈ slotInterval (s n k m) (d n k m), w_{nkm} * p_{kmt}`. -/
def mdReducedProfit {K : Type*} {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ}
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (p : (k : K) → M k → ℤ → ℝ) (n : Fin N) (k : K) : ℝ :=
  v n k - ∑ m : M k, ∑ t ∈ slotInterval (s n k m) (d n k m), w n k m * p k m t
/-- Definitional unfolding of `mdReducedProfit`. -/
lemma mdReducedProfit_def {K : Type*} {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ}
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (p : (k : K) → M k → ℤ → ℝ) (n : Fin N) (k : K) :
    mdReducedProfit v w s d p n k =
      v n k - ∑ m : M k, ∑ t ∈ slotInterval (s n k m) (d n k m), w n k m * p k m t := rfl

/-- Resource `k*` maximizing the reduced profit of request `n` under prices `p`. -/
noncomputable def alg4ChoiceK {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (v : Fin N → K → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (p : (k : K) → M k → ℤ → ℝ) (n : Fin N) : K :=
  argmaxFinset (mdReducedProfit v w s d p n)
/-- Definitional unfolding of `alg4ChoiceK`. -/
lemma alg4ChoiceK_def {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (v : Fin N → K → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (p : (k : K) → M k → ℤ → ℝ) (n : Fin N) :
    alg4ChoiceK v w s d p n = argmaxFinset (mdReducedProfit v w s d p n) := rfl

/-- Maximum reduced profit `v_{nk*} - ∑ m, ∑ t, w_{nk*m} * p_{k*mt}` for request `n`. -/
noncomputable def alg4Margin {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (v : Fin N → K → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (p : (k : K) → M k → ℤ → ℝ) (n : Fin N) : ℝ :=
  mdReducedProfit v w s d p n (alg4ChoiceK v w s d p n)
/-- Definitional unfolding of `alg4Margin`. -/
lemma alg4Margin_def {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (v : Fin N → K → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (p : (k : K) → M k → ℤ → ℝ) (n : Fin N) :
    alg4Margin v w s d p n = mdReducedProfit v w s d p n (alg4ChoiceK v w s d p n) := rfl

/-- Single online step of Algorithm 4 upon arrival of request `n`. -/
noncomputable def alg4Step {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (n : Fin N) (st : MdOmkdState N K M) : MdOmkdState N K M :=
  @dite _ (0 < alg4Margin v w s d st.p n) (Classical.propDecidable _) (fun _ ↦
    { x := fun n' k ↦ @dite _ (n' = n) (Classical.propDecidable _) (fun _ ↦
        @dite _ (k = alg4ChoiceK v w s d st.p n) (Classical.propDecidable _)
          (fun _ ↦ 1) (fun _ ↦ 0)) (fun _ ↦ st.x n' k)
      u := fun n' ↦ @dite _ (n' = n) (Classical.propDecidable _)
        (fun _ ↦ alg4Margin v w s d st.p n) (fun _ ↦ st.u n')
      p := fun k m t ↦ @dite _ (k = alg4ChoiceK v w s d st.p n) (Classical.propDecidable _)
        (fun hk ↦ if t ∈ slotInterval (s n (alg4ChoiceK v w s d st.p n) (hk ▸ m))
            (d n (alg4ChoiceK v w s d st.p n) (hk ▸ m)) then
          mdMu C w ρmin ρmax dmin dmax ξmax n (alg4ChoiceK v w s d st.p n) (hk ▸ m) *
            st.p (alg4ChoiceK v w s d st.p n) (hk ▸ m) t +
          mdBeta C w ρmin ρmax dmin dmax ξmax n (alg4ChoiceK v w s d st.p n) (hk ▸ m)
        else st.p (alg4ChoiceK v w s d st.p n) (hk ▸ m) t) (fun _ ↦ st.p k m t) }) (fun _ ↦ st)
/-- Definitional unfolding of `alg4Step`. -/
lemma alg4Step_def {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (n : Fin N) (st : MdOmkdState N K M) : alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st =
      @dite _ (0 < alg4Margin v w s d st.p n) (Classical.propDecidable _) (fun _ ↦
        { x := fun n' k ↦ @dite _ (n' = n) (Classical.propDecidable _) (fun _ ↦
            @dite _ (k = alg4ChoiceK v w s d st.p n) (Classical.propDecidable _)
              (fun _ ↦ 1) (fun _ ↦ 0)) (fun _ ↦ st.x n' k)
          u := fun n' ↦ @dite _ (n' = n) (Classical.propDecidable _)
            (fun _ ↦ alg4Margin v w s d st.p n) (fun _ ↦ st.u n')
          p := fun k m t ↦ @dite _ (k = alg4ChoiceK v w s d st.p n) (Classical.propDecidable _)
            (fun hk ↦ if t ∈ slotInterval (s n (alg4ChoiceK v w s d st.p n) (hk ▸ m))
                (d n (alg4ChoiceK v w s d st.p n) (hk ▸ m)) then
              mdMu C w ρmin ρmax dmin dmax ξmax n (alg4ChoiceK v w s d st.p n) (hk ▸ m) *
                st.p (alg4ChoiceK v w s d st.p n) (hk ▸ m) t +
              mdBeta C w ρmin ρmax dmin dmax ξmax n (alg4ChoiceK v w s d st.p n) (hk ▸ m)
            else st.p (alg4ChoiceK v w s d st.p n) (hk ▸ m) t)
            (fun _ ↦ st.p k m t) }) (fun _ ↦ st) := rfl

/-- State of Algorithm 4 after processing the first `step` requests. -/
noncomputable def alg4RunUpTo {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ) : ℕ → MdOmkdState N K M
  | 0 => mdOmkdInitState N K M
  | step + 1 => @dite _ (step < N) (Classical.propDecidable _)
      (fun h ↦ alg4Step C v w s d ρmin ρmax dmin dmax ξmax ⟨step, h⟩
        (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step))
      (fun _ ↦ alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step)
/-- Definitional unfolding of `alg4RunUpTo` at step `0`. -/
lemma alg4RunUpTo_zero {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ) :
    alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax 0 = mdOmkdInitState N K M := rfl
/-- Definitional unfolding of `alg4RunUpTo` at step `step + 1` for `step < N`. -/
lemma alg4RunUpTo_succ_of_lt {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    {step : ℕ} (h : step < N) : alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax (step + 1) =
      alg4Step C v w s d ρmin ρmax dmin dmax ξmax ⟨step, h⟩
        (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step) := by rw [alg4RunUpTo]; split_ifs; rfl

/-- Final state of Algorithm 4. -/
noncomputable def alg4Run {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ) : MdOmkdState N K M :=
  alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax N
/-- Definitional unfolding of `alg4Run`. -/
lemma alg4Run_def {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ) :
    alg4Run C v w s d ρmin ρmax dmin dmax ξmax =
      alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax N := rfl

/-- Primal assignment vector `x` generated by Algorithm 4. -/
noncomputable def alg4Primal {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ) : Fin N → K → ℝ :=
  (alg4Run C v w s d ρmin ρmax dmin dmax ξmax).x
/-- Definitional unfolding of `alg4Primal`. -/
lemma alg4Primal_def {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ) :
    alg4Primal C v w s d ρmin ρmax dmin dmax ξmax =
      (alg4Run C v w s d ρmin ρmax dmin dmax ξmax).x := rfl

/-- Dual request utility vector `u` generated by Algorithm 4. -/
noncomputable def alg4DualU {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ) : Fin N → ℝ :=
  (alg4Run C v w s d ρmin ρmax dmin dmax ξmax).u
/-- Definitional unfolding of `alg4DualU`. -/
lemma alg4DualU_def {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ) :
    alg4DualU C v w s d ρmin ρmax dmin dmax ξmax =
      (alg4Run C v w s d ρmin ρmax dmin dmax ξmax).u := rfl

/-- Dual time-slot price vector `p` generated by Algorithm 4. -/
noncomputable def alg4DualP {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ) :
    (k : K) → M k → ℤ → ℝ :=
  (alg4Run C v w s d ρmin ρmax dmin dmax ξmax).p
/-- Definitional unfolding of `alg4DualP`. -/
lemma alg4DualP_def {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ} (C : (k : K) → M k → ℝ)
    (v : Fin N → K → ℝ) (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ) :
    alg4DualP C v w s d ρmin ρmax dmin dmax ξmax =
      (alg4Run C v w s d ρmin ρmax dmin dmax ξmax).p := rfl

/-! ### Step Invariants, Dual Feasibility, Objective Bounds, and Primal Feasibility -/

private lemma mdGamma_ge_two_log_six {K : Type*} (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (hρmin : ∀ k, 0 < ρmin k) (hρ : ∀ k, ρmin k ≤ ρmax k) (hdmin : ∀ k, 0 < dmin k)
    (hd : ∀ k, dmin k ≤ dmax k) (hξ : ∀ k, 1 ≤ ξmax k) (k : K) :
    2 * Real.log 6 ≤ mdGamma ρmin ρmax dmin dmax ξmax k := by
  have h1 : 1 ≤ ρmax k / ρmin k := (one_le_div (hρmin k)).mpr (hρ k)
  have h2 : 1 ≤ dmax k / dmin k := (one_le_div (hdmin k)).mpr (hd k)
  have h3 : 1 ≤ ξmax k := hξ k; have h12 : 1 ≤ (ρmax k / ρmin k) * (dmax k / dmin k) := by nlinarith
  have harg : 6 ≤ 4 * (ρmax k / ρmin k) * (dmax k / dmin k) * ξmax k + 2 := by nlinarith
  rw [mdGamma_def]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) harg) (by norm_num)

private lemma mdGamma_pos {K : Type*} (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (hρmin : ∀ k, 0 < ρmin k) (hρ : ∀ k, ρmin k ≤ ρmax k) (hdmin : ∀ k, 0 < dmin k)
    (hd : ∀ k, dmin k ≤ dmax k) (hξ : ∀ k, 1 ≤ ξmax k) (k : K) :
    0 < mdGamma ρmin ρmax dmin dmax ξmax k := by
  linarith [mdGamma_ge_two_log_six ρmin ρmax dmin dmax ξmax hρmin hρ hdmin hd hξ k,
    Real.log_pos (by norm_num : (1 : ℝ) < 6)]

private lemma mdGamma_div_log_two_gt_one {K : Type*} (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (hρmin : ∀ k, 0 < ρmin k) (hρ : ∀ k, ρmin k ≤ ρmax k) (hdmin : ∀ k, 0 < dmin k)
    (hd : ∀ k, dmin k ≤ dmax k) (hξ : ∀ k, 1 ≤ ξmax k) (k : K) :
    1 < mdGamma ρmin ρmax dmin dmax ξmax k / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); rw [one_lt_div hlog2]
  linarith [mdGamma_ge_two_log_six ρmin ρmax dmin dmax ξmax hρmin hρ hdmin hd hξ k,
    Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 6)]

section PrivateHelpers

variable {K : Type*} [Fintype K] [Nonempty K] {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ}
  {C : (k : K) → M k → ℝ} {v : Fin N → K → ℝ} {w : Fin N → (k : K) → M k → ℝ}
  {s : Fin N → (k : K) → M k → ℤ} {d : Fin N → (k : K) → M k → ℕ}
  {ρmin ρmax dmin dmax ξmax : K → ℝ}

private lemma mdReducedProfit_le_alg4Margin (p : (k : K) → M k → ℤ → ℝ) (n : Fin N) (k : K) :
    mdReducedProfit v w s d p n k ≤ alg4Margin v w s d p n := by
  rw [alg4Margin_def, alg4ChoiceK_def]; exact le_argmaxFinset (mdReducedProfit v w s d p n) k

private lemma alg4RunUpTo_succ_of_not_lt {step : ℕ} (h : ¬ step < N) :
    alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax (step + 1) =
      alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step := by rw [alg4RunUpTo]; split_ifs; rfl

private lemma alg4Step_of_nonpos {n : Fin N} {st : MdOmkdState N K M}
    (hnonpos : ¬ (0 < alg4Margin v w s d st.p n)) :
    alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st = st := by rw [alg4Step_def]; split_ifs; rfl

private lemma alg4Step_x_ne {n n' : Fin N} (hne : n' ≠ n) (k : K) (st : MdOmkdState N K M) :
    (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st).x n' k = st.x n' k := by
  rw [alg4Step_def]; split_ifs <;> dsimp only; split_ifs <;> first | contradiction | rfl

private lemma alg4Step_x_self_choice {n : Fin N} {st : MdOmkdState N K M}
    (hpos : 0 < alg4Margin v w s d st.p n) :
    (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st).x n (alg4ChoiceK v w s d st.p n) = 1 := by
  rw [alg4Step_def]; split_ifs; dsimp only; split_ifs <;> first | contradiction | rfl

private lemma alg4Step_x_self_ne {n : Fin N} {k : K} {st : MdOmkdState N K M}
    (hpos : 0 < alg4Margin v w s d st.p n) (hne : k ≠ alg4ChoiceK v w s d st.p n) :
    (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st).x n k = 0 := by
  rw [alg4Step_def]; split_ifs; dsimp only; split_ifs <;> first | contradiction | rfl

private lemma alg4Step_u_ne {n n' : Fin N} (hne : n' ≠ n) (st : MdOmkdState N K M) :
    (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st).u n' = st.u n' := by
  rw [alg4Step_def]; split_ifs <;> dsimp only; split_ifs <;> first | contradiction | rfl

private lemma alg4Step_u_self {n : Fin N} {st : MdOmkdState N K M}
    (hpos : 0 < alg4Margin v w s d st.p n) :
    (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st).u n = alg4Margin v w s d st.p n := by
  rw [alg4Step_def]; split_ifs; dsimp only; split_ifs <;> first | contradiction | rfl

private lemma alg4Step_p_ne {n : Fin N} {k : K} {st : MdOmkdState N K M}
    (hne : k ≠ alg4ChoiceK v w s d st.p n) (m : M k) (t : ℤ) :
    (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st).p k m t = st.p k m t := by
  rw [alg4Step_def]; split_ifs <;> dsimp only; split_ifs <;>
    first | exact False.elim (hne ‹_›) | rfl

private lemma alg4Step_p_choice_mem {n : Fin N} {st : MdOmkdState N K M}
    (hpos : 0 < alg4Margin v w s d st.p n) (m : M (alg4ChoiceK v w s d st.p n)) (t : ℤ)
    (ht : t ∈ slotInterval (s n (alg4ChoiceK v w s d st.p n) m)
      (d n (alg4ChoiceK v w s d st.p n) m)) :
    (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st).p (alg4ChoiceK v w s d st.p n) m t =
      mdMu C w ρmin ρmax dmin dmax ξmax n (alg4ChoiceK v w s d st.p n) m *
          st.p (alg4ChoiceK v w s d st.p n) m t +
        mdBeta C w ρmin ρmax dmin dmax ξmax n (alg4ChoiceK v w s d st.p n) m := by
  rw [alg4Step_def]; split_ifs; dsimp only; split_ifs
  · cases ‹alg4ChoiceK v w s d st.p n = alg4ChoiceK v w s d st.p n›; rfl
  · contradiction

private lemma alg4Step_p_choice_not_mem {n : Fin N} {st : MdOmkdState N K M}
    (hpos : 0 < alg4Margin v w s d st.p n) (m : M (alg4ChoiceK v w s d st.p n)) (t : ℤ)
    (ht : t ∉ slotInterval (s n (alg4ChoiceK v w s d st.p n) m)
      (d n (alg4ChoiceK v w s d st.p n) m)) :
    (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st).p (alg4ChoiceK v w s d st.p n) m t =
      st.p (alg4ChoiceK v w s d st.p n) m t := by
  rw [alg4Step_def]; split_ifs; dsimp only; split_ifs <;> first | contradiction | rfl

private lemma alg4RunUpTo_x_of_le {step : ℕ} {n : Fin N} (hle : step ≤ n.1) (k : K) :
    (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).x n k = 0 := by
  induction step with
  | zero => rw [alg4RunUpTo_zero, mdOmkdInitState_x]
  | succ step ih =>
      by_cases hlt : step < N
      · rw [alg4RunUpTo_succ_of_lt (h := hlt), alg4Step_x_ne (fun h ↦ by subst h; simp at hle)]
        exact ih (by omega)
      · rw [alg4RunUpTo_succ_of_not_lt hlt]; exact ih (by omega)

private lemma alg4RunUpTo_u_of_le {step : ℕ} {n : Fin N} (hle : step ≤ n.1) :
    (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).u n = 0 := by
  induction step with
  | zero => rw [alg4RunUpTo_zero, mdOmkdInitState_u]
  | succ step ih =>
      by_cases hlt : step < N
      · rw [alg4RunUpTo_succ_of_lt (h := hlt), alg4Step_u_ne (fun h ↦ by subst h; simp at hle)]
        exact ih (by omega)
      · rw [alg4RunUpTo_succ_of_not_lt hlt]; exact ih (by omega)

private lemma alg4RunUpTo_x_stable {step : ℕ} {n : Fin N} (hlt : n.1 < step) (k : K) :
    (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).x n k =
      (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax (n.1 + 1)).x n k := by
  induction step with
  | zero => omega
  | succ step ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
      · rfl
      · by_cases hN : step < N
        · rw [alg4RunUpTo_succ_of_lt (h := hN), alg4Step_x_ne (fun h ↦ by subst h; simp at hlt')]
          exact ih hlt'
        · rw [alg4RunUpTo_succ_of_not_lt hN]; exact ih hlt'

private lemma alg4RunUpTo_u_stable {step : ℕ} {n : Fin N} (hlt : n.1 < step) :
    (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).u n =
      (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax (n.1 + 1)).u n := by
  induction step with
  | zero => omega
  | succ step ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
      · rfl
      · by_cases hN : step < N
        · rw [alg4RunUpTo_succ_of_lt (h := hN), alg4Step_u_ne (fun h ↦ by subst h; simp at hlt')]
          exact ih hlt'
        · rw [alg4RunUpTo_succ_of_not_lt hN]; exact ih hlt'

private lemma alg4RunUpTo_x_binary_and_row (step : ℕ) :
    (∀ n k, (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).x n k = 0 ∨
      (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).x n k = 1) ∧
    (∀ n, ∑ k : K, (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).x n k ≤ 1) := by
  classical
  induction step with
  | zero => refine ⟨fun _ _ ↦ Or.inl rfl, fun n ↦ by simp [alg4RunUpTo_zero]⟩
  | succ step ih =>
      rcases ih with ⟨ih_bin, ih_row⟩; by_cases hN : step < N
      · rw [alg4RunUpTo_succ_of_lt (h := hN)]
        set st := alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step
        let n₀ : Fin N := ⟨step, hN⟩; by_cases hpos : 0 < alg4Margin v w s d st.p n₀
        · refine ⟨fun n k ↦ ?_, fun n ↦ ?_⟩
          · by_cases hn : n = n₀
            · rw [hn]; by_cases hk : k = alg4ChoiceK v w s d st.p n₀
              · rw [hk]; exact Or.inr (alg4Step_x_self_choice hpos)
              · exact Or.inl (alg4Step_x_self_ne hpos hk)
            · rw [alg4Step_x_ne hn]; exact ih_bin n k
          · by_cases hn : n = n₀
            · rw [hn]; have hsum : (∑ k : K,
                  (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n₀ st).x n₀ k) = 1 := by
                rw [Finset.sum_eq_single (alg4ChoiceK v w s d st.p n₀)]
                · exact alg4Step_x_self_choice hpos
                · intro k _ hk; exact alg4Step_x_self_ne hpos hk
                · intro hm; exact False.elim (hm (Finset.mem_univ _))
              exact hsum.le
            · have hsum : (∑ k : K, (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n₀ st).x n k) =
                  ∑ k : K, st.x n k := Finset.sum_congr rfl fun k _ ↦ alg4Step_x_ne hn k st
              rw [hsum]; exact ih_row n
        · rw [alg4Step_of_nonpos hpos]; exact ⟨ih_bin, ih_row⟩
      · rw [alg4RunUpTo_succ_of_not_lt hN]; exact ⟨ih_bin, ih_row⟩

private lemma alg4Step_p_le (hC : ∀ k m, 0 ≤ C k m) (hw : ∀ n k m, 0 ≤ w n k m)
    (hρmin : ∀ k, 0 < ρmin k) (hρ : ∀ k, ρmin k ≤ ρmax k) (hdmin : ∀ k, 0 < dmin k)
    (hd : ∀ k, dmin k ≤ dmax k) (hξ : ∀ k, 1 ≤ ξmax k) (n₀ : Fin N) (st : MdOmkdState N K M)
    (hp : ∀ k m t, 0 ≤ st.p k m t) (k : K) (m : M k) (t : ℤ) :
    st.p k m t ≤ (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n₀ st).p k m t := by
  by_cases hpos : 0 < alg4Margin v w s d st.p n₀
  · by_cases hk : k = alg4ChoiceK v w s d st.p n₀
    · subst hk; by_cases ht : t ∈ slotInterval (s n₀ _ m) (d n₀ _ m)
      · rw [alg4Step_p_choice_mem hpos m t ht, mdMu_def, mdBeta_def]
        have hγ := mdGamma_pos ρmin ρmax dmin dmax ξmax hρmin hρ hdmin hd hξ
          (alg4ChoiceK v w s d st.p n₀)
        by_cases hC0 : C _ m = 0
        · simp [hC0, mdMu_def]
        · exact le_exp_update (hp _ m t) (hw n₀ _ m) hγ.le
            (lt_of_le_of_ne (hC _ m) (Ne.symm hC0)) (hρmin _).le
      · rw [alg4Step_p_choice_not_mem hpos m t ht]
    · rw [alg4Step_p_ne hk]
  · rw [alg4Step_of_nonpos hpos]

private lemma alg4RunUpTo_p_nonneg_and_mono (hC : ∀ k m, 0 ≤ C k m)
    (hw : ∀ n k m, 0 ≤ w n k m) (hρmin : ∀ k, 0 < ρmin k) (hρ : ∀ k, ρmin k ≤ ρmax k)
    (hdmin : ∀ k, 0 < dmin k) (hd : ∀ k, dmin k ≤ dmax k) (hξ : ∀ k, 1 ≤ ξmax k) :
    (∀ step k m t, 0 ≤ (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).p k m t) ∧
    (∀ step₁ step₂, step₁ ≤ step₂ → ∀ k m t,
      (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step₁).p k m t ≤
        (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step₂).p k m t) := by
  have hp_nn : ∀ step k m t,
      0 ≤ (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).p k m t := by
    intro step; induction step with
    | zero => intro _ _ _; rw [alg4RunUpTo_zero, mdOmkdInitState_p]
    | succ step ih =>
        intro k m t; by_cases hN : step < N
        · rw [alg4RunUpTo_succ_of_lt (h := hN)]
          exact (ih k m t).trans (alg4Step_p_le hC hw hρmin hρ hdmin hd hξ ⟨step, hN⟩ _ ih k m t)
        · rw [alg4RunUpTo_succ_of_not_lt hN]; exact ih k m t
  refine ⟨hp_nn, fun step₁ step₂ hle k m t ↦ ?_⟩
  induction step₂ with
  | zero => exact (by omega : step₁ = 0) ▸ le_rfl
  | succ step₂ ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · refine (ih (Nat.lt_succ_iff.mp hlt)).trans ?_; by_cases hN : step₂ < N
        · rw [alg4RunUpTo_succ_of_lt (h := hN)]
          exact alg4Step_p_le hC hw hρmin hρ hdmin hd hξ ⟨step₂, hN⟩ _ (hp_nn step₂) k m t
        · rw [alg4RunUpTo_succ_of_not_lt hN]

private lemma alg4RunUpTo_u_nonneg (step : ℕ) (n : Fin N) :
    0 ≤ (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).u n := by
  induction step with
  | zero => rw [alg4RunUpTo_zero, mdOmkdInitState_u]
  | succ step ih =>
      by_cases hN : step < N
      · rw [alg4RunUpTo_succ_of_lt (h := hN)]
        set st := alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step
        let n₀ : Fin N := ⟨step, hN⟩; by_cases hn : n = n₀
        · rcases hn with rfl; by_cases hpos : 0 < alg4Margin v w s d st.p n₀
          · rw [alg4Step_u_self hpos]; exact hpos.le
          · rw [alg4Step_of_nonpos hpos]; exact ih
        · rw [alg4Step_u_ne hn]; exact ih
      · rw [alg4RunUpTo_succ_of_not_lt hN]; exact ih

private lemma alg4Step_utilization_choice (n₀ : Fin N) (st : MdOmkdState N K M)
    (hpos : 0 < alg4Margin v w s d st.p n₀) (hst0 : ∀ k', st.x n₀ k' = 0)
    (m : M (alg4ChoiceK v w s d st.p n₀)) (t : ℤ) :
    mdOmkdUtilization w s d (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n₀ st).x
        (alg4ChoiceK v w s d st.p n₀) m t =
      mdOmkdUtilization w s d st.x (alg4ChoiceK v w s d st.p n₀) m t +
        if t ∈ slotInterval (s n₀ (alg4ChoiceK v w s d st.p n₀) m)
            (d n₀ (alg4ChoiceK v w s d st.p n₀) m) then
          w n₀ (alg4ChoiceK v w s d st.p n₀) m else 0 := by
  rw [mdOmkdUtilization_def, mdOmkdUtilization_def]
  have hdiff : ∀ n : Fin N,
      (if t ∈ slotInterval (s n (alg4ChoiceK v w s d st.p n₀) m)
          (d n (alg4ChoiceK v w s d st.p n₀) m) then
        w n (alg4ChoiceK v w s d st.p n₀) m *
          (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n₀ st).x n
            (alg4ChoiceK v w s d st.p n₀) else 0) =
      (if t ∈ slotInterval (s n (alg4ChoiceK v w s d st.p n₀) m)
          (d n (alg4ChoiceK v w s d st.p n₀) m) then
        w n (alg4ChoiceK v w s d st.p n₀) m * st.x n (alg4ChoiceK v w s d st.p n₀) else 0) +
        (if n = n₀ then
          (if t ∈ slotInterval (s n₀ (alg4ChoiceK v w s d st.p n₀) m)
              (d n₀ (alg4ChoiceK v w s d st.p n₀) m) then
            w n₀ (alg4ChoiceK v w s d st.p n₀) m else 0) else 0) := by
    intro n; by_cases hn : n = n₀
    · rcases hn with rfl; rw [hst0 _, alg4Step_x_self_choice hpos, mul_zero, mul_one]
      split_ifs <;> first | contradiction | ring
    · rw [alg4Step_x_ne hn]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun n _ ↦ hdiff n, Finset.sum_add_distrib]
  congr 1; rw [Finset.sum_eq_single n₀]
  · split_ifs <;> first | contradiction | rfl
  · intro n _ hn; split_ifs <;> first | contradiction | rfl
  · intro hm; exact False.elim (hm (Finset.mem_univ n₀))

private lemma alg4Step_utilization_ne (n₀ : Fin N) (st : MdOmkdState N K M)
    (hpos : 0 < alg4Margin v w s d st.p n₀) (hst0 : ∀ k', st.x n₀ k' = 0)
    {k : K} (hk : k ≠ alg4ChoiceK v w s d st.p n₀) (m : M k) (t : ℤ) :
    mdOmkdUtilization w s d (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n₀ st).x k m t =
      mdOmkdUtilization w s d st.x k m t := by
  rw [mdOmkdUtilization_def, mdOmkdUtilization_def]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n = n₀
  · rcases hn with rfl; rw [hst0 k, alg4Step_x_self_ne hpos hk]
  · rw [alg4Step_x_ne hn]

private lemma alg4RunUpTo_price_invariant (step : ℕ) (k : K) (m : M k) (t : ℤ) :
    (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).p k m t =
      ρmin k * (Real.exp (mdGamma ρmin ρmax dmin dmax ξmax k *
        mdOmkdUtilization w s d
          (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).x k m t / C k m) - 1) := by
  induction step with
  | zero =>
      have hutil0 : mdOmkdUtilization w s d (mdOmkdInitState N K M).x k m t = 0 := by
        simp [mdOmkdUtilization_def]
      rw [alg4RunUpTo_zero, mdOmkdInitState_p, hutil0]; simp
  | succ step ih =>
      by_cases hN : step < N
      · rw [alg4RunUpTo_succ_of_lt (h := hN)]
        set st := alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step
        let n₀ : Fin N := ⟨step, hN⟩; by_cases hpos : 0 < alg4Margin v w s d st.p n₀
        · by_cases hk : k = alg4ChoiceK v w s d st.p n₀
          · subst hk
            have hutil := alg4Step_utilization_choice (C := C) (ρmin := ρmin) (ρmax := ρmax)
              (dmin := dmin) (dmax := dmax) (ξmax := ξmax) n₀ st hpos
              (alg4RunUpTo_x_of_le le_rfl) m t
            by_cases ht : t ∈ slotInterval (s n₀ _ m) (d n₀ _ m)
            · rw [alg4Step_p_choice_mem hpos m t ht, hutil]; split_ifs
              rw [ih, mdMu_def, mdBeta_def]; by_cases hC0 : C _ m = 0
              · simp [hC0, mdMu_def]
              · exact exp_update_invariant _ _ _ _ _ hC0
            · rw [alg4Step_p_choice_not_mem hpos m t ht, hutil]; split_ifs; rw [add_zero, ih]
          · rw [alg4Step_p_ne hk, alg4Step_utilization_ne n₀ st hpos
              (alg4RunUpTo_x_of_le le_rfl) hk m t, ih]
        · rw [alg4Step_of_nonpos hpos]; exact ih
      · rw [alg4RunUpTo_succ_of_not_lt hN]; exact ih

private lemma alg4Step_primal_obj_diff (n : Fin N) (st : MdOmkdState N K M)
    (hpos : 0 < alg4Margin v w s d st.p n) (hst_x : ∀ k, st.x n k = 0) :
    mdOmkdPrimalObj v (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st).x -
      mdOmkdPrimalObj v st.x = v n (alg4ChoiceK v w s d st.p n) := by
  classical
  set kStar := alg4ChoiceK v w s d st.p n
  set st' := alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st
  rw [mdOmkdPrimalObj_def, mdOmkdPrimalObj_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single n]
  · have h0 : (∑ k : K, v n k * st.x n k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hst_x k, mul_zero]
    have h1 : (∑ k : K, v n k * st'.x n k) = v n kStar := by
      rw [Finset.sum_eq_single kStar]
      · rw [alg4Step_x_self_choice hpos, mul_one]
      · intro k _ hk; rw [alg4Step_x_self_ne hpos hk, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ kStar))
    rw [h1, h0, sub_zero]
  · intro n' _ hn'; have heq : (∑ k : K, v n' k * st'.x n' k) = ∑ k : K, v n' k * st.x n' k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [alg4Step_x_ne hn' k st]
    rw [heq, sub_self]
  · intro hm; exact False.elim (hm (Finset.mem_univ n))

private lemma alg4Step_dual_p_diff (T : Finset ℤ)
    (hsub : ∀ n' k m, slotInterval (s n' k m) (d n' k m) ⊆ T)
    (n : Fin N) (st : MdOmkdState N K M) (hpos : 0 < alg4Margin v w s d st.p n) :
    (∑ k : K, ∑ m : M k, ∑ t ∈ T,
      C k m * (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st).p k m t) -
      (∑ k : K, ∑ m : M k, ∑ t ∈ T, C k m * st.p k m t) =
      (∑ m : M (alg4ChoiceK v w s d st.p n),
        (C (alg4ChoiceK v w s d st.p n) m *
          (mdMu C w ρmin ρmax dmin dmax ξmax n (alg4ChoiceK v w s d st.p n) m - 1)) *
          (∑ t ∈ slotInterval (s n (alg4ChoiceK v w s d st.p n) m)
            (d n (alg4ChoiceK v w s d st.p n) m), st.p (alg4ChoiceK v w s d st.p n) m t)) +
      ∑ m : M (alg4ChoiceK v w s d st.p n),
        C (alg4ChoiceK v w s d st.p n) m *
          mdBeta C w ρmin ρmax dmin dmax ξmax n (alg4ChoiceK v w s d st.p n) m *
          (d n (alg4ChoiceK v w s d st.p n) m : ℝ) := by
  classical
  set kStar := alg4ChoiceK v w s d st.p n
  set st' := alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single kStar, ← Finset.sum_add_distrib]
  · rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; set Tslot := slotInterval (s n kStar m) (d n kStar m)
    have hsub_eq : (∑ t ∈ T, (C kStar m * st'.p kStar m t - C kStar m * st.p kStar m t)) =
        ∑ t ∈ Tslot, (C kStar m * st'.p kStar m t - C kStar m * st.p kStar m t) := by
      refine (Finset.sum_subset (hsub n kStar m) fun t _ ht ↦ ?_).symm
      rw [alg4Step_p_choice_not_mem hpos m t ht, sub_self]
    rw [hsub_eq]
    have hterm : ∀ t ∈ Tslot, C kStar m * st'.p kStar m t - C kStar m * st.p kStar m t =
        (C kStar m * (mdMu C w ρmin ρmax dmin dmax ξmax n kStar m - 1)) * st.p kStar m t +
          C kStar m * mdBeta C w ρmin ρmax dmin dmax ξmax n kStar m := fun t ht ↦ by
      rw [alg4Step_p_choice_mem hpos m t ht]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, card_slotInterval]; ring
  · intro k _ hk; have heq : (∑ m : M k, ∑ t ∈ T, C k m * st'.p k m t) =
        ∑ m : M k, ∑ t ∈ T, C k m * st.p k m t := Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun t _ ↦ by rw [alg4Step_p_ne hk m t]
    rw [heq, sub_self]
  · intro hm; exact False.elim (hm (Finset.mem_univ kStar))

end PrivateHelpers

/-- Dual feasibility and exact exponential price invariant of Algorithm 4 (Lemma 13). -/
theorem alg4_dual_feasible_and_price {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ}
    (T : Finset ℤ) (C : (k : K) → M k → ℝ) (v : Fin N → K → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (hC : ∀ k m, 0 ≤ C k m) (hw : ∀ n k m, 0 ≤ w n k m)
    (hρmin : ∀ k, 0 < ρmin k) (hρ : ∀ k, ρmin k ≤ ρmax k)
    (hdmin : ∀ k, 0 < dmin k) (hd : ∀ k, dmin k ≤ dmax k) (hξ : ∀ k, 1 ≤ ξmax k) :
    IsMdOmkdDualFeasible T v w s d
      (alg4DualU C v w s d ρmin ρmax dmin dmax ξmax)
      (alg4DualP C v w s d ρmin ρmax dmin dmax ξmax) ∧
    ∀ k m (t : ℤ), alg4DualP C v w s d ρmin ρmax dmin dmax ξmax k m t =
      ρmin k * (Real.exp (mdGamma ρmin ρmax dmin dmax ξmax k *
        mdOmkdUtilization w s d
          (alg4Primal C v w s d ρmin ρmax dmin dmax ξmax) k m t / C k m) - 1) := by
  obtain ⟨hp_nn, hp_mono⟩ := alg4RunUpTo_p_nonneg_and_mono (C := C) (v := v) (w := w)
    (s := s) (d := d) (ρmin := ρmin) (ρmax := ρmax) (dmin := dmin) (dmax := dmax)
    (ξmax := ξmax) hC hw hρmin hρ hdmin hd hξ
  refine ⟨⟨fun n ↦ ?_, fun k m t _ ↦ ?_, fun n k ↦ ?_⟩, fun k m t ↦ ?_⟩
  · rw [alg4DualU_def, alg4Run_def]; exact alg4RunUpTo_u_nonneg N n
  · rw [alg4DualP_def, alg4Run_def]; exact hp_nn N k m t
  · rw [alg4DualU_def, alg4DualP_def, alg4Run_def]
    set st := alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax n.1
    set st' := alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax (n.1 + 1)
    have hst' : st' = alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st :=
      alg4RunUpTo_succ_of_lt C v w s d ρmin ρmax dmin dmax ξmax n.2
    have hu_eq : (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax N).u n = st'.u n :=
      alg4RunUpTo_u_stable n.2
    have hmargin_le :
        v n k - ∑ m : M k, ∑ t ∈ slotInterval (s n k m) (d n k m), w n k m * st.p k m t ≤
          st'.u n := by
      have hmax := mdReducedProfit_le_alg4Margin (v := v) (w := w) (s := s) (d := d) st.p n k
      rw [mdReducedProfit_def] at hmax; by_cases hpos : 0 < alg4Margin v w s d st.p n
      · rw [hst', alg4Step_u_self hpos]; exact hmax
      · have hle0 : alg4Margin v w s d st.p n ≤ 0 := not_lt.mp hpos
        have hu0 : st'.u n = 0 := by
          rw [hst', alg4Step_of_nonpos hpos]; exact alg4RunUpTo_u_of_le le_rfl
        linarith
    have hp_sum_le : (∑ m : M k, ∑ t ∈ slotInterval (s n k m) (d n k m), w n k m * st.p k m t) ≤
        ∑ m : M k, ∑ t ∈ slotInterval (s n k m) (d n k m),
          w n k m * (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax N).p k m t :=
      Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_left (hp_mono n.1 N n.2.le k m t) (hw n k m)
    linarith
  · rw [alg4DualP_def, alg4Primal_def, alg4Run_def]; exact alg4RunUpTo_price_invariant N k m t

/-- Per-step primal and dual objective change of Algorithm 4 (Lemma 14). -/
theorem alg4_step_objective_change {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ}
    (T : Finset ℤ) (C : (k : K) → M k → ℝ) (v : Fin N → K → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (ε : (k : K) → M k → ℝ) (hC : ∀ k m, 0 ≤ C k m) (hw : ∀ n' k m, 0 ≤ w n' k m)
    (hsub : ∀ n' k m, slotInterval (s n' k m) (d n' k m) ⊆ T)
    (hρmin : ∀ k, 0 < ρmin k) (hρ : ∀ k, ρmin k ≤ ρmax k)
    (hv_lo : ∀ n' k, ρmin k * (∑ m : M k, w n' k m * (d n' k m : ℝ)) ≤ v n' k)
    (hdmin : ∀ k, 0 < dmin k) (hd : ∀ k, dmin k ≤ dmax k) (hξ : ∀ k, 1 ≤ ξmax k)
    (hwε : ∀ n' k m, w n' k m ≤ ε k m)
    (hε : ∀ k m, ε k m ≤ C k m * Real.log 2 / mdGamma ρmin ρmax dmin dmax ξmax k) (n : Fin N) :
    let st := alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax n.1
    let st' := alg4Step C v w s d ρmin ρmax dmin dmax ξmax n st
    (¬ (0 < alg4Margin v w s d st.p n) → mdOmkdPrimalObj v st'.x = mdOmkdPrimalObj v st.x ∧
      mdOmkdDualObj M T C st'.u st'.p = mdOmkdDualObj M T C st.u st.p) ∧
    (0 < alg4Margin v w s d st.p n →
      let kStar := alg4ChoiceK v w s d st.p n; let γ := mdGamma ρmin ρmax dmin dmax ξmax kStar
      mdOmkdPrimalObj v st'.x - mdOmkdPrimalObj v st.x = v n kStar ∧ 0 < v n kStar ∧
      mdOmkdDualObj M T C st'.u st'.p - mdOmkdDualObj M T C st.u st.p ≤
        (2 * γ / Real.log 2) * (mdOmkdPrimalObj v st'.x - mdOmkdPrimalObj v st.x) ∧
      (mdOmkdDualObj M T C st'.u st'.p - mdOmkdDualObj M T C st.u st.p) /
        (mdOmkdPrimalObj v st'.x - mdOmkdPrimalObj v st.x) ≤ 2 * γ / Real.log 2) := by
  classical
  intro st st'; refine ⟨fun hnonpos ↦ ?_, fun hpos ↦ ?_⟩
  · have hst' : st' = st := alg4Step_of_nonpos hnonpos; rw [hst']; exact ⟨rfl, rfl⟩
  · set kStar := alg4ChoiceK v w s d st.p n; set γ := mdGamma ρmin ρmax dmin dmax ξmax kStar
    have hp_nn := (alg4RunUpTo_p_nonneg_and_mono (C := C) (v := v) (w := w) (s := s) (d := d)
      (ρmin := ρmin) (ρmax := ρmax) (dmin := dmin) (dmax := dmax) (ξmax := ξmax)
      hC hw hρmin hρ hdmin hd hξ).1 n.1
    have hγ_pos := mdGamma_pos ρmin ρmax dmin dmax ξmax hρmin hρ hdmin hd hξ kStar
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hγ_gt1 := mdGamma_div_log_two_gt_one ρmin ρmax dmin dmax ξmax hρmin hρ hdmin hd hξ kStar
    have hP_diff : mdOmkdPrimalObj v st'.x - mdOmkdPrimalObj v st.x = v n kStar :=
      alg4Step_primal_obj_diff n st hpos (alg4RunUpTo_x_of_le le_rfl)
    have hwp_nn : 0 ≤ ∑ m : M kStar, ∑ t ∈ slotInterval (s n kStar m) (d n kStar m),
        w n kStar m * st.p kStar m t := Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw n kStar m) (hp_nn kStar m t)
    have hwp_lt : (∑ m : M kStar, ∑ t ∈ slotInterval (s n kStar m) (d n kStar m),
        w n kStar m * st.p kStar m t) < v n kStar := by
      have hm : 0 < alg4Margin v w s d st.p n := hpos
      rw [alg4Margin_def, mdReducedProfit_def] at hm
      change 0 < v n kStar - ∑ m : M kStar,
        ∑ t ∈ slotInterval (s n kStar m) (d n kStar m), w n kStar m * st.p kStar m t at hm
      linarith
    have hv_pos : 0 < v n kStar := hwp_nn.trans_lt hwp_lt
    have hCmu_le : ∀ m : M kStar, C kStar m * (mdMu C w ρmin ρmax dmin dmax ξmax n kStar m - 1) ≤
        (γ / Real.log 2) * w n kStar m := by
      intro m; rw [mdMu_def]; by_cases hC0 : C kStar m = 0
      · simp only [hC0, div_zero, Real.exp_zero, sub_self, mul_zero]
        exact mul_nonneg (div_nonneg hγ_pos.le hlog2.le) (hw n kStar m)
      · have hCpos : 0 < C kStar m := lt_of_le_of_ne (hC kStar m) (Ne.symm hC0)
        have hexp := exp_div_sub_one_le (hw n kStar m) hγ_pos.le hCpos
          ((le_div_iff₀ hγ_pos).mp ((hwε n kStar m).trans (hε kStar m)))
        calc C kStar m * (Real.exp (w n kStar m * γ / C kStar m) - 1)
            ≤ C kStar m * (w n kStar m * γ / (C kStar m * Real.log 2)) :=
              mul_le_mul_of_nonneg_left hexp hCpos.le
          _ = (γ / Real.log 2) * w n kStar m := by field_simp
    have hu_diff : (∑ n' : Fin N, st'.u n') - (∑ n' : Fin N, st.u n') = v n kStar -
        ∑ m : M kStar, w n kStar m * ∑ t ∈ slotInterval (s n kStar m) (d n kStar m),
          st.p kStar m t := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single n]
      · rw [alg4Step_u_self hpos, alg4RunUpTo_u_of_le le_rfl, sub_zero,
          alg4Margin_def, mdReducedProfit_def]
        congr 1; exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
      · intro n' _ hn'; rw [alg4Step_u_ne hn' st, sub_self]
      · intro hm; exact False.elim (hm (Finset.mem_univ n))
    have hp_diff := alg4Step_dual_p_diff (C := C) (ρmin := ρmin) (ρmax := ρmax) (dmin := dmin)
      (dmax := dmax) (ξmax := ξmax) T hsub n st hpos
    have hD_le1 : mdOmkdDualObj M T C st'.u st'.p - mdOmkdDualObj M T C st.u st.p ≤
        v n kStar + (γ / Real.log 2 - 1) * (∑ m : M kStar,
          ∑ t ∈ slotInterval (s n kStar m) (d n kStar m), w n kStar m * st.p kStar m t) +
        (γ / Real.log 2) * (ρmin kStar * ∑ m : M kStar, w n kStar m * (d n kStar m : ℝ)) := by
      have hterm_le : ∀ m : M kStar,
          (C kStar m * (mdMu C w ρmin ρmax dmin dmax ξmax n kStar m - 1)) *
            (∑ t ∈ slotInterval (s n kStar m) (d n kStar m), st.p kStar m t) +
            C kStar m * mdBeta C w ρmin ρmax dmin dmax ξmax n kStar m * (d n kStar m : ℝ) -
            w n kStar m * ∑ t ∈ slotInterval (s n kStar m) (d n kStar m), st.p kStar m t ≤
          (γ / Real.log 2 - 1) *
            (w n kStar m * ∑ t ∈ slotInterval (s n kStar m) (d n kStar m), st.p kStar m t) +
            (γ / Real.log 2) * (ρmin kStar * (w n kStar m * (d n kStar m : ℝ))) := by
        intro m
        have hp_s_nn : 0 ≤ ∑ t ∈ slotInterval (s n kStar m) (d n kStar m), st.p kStar m t :=
          Finset.sum_nonneg fun t _ ↦ hp_nn kStar m t
        have h1 := mul_le_mul_of_nonneg_right (hCmu_le m) hp_s_nn
        have h2 : C kStar m * mdBeta C w ρmin ρmax dmin dmax ξmax n kStar m * (d n kStar m : ℝ) ≤
            (γ / Real.log 2) * (ρmin kStar * (w n kStar m * (d n kStar m : ℝ))) := by
          rw [mdBeta_def]; linarith [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hCmu_le m) (hρmin kStar).le)
            (Nat.cast_nonneg (d n kStar m))]
        linarith
      have hsum_le := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hterm_le m
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
      have hwp_sum_eq : (∑ m : M kStar, w n kStar m *
          ∑ t ∈ slotInterval (s n kStar m) (d n kStar m), st.p kStar m t) =
          ∑ m : M kStar, ∑ t ∈ slotInterval (s n kStar m) (d n kStar m),
            w n kStar m * st.p kStar m t := Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
      rw [mdOmkdDualObj_def, mdOmkdDualObj_def, ← hwp_sum_eq]; linarith
    have hD_le2 : mdOmkdDualObj M T C st'.u st'.p - mdOmkdDualObj M T C st.u st.p ≤
        (2 * γ / Real.log 2) * (mdOmkdPrimalObj v st'.x - mdOmkdPrimalObj v st.x) := by
      have hterm_wp := mul_le_mul_of_nonneg_left hwp_lt.le (by linarith : 0 ≤ γ / Real.log 2 - 1)
      have hterm_wd := mul_le_mul_of_nonneg_left (hv_lo n kStar) (div_nonneg hγ_pos.le hlog2.le)
      rw [hP_diff]
      calc mdOmkdDualObj M T C st'.u st'.p - mdOmkdDualObj M T C st.u st.p
          ≤ v n kStar + (γ / Real.log 2 - 1) * v n kStar + (γ / Real.log 2) * v n kStar := by
            linarith
        _ = (2 * γ / Real.log 2) * v n kStar := by ring
    refine ⟨hP_diff, hv_pos, hD_le2, ?_⟩; rw [div_le_iff₀ (hP_diff ▸ hv_pos)]; exact hD_le2

/-- Binary integral primal feasibility of Algorithm 4 (Lemma 15). -/
theorem alg4_primal_feasible {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ}
    (T : Finset ℤ) (C : (k : K) → M k → ℝ) (v : Fin N → K → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (ε : (k : K) → M k → ℝ) (hC : ∀ k m, 0 ≤ C k m) (hw : ∀ n k m, 0 ≤ w n k m)
    (hρmin : ∀ k, 0 < ρmin k) (hρ : ∀ k, ρmin k ≤ ρmax k)
    (hv_hi : ∀ n k, v n k ≤ ρmax k * (∑ m : M k, w n k m * (d n k m : ℝ)))
    (hdmin : ∀ k, 0 < dmin k) (hd : ∀ k, dmin k ≤ dmax k)
    (hd_bounds : ∀ n k m, dmin k ≤ (d n k m : ℝ) ∧ (d n k m : ℝ) ≤ dmax k)
    (hξ_ge : ∀ k, 1 ≤ ξmax k)
    (hξ_bound : ∀ n k m, 0 < w n k m → ∑ m' : M k, w n k m' ≤ ξmax k * w n k m)
    (hwε : ∀ n k m, w n k m ≤ ε k m)
    (hε : ∀ k m, ε k m ≤ C k m * Real.log 2 / mdGamma ρmin ρmax dmin dmax ξmax k) :
    IsMdOmkdIPFeasible T C w s d (alg4Primal C v w s d ρmin ρmax dmin dmax ξmax) := by
  classical
  set x := alg4Primal C v w s d ρmin ρmax dmin dmax ξmax
  obtain ⟨hx_bin, hx_row⟩ := alg4RunUpTo_x_binary_and_row (C := C) (v := v) (w := w) (s := s)
    (d := d) (ρmin := ρmin) (ρmax := ρmax) (dmin := dmin) (dmax := dmax) (ξmax := ξmax) N
  change ∀ n k, x n k = 0 ∨ x n k = 1 at hx_bin
  have hx_nn : ∀ n k, 0 ≤ x n k := fun n k ↦ by
    rcases hx_bin n k with h0 | h1 <;> [rw [h0]; (rw [h1]; norm_num)]
  refine ⟨⟨hx_nn, hx_row, fun kStar mStar t₀ _ ↦ ?_⟩, hx_bin⟩; by_contra hviol
  have hgt_C : C kStar mStar < mdOmkdUtilization w s d x kStar mStar t₀ := not_le.mp hviol
  set γ := mdGamma ρmin ρmax dmin dmax ξmax kStar
  have hγ_pos := mdGamma_pos ρmin ρmax dmin dmax ξmax hρmin hρ hdmin hd hξ_ge kStar
  have hC_pos : 0 < C kStar mStar := by
    by_contra hC_le; have hC0 : C kStar mStar = 0 := le_antisymm (not_lt.mp hC_le) (hC kStar mStar)
    have hutil0 : mdOmkdUtilization w s d x kStar mStar t₀ = 0 := by
      rw [mdOmkdUtilization_def]; refine Finset.sum_eq_zero fun n _ ↦ ?_; split_ifs
      · have hw0 : w n kStar mStar = 0 := le_antisymm
          ((hwε n kStar mStar).trans ((hε kStar mStar).trans_eq (by simp [hC0]))) (hw n kStar mStar)
        rw [hw0, zero_mul]
      · rfl
    linarith
  let I : Finset (Fin N) := Finset.univ.filter fun n : Fin N ↦
    x n kStar = 1 ∧ t₀ ∈ slotInterval (s n kStar mStar) (d n kStar mStar)
  have hsum_I : mdOmkdUtilization w s d x kStar mStar t₀ = ∑ n ∈ I, w n kStar mStar := by
    rw [mdOmkdUtilization_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases hx_bin n kStar with h0 | h1 <;> [simp [h0]; simp [h1]]
  obtain ⟨J, T₀, hJI, _, ht₀_T₀, hhalf_J, hsub_T₀, hcard_T₀⟩ :=
    exists_half_overlap_finset_of_sum_gt I (fun n ↦ s n kStar mStar) (fun n ↦ d n kStar mStar)
      (fun n ↦ w n kStar mStar) t₀ (C kStar mStar) (dmin kStar) (hC kStar mStar)
      (fun n hn ↦ (Finset.mem_filter.mp hn).2.2)
      (fun n _ ↦ (hd_bounds n kStar mStar).1) (hsum_I ▸ hgt_C)
  let Jpos : Finset (Fin N) := J.filter fun n : Fin N ↦ 0 < w n kStar mStar
  have hsum_Jpos : ∑ n ∈ Jpos, w n kStar mStar = ∑ n ∈ J, w n kStar mStar := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hpos <;> [rfl; exact (le_antisymm (not_lt.mp hpos) (hw n kStar mStar)).symm]
  have hhalf_Jpos : C kStar mStar / 2 < ∑ n ∈ Jpos, w n kStar mStar := hsum_Jpos ▸ hhalf_J
  have hJpos_ne : Jpos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hhalf_Jpos
    linarith [hC kStar mStar]
  set n₀ : Fin N := Jpos.max' hJpos_ne; have hn₀_Jpos : n₀ ∈ Jpos := Jpos.max'_mem hJpos_ne
  have hn₀_pos : 0 < w n₀ kStar mStar := (Finset.mem_filter.mp hn₀_Jpos).2
  have hn₀_J : n₀ ∈ J := (Finset.mem_filter.mp hn₀_Jpos).1
  have hn₀_x1 : x n₀ kStar = 1 := (Finset.mem_filter.mp (hJI hn₀_J)).2.1
  have hT₀_sub : T₀ ⊆ slotInterval (s n₀ kStar mStar) (d n₀ kStar mStar) :=
    fun t ht ↦ hsub_T₀ n₀ hn₀_J t ht
  set st₀ := alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax n₀.1
  have hn₀_adm : 0 < alg4Margin v w s d st₀.p n₀ ∧ alg4ChoiceK v w s d st₀.p n₀ = kStar := by
    have hx_eq : x n₀ kStar =
        (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n₀ st₀).x n₀ kStar := by
      have hst := alg4RunUpTo_x_stable (C := C) (v := v) (w := w) (s := s) (d := d)
        (ρmin := ρmin) (ρmax := ρmax) (dmin := dmin) (dmax := dmax) (ξmax := ξmax) n₀.2 kStar
      have hsucc := alg4RunUpTo_succ_of_lt C v w s d ρmin ρmax dmin dmax ξmax n₀.2
      change (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax N).x n₀ kStar =
        (alg4Step C v w s d ρmin ρmax dmin dmax ξmax n₀ st₀).x n₀ kStar; rw [hst, hsucc]
    by_cases hpos : 0 < alg4Margin v w s d st₀.p n₀
    · refine ⟨hpos, ?_⟩; by_contra hne
      linarith [alg4Step_x_self_ne (C := C) (ρmin := ρmin) (ρmax := ρmax)
        (dmin := dmin) (dmax := dmax) (ξmax := ξmax) hpos (Ne.symm hne)]
    · have hst0 := alg4Step_of_nonpos (C := C) (ρmin := ρmin) (ρmax := ρmax)
        (dmin := dmin) (dmax := dmax) (ξmax := ξmax) hpos
      have hx0 : st₀.x n₀ kStar = 0 := alg4RunUpTo_x_of_le le_rfl kStar
      rw [hst0, hx0] at hx_eq; linarith
  have hz_gt : ∀ t ∈ T₀, C kStar mStar / 2 - C kStar mStar * Real.log 2 / γ <
      mdOmkdUtilization w s d st₀.x kStar mStar t := by
    intro t ht
    have hutil_ge : ∑ n ∈ Jpos.erase n₀, w n kStar mStar ≤
        mdOmkdUtilization w s d st₀.x kStar mStar t := by
      rw [mdOmkdUtilization_def]
      have hterm_eq : ∀ n ∈ Jpos.erase n₀, w n kStar mStar =
          if t ∈ slotInterval (s n kStar mStar) (d n kStar mStar) then
            w n kStar mStar * st₀.x n kStar else 0 := by
        intro n hn; have hn_Jpos := (Finset.mem_erase.mp hn).2
        have hn_J := (Finset.mem_filter.mp hn_Jpos).1
        have hn_x1 := (Finset.mem_filter.mp (hJI hn_J)).2.1
        have hn_lt : n.1 < n₀.1 :=
          lt_of_le_of_ne (Jpos.le_max' n hn_Jpos) (Fin.val_ne_of_ne (Finset.mem_erase.mp hn).1)
        have hst_x1 : st₀.x n kStar = 1 := by
          have h1 := alg4RunUpTo_x_stable (C := C) (v := v) (w := w) (s := s) (d := d)
            (ρmin := ρmin) (ρmax := ρmax) (dmin := dmin) (dmax := dmax) (ξmax := ξmax)
            (hn_lt.trans n₀.2) kStar
          have h2 := alg4RunUpTo_x_stable (C := C) (v := v) (w := w) (s := s) (d := d)
            (ρmin := ρmin) (ρmax := ρmax) (dmin := dmin) (dmax := dmax) (ξmax := ξmax)
            hn_lt kStar
          change (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax N).x n kStar = 1 at hn_x1
          rw [h1] at hn_x1; exact h2.trans hn_x1
        split_ifs with ht_mem
        · rw [hst_x1, mul_one]
        · exact False.elim (ht_mem (hsub_T₀ n hn_J t ht))
      rw [Finset.sum_congr rfl hterm_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun n _ _ ↦ ?_; split_ifs
      · rcases (alg4RunUpTo_x_binary_and_row (C := C) (v := v) (w := w) (s := s) (d := d)
          (ρmin := ρmin) (ρmax := ρmax) (dmin := dmin) (dmax := dmax)
          (ξmax := ξmax) n₀.1).1 n kStar with h0 | h1
        · rw [h0, mul_zero]
        · rw [h1, mul_one]; exact hw n kStar mStar
      · exact le_rfl
    have herase := Finset.sum_erase_eq_sub hn₀_Jpos (f := fun n ↦ w n kStar mStar)
    have hw_ub : w n₀ kStar mStar ≤ C kStar mStar * Real.log 2 / γ :=
      (hwε n₀ kStar mStar).trans (hε kStar mStar)
    linarith
  have hp_nn_st₀ := (alg4RunUpTo_p_nonneg_and_mono (C := C) (v := v) (w := w) (s := s) (d := d)
    (ρmin := ρmin) (ρmax := ρmax) (dmin := dmin) (dmax := dmax) (ξmax := ξmax)
    hC hw hρmin hρ hdmin hd hξ_ge).1 n₀.1 kStar
  have hp_eq_st₀ : ∀ t, st₀.p kStar mStar t = ρmin kStar * (Real.exp (γ *
      mdOmkdUtilization w s d st₀.x kStar mStar t / C kStar mStar) - 1) :=
    alg4RunUpTo_price_invariant n₀.1 kStar mStar
  let Mval : ℝ := (ρmax kStar / ρmin kStar) * (dmax kStar / dmin kStar) * ξmax kStar
  have hMval_pos : 0 < Mval := by
    have h1 := div_pos (lt_of_lt_of_le (hρmin kStar) (hρ kStar)) (hρmin kStar)
    have h2 := div_pos (lt_of_lt_of_le (hdmin kStar) (hd kStar)) (hdmin kStar)
    have h3 := lt_of_lt_of_le zero_lt_one (hξ_ge kStar); positivity
  have hγ_eq : Real.exp (γ / 2 - Real.log 2) - 1 = 2 * Mval := by
    rw [show γ = 2 * Real.log (4 * Mval + 2) by simp only [γ, Mval, mdGamma_def]; ring_nf]
    exact exp_half_gamma_mmd_sub_one_eq Mval (by positivity)
  have hsum_p_gt : ρmax kStar * dmax kStar * ξmax kStar <
      ∑ t ∈ slotInterval (s n₀ kStar mStar) (d n₀ kStar mStar), st₀.p kStar mStar t := by
    have hraw := sum_price_gt_of_overlap ht₀_T₀ hT₀_sub (fun t _ ↦ hp_nn_st₀ mStar t)
      hp_eq_st₀ hz_gt hcard_T₀ hγ_eq (hρmin kStar) hγ_pos hC_pos hMval_pos
    have hprod_eq : ρmin kStar * dmin kStar * Mval = ρmax kStar * dmax kStar * ξmax kStar := by
      have hρne := (hρmin kStar).ne'; have hdne := (hdmin kStar).ne'; simp only [Mval]; field_simp
    rwa [hprod_eq] at hraw
  have hv_le_prod : v n₀ kStar ≤ ρmax kStar * dmax kStar * ξmax kStar * w n₀ kStar mStar := by
    have hρmax_nn := ((hρmin kStar).le).trans (hρ kStar)
    have hdmax_nn := ((hdmin kStar).le).trans (hd kStar)
    have hwd_le : (∑ m : M kStar, w n₀ kStar m * (d n₀ kStar m : ℝ)) ≤
        dmax kStar * ∑ m : M kStar, w n₀ kStar m := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦
        (mul_le_mul_of_nonneg_left (hd_bounds n₀ kStar m).2 (hw n₀ kStar m)).trans_eq (mul_comm _ _)
    calc v n₀ kStar ≤ ρmax kStar * ∑ m : M kStar, w n₀ kStar m * (d n₀ kStar m : ℝ) :=
          hv_hi n₀ kStar
      _ ≤ ρmax kStar * (dmax kStar * ∑ m : M kStar, w n₀ kStar m) :=
          mul_le_mul_of_nonneg_left hwd_le hρmax_nn
      _ ≤ ρmax kStar * (dmax kStar * (ξmax kStar * w n₀ kStar mStar)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hξ_bound n₀ kStar mStar hn₀_pos) hdmax_nn) hρmax_nn
      _ = ρmax kStar * dmax kStar * ξmax kStar * w n₀ kStar mStar := by ring
  have hv_lt_mstar : v n₀ kStar < ∑ t ∈ slotInterval (s n₀ kStar mStar) (d n₀ kStar mStar),
      w n₀ kStar mStar * st₀.p kStar mStar t := by
    have hmul := mul_lt_mul_of_pos_left hsum_p_gt hn₀_pos; rw [Finset.mul_sum] at hmul; linarith
  have hv_lt_all : v n₀ kStar < ∑ m : M kStar,
      ∑ t ∈ slotInterval (s n₀ kStar m) (d n₀ kStar m), w n₀ kStar m * st₀.p kStar m t :=
    hv_lt_mstar.trans_le <| Finset.single_le_sum
      (f := fun m : M kStar ↦ ∑ t ∈ slotInterval (s n₀ kStar m) (d n₀ kStar m),
        w n₀ kStar m * st₀.p kStar m t)
      (fun m _ ↦ Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw n₀ kStar m) (hp_nn_st₀ m t))
      (Finset.mem_univ mStar)
  have hmargin_pos := hn₀_adm.1
  rw [alg4Margin_def, hn₀_adm.2, mdReducedProfit_def] at hmargin_pos; linarith

private lemma two_mdGamma_div_log_two_le {K : Type*} [Fintype K] [Nonempty K]
    (ρmin ρmax dmin dmax ξmax : K → ℝ) (hρmin : ∀ k, 0 < ρmin k) (hρ : ∀ k, ρmin k ≤ ρmax k)
    (hdmin : ∀ k, 0 < dmin k) (hd : ∀ k, dmin k ≤ dmax k) (hξ : ∀ k, 1 ≤ ξmax k) (k : K) :
    2 * mdGamma ρmin ρmax dmin dmax ξmax k / Real.log 2 ≤
      4 * Real.log (4 * mdRhoBarMax ρmin ρmax * mdDBarMax dmin dmax * mdXiMax ξmax + 2) /
        Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1_pos := div_pos (lt_of_lt_of_le (hρmin k) (hρ k)) (hρmin k)
  have h2_pos := div_pos (lt_of_lt_of_le (hdmin k) (hd k)) (hdmin k)
  have h3_pos := lt_of_lt_of_le zero_lt_one (hξ k)
  have h1_le := Finset.le_sup' (fun k' ↦ ρmax k' / ρmin k') (Finset.mem_univ k)
  have h2_le := Finset.le_sup' (fun k' ↦ dmax k' / dmin k') (Finset.mem_univ k)
  have h3_le := Finset.le_sup' ξmax (Finset.mem_univ k)
  have h1_nn : 0 ≤ mdRhoBarMax ρmin ρmax := h1_pos.le.trans h1_le
  have h2_nn : 0 ≤ mdDBarMax dmin dmax := h2_pos.le.trans h2_le
  have harg_pos : 0 < 4 * (ρmax k / ρmin k) * (dmax k / dmin k) * ξmax k + 2 := by positivity
  have hp1 : 4 * (ρmax k / ρmin k) * (dmax k / dmin k) ≤
      4 * mdRhoBarMax ρmin ρmax * mdDBarMax dmin dmax := mul_le_mul
    (mul_le_mul_of_nonneg_left h1_le (by norm_num : (0 : ℝ) ≤ 4)) h2_le h2_pos.le (by positivity)
  have hp2 : 4 * (ρmax k / ρmin k) * (dmax k / dmin k) * ξmax k ≤
      4 * mdRhoBarMax ρmin ρmax * mdDBarMax dmin dmax * mdXiMax ξmax :=
    mul_le_mul hp1 h3_le h3_pos.le (by positivity)
  have hlog_le := Real.log_le_log harg_pos (by linarith : 4 * (ρmax k / ρmin k) *
    (dmax k / dmin k) * ξmax k + 2 ≤
      4 * mdRhoBarMax ρmin ρmax * mdDBarMax dmin dmax * mdXiMax ξmax + 2)
  rw [mdGamma_def]
  calc 2 * (2 * Real.log (4 * (ρmax k / ρmin k) * (dmax k / dmin k) * ξmax k + 2)) / Real.log 2
      = 4 * Real.log (4 * (ρmax k / ρmin k) * (dmax k / dmin k) * ξmax k + 2) / Real.log 2 := by
        ring
    _ ≤ 4 * Real.log (4 * mdRhoBarMax ρmin ρmax * mdDBarMax dmin dmax * mdXiMax ξmax + 2) /
          Real.log 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) hlog2.le

private lemma one_le_mdProd {K : Type*} [Fintype K] [Nonempty K]
    (ρmin ρmax dmin dmax ξmax : K → ℝ) (hρmin : ∀ k, 0 < ρmin k) (hρ : ∀ k, ρmin k ≤ ρmax k)
    (hdmin : ∀ k, 0 < dmin k) (hd : ∀ k, dmin k ≤ dmax k) (hξ : ∀ k, 1 ≤ ξmax k) :
    1 ≤ mdRhoBarMax ρmin ρmax * mdXiMax ξmax * mdDBarMax dmin dmax := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have h1 : 1 ≤ mdRhoBarMax ρmin ρmax := ((one_le_div (hρmin k₀)).mpr (hρ k₀)).trans
    (Finset.le_sup' (fun k' ↦ ρmax k' / ρmin k') (Finset.mem_univ k₀))
  have h2 : 1 ≤ mdDBarMax dmin dmax := ((one_le_div (hdmin k₀)).mpr (hd k₀)).trans
    (Finset.le_sup' (fun k' ↦ dmax k' / dmin k') (Finset.mem_univ k₀))
  have h3 : 1 ≤ mdXiMax ξmax := (hξ k₀).trans (Finset.le_sup' ξmax (Finset.mem_univ k₀))
  have h13 : 1 ≤ mdRhoBarMax ρmin ρmax * mdXiMax ξmax := by nlinarith
  nlinarith

private lemma alg4Primal_obj_nonneg {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ}
    (T : Finset ℤ) (C : (k : K) → M k → ℝ) (v : Fin N → K → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (hw : ∀ n k m, 0 ≤ w n k m) (hρmin : ∀ k, 0 < ρmin k)
    (hv_lo : ∀ n k, ρmin k * (∑ m : M k, w n k m * (d n k m : ℝ)) ≤ v n k)
    (hip : IsMdOmkdIPFeasible T C w s d (alg4Primal C v w s d ρmin ρmax dmin dmax ξmax)) :
    0 ≤ mdOmkdPrimalObj v (alg4Primal C v w s d ρmin ρmax dmin dmax ξmax) := by
  rw [mdOmkdPrimalObj_def]; refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
  have hv_nn : 0 ≤ v n k := (mul_nonneg (hρmin k).le
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hw n k m) (Nat.cast_nonneg _))).trans (hv_lo n k)
  exact mul_nonneg hv_nn (hip.1.1 n k)

/-- Theorem 3: Algorithm 4 outputs an integer-feasible solution for `(P^mmd)` and achieves
competitive ratio `4 * log(4 * ρbarMax * dbarMax * ξMax + 2) / log 2 ≤
(4 * log 6 / log 2) * (1 + log(ρbarMax * ξMax * dbarMax))`. -/
theorem thm_4 {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ}
    (T : Finset ℤ) (C : (k : K) → M k → ℝ) (v : Fin N → K → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (ε : (k : K) → M k → ℝ) (hC : ∀ k m, 0 ≤ C k m) (hw : ∀ n k m, 0 ≤ w n k m)
    (hsub : ∀ n k m, slotInterval (s n k m) (d n k m) ⊆ T)
    (hρmin : ∀ k, 0 < ρmin k) (hρ : ∀ k, ρmin k ≤ ρmax k)
    (hv : ∀ n k, ρmin k * (∑ m : M k, w n k m * (d n k m : ℝ)) ≤ v n k ∧
      v n k ≤ ρmax k * (∑ m : M k, w n k m * (d n k m : ℝ)))
    (hdmin : ∀ k, 0 < dmin k) (hd : ∀ k, dmin k ≤ dmax k)
    (hd_bounds : ∀ n k m, dmin k ≤ (d n k m : ℝ) ∧ (d n k m : ℝ) ≤ dmax k)
    (hξ_ge : ∀ k, 1 ≤ ξmax k)
    (hξ_bound : ∀ n k m, 0 < w n k m → ∑ m' : M k, w n k m' ≤ ξmax k * w n k m)
    (hA3 : ∀ n k m, w n k m ≤ ε k m ∧ ε k m ≤ C k m)
    (hε : ∀ k m, ε k m ≤ C k m * Real.log 2 / mdGamma ρmin ρmax dmin dmax ξmax k) :
    IsMdOmkdIPFeasible T C w s d (alg4Primal C v w s d ρmin ρmax dmin dmax ξmax) ∧
      ∀ xStar : Fin N → K → ℝ, IsMdOmkdPrimalFeasible T C w s d xStar →
        mdOmkdPrimalObj v xStar ≤
          (4 * Real.log (4 * mdRhoBarMax ρmin ρmax * mdDBarMax dmin dmax * mdXiMax ξmax + 2) /
            Real.log 2) * mdOmkdPrimalObj v (alg4Primal C v w s d ρmin ρmax dmin dmax ξmax) ∧
        mdOmkdPrimalObj v xStar ≤
          ((4 * Real.log 6 / Real.log 2) *
            (1 + Real.log (mdRhoBarMax ρmin ρmax * mdXiMax ξmax * mdDBarMax dmin dmax))) *
            mdOmkdPrimalObj v (alg4Primal C v w s d ρmin ρmax dmin dmax ξmax) := by
  have hip := alg4_primal_feasible T C v w s d ρmin ρmax dmin dmax ξmax ε hC hw hρmin hρ
    (fun n k ↦ (hv n k).2) hdmin hd hd_bounds hξ_ge hξ_bound (fun n k m ↦ (hA3 n k m).1) hε
  have hdual := (alg4_dual_feasible_and_price T C v w s d ρmin ρmax dmin dmax ξmax
    hC hw hρmin hρ hdmin hd hξ_ge).1
  set α : ℝ :=
    4 * Real.log (4 * mdRhoBarMax ρmin ρmax * mdDBarMax dmin dmax * mdXiMax ξmax + 2) / Real.log 2
  have hdual_le_primal : mdOmkdDualObj M T C (alg4DualU C v w s d ρmin ρmax dmin dmax ξmax)
        (alg4DualP C v w s d ρmin ρmax dmin dmax ξmax) ≤
      α * mdOmkdPrimalObj v (alg4Primal C v w s d ρmin ρmax dmin dmax ξmax) := by
    have hind : ∀ step ≤ N,
        mdOmkdDualObj M T C (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).u
          (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).p ≤
        α * mdOmkdPrimalObj v (alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step).x := by
      intro step; induction step with
      | zero => intro _; simp [mdOmkdPrimalObj_def, mdOmkdDualObj_def, alg4RunUpTo_zero]
      | succ step ih =>
          intro hle; have hlt : step < N := hle; have ih' := ih (Nat.le_of_lt hlt)
          let n : Fin N := ⟨step, hlt⟩
          have hstep := alg4_step_objective_change T C v w s d ρmin ρmax dmin dmax ξmax ε
            hC hw hsub hρmin hρ (fun n' k ↦ (hv n' k).1) hdmin hd hξ_ge
            (fun n' k m ↦ (hA3 n' k m).1) hε n
          rw [alg4RunUpTo_succ_of_lt (h := hlt)]
          set st := alg4RunUpTo C v w s d ρmin ρmax dmin dmax ξmax step
          by_cases hpos : 0 < alg4Margin v w s d st.p n
          · obtain ⟨_, _, hD_le, _⟩ := hstep.2 hpos
            have hγ_le := two_mdGamma_div_log_two_le ρmin ρmax dmin dmax ξmax
              hρmin hρ hdmin hd hξ_ge (alg4ChoiceK v w s d st.p n)
            have hD_le' := hD_le.trans (mul_le_mul_of_nonneg_right hγ_le (by linarith))
            linarith
          · obtain ⟨hP_eq, hD_eq⟩ := hstep.1 hpos; rw [hP_eq, hD_eq]; exact ih'
    simpa [alg4DualU_def, alg4DualP_def, alg4Primal_def, alg4Run_def] using hind N le_rfl
  have hprimal_nonneg := alg4Primal_obj_nonneg T C v w s d ρmin ρmax dmin dmax ξmax
    hw hρmin (fun n k ↦ (hv n k).1) hip
  refine ⟨hip, fun xStar hxStar ↦ ?_⟩
  have hcr1 : mdOmkdPrimalObj v xStar ≤
      α * mdOmkdPrimalObj v (alg4Primal C v w s d ρmin ρmax dmin dmax ξmax) :=
    (mdOmkd_weak_duality T C v w s d xStar
      (alg4DualU C v w s d ρmin ρmax dmin dmax ξmax)
      (alg4DualP C v w s d ρmin ρmax dmin dmax ξmax)
      hsub hxStar hdual).trans hdual_le_primal
  have hlog_bound := mmd_competitive_ratio_log_bound
    (one_le_mdProd ρmin ρmax dmin dmax ξmax hρmin hρ hdmin hd hξ_ge)
  have hcomm : 4 * Real.log (4 * mdRhoBarMax ρmin ρmax * mdDBarMax dmin dmax * mdXiMax ξmax + 2) /
      Real.log 2 = 4 * Real.log
        (4 * (mdRhoBarMax ρmin ρmax * mdXiMax ξmax * mdDBarMax dmin dmax) + 2) / Real.log 2 := by
    ring_nf
  have hα_le : α ≤ (4 * Real.log 6 / Real.log 2) *
      (1 + Real.log (mdRhoBarMax ρmin ρmax * mdXiMax ξmax * mdDBarMax dmin dmax)) := by
    simpa [α, hcomm] using hlog_bound
  exact ⟨hcr1, hcr1.trans (mul_le_mul_of_nonneg_right hα_le hprimal_nonneg)⟩

/-- Pure logarithmic competitive-ratio bound for Algorithm 4 when
`2 ≤ mdRhoBarMax ρmin ρmax * mdXiMax ξmax * mdDBarMax dmin dmax`. -/
theorem thm_4_pure_log {K : Type*} [Fintype K] [Nonempty K]
    {M : K → Type*} [∀ k, Fintype (M k)] {N : ℕ}
    (T : Finset ℤ) (C : (k : K) → M k → ℝ) (v : Fin N → K → ℝ)
    (w : Fin N → (k : K) → M k → ℝ) (s : Fin N → (k : K) → M k → ℤ)
    (d : Fin N → (k : K) → M k → ℕ) (ρmin ρmax dmin dmax ξmax : K → ℝ)
    (ε : (k : K) → M k → ℝ) (hC : ∀ k m, 0 ≤ C k m) (hw : ∀ n k m, 0 ≤ w n k m)
    (hsub : ∀ n k m, slotInterval (s n k m) (d n k m) ⊆ T)
    (hρmin : ∀ k, 0 < ρmin k) (hρ : ∀ k, ρmin k ≤ ρmax k)
    (hv : ∀ n k, ρmin k * (∑ m : M k, w n k m * (d n k m : ℝ)) ≤ v n k ∧
      v n k ≤ ρmax k * (∑ m : M k, w n k m * (d n k m : ℝ)))
    (hdmin : ∀ k, 0 < dmin k) (hd : ∀ k, dmin k ≤ dmax k)
    (hd_bounds : ∀ n k m, dmin k ≤ (d n k m : ℝ) ∧ (d n k m : ℝ) ≤ dmax k)
    (hξ_ge : ∀ k, 1 ≤ ξmax k)
    (hξ_bound : ∀ n k m, 0 < w n k m → ∑ m' : M k, w n k m' ≤ ξmax k * w n k m)
    (hA3 : ∀ n k m, w n k m ≤ ε k m ∧ ε k m ≤ C k m)
    (hε : ∀ k m, ε k m ≤ C k m * Real.log 2 / mdGamma ρmin ρmax dmin dmax ξmax k)
    (hge2 : 2 ≤ mdRhoBarMax ρmin ρmax * mdXiMax ξmax * mdDBarMax dmin dmax) :
    IsMdOmkdIPFeasible T C w s d (alg4Primal C v w s d ρmin ρmax dmin dmax ξmax) ∧
      ∀ xStar : Fin N → K → ℝ, IsMdOmkdPrimalFeasible T C w s d xStar →
        mdOmkdPrimalObj v xStar ≤
          ((4 * Real.log 6 / Real.log 2) * (1 / Real.log 2 + 1) *
            Real.log (mdRhoBarMax ρmin ρmax * mdXiMax ξmax * mdDBarMax dmin dmax)) *
            mdOmkdPrimalObj v (alg4Primal C v w s d ρmin ρmax dmin dmax ξmax) := by
  obtain ⟨hip, hcr⟩ := thm_4 T C v w s d ρmin ρmax dmin dmax ξmax ε
    hC hw hsub hρmin hρ hv hdmin hd hd_bounds hξ_ge hξ_bound hA3 hε
  have hprimal_nonneg := alg4Primal_obj_nonneg T C v w s d ρmin ρmax dmin dmax ξmax
    hw hρmin (fun n k ↦ (hv n k).1) hip
  have hpure := mmd_competitive_ratio_pure_log_bound hge2
  have hcomm : 4 * Real.log (4 * mdRhoBarMax ρmin ρmax * mdDBarMax dmin dmax * mdXiMax ξmax + 2) /
      Real.log 2 = 4 * Real.log
        (4 * (mdRhoBarMax ρmin ρmax * mdXiMax ξmax * mdDBarMax dmin dmax) + 2) / Real.log 2 := by
    ring_nf
  refine ⟨hip, fun xStar hxStar ↦ ?_⟩; have hcr1 := (hcr xStar hxStar).1
  rw [hcomm] at hcr1; exact hcr1.trans (mul_le_mul_of_nonneg_right hpure hprimal_nonneg)

/-! ### Non-Degenerate Intended-Domain Witness -/

private def witnessW : Fin 3 → (k : Fin 2) → (fun _ : Fin 2 ↦ Fin 2) k → ℝ
  | 0, 0, 0 => 1 | 0, 0, 1 => 2 | 0, 1, 0 => 2 | 0, 1, 1 => 1
  | 1, 0, 0 => 1 | 1, 0, 1 => 3 | 1, 1, 0 => 1 | 1, 1, 1 => 2
  | 2, 0, 0 => 2 | 2, 0, 1 => 2 | 2, 1, 0 => 1 | 2, 1, 1 => 1

private def witnessS : Fin 3 → (k : Fin 2) → (fun _ : Fin 2 ↦ Fin 2) k → ℤ
  | 0, _, _ => 0 | 1, _, _ => 1 | 2, _, _ => 2

private def witnessD : Fin 3 → (k : Fin 2) → (fun _ : Fin 2 ↦ Fin 2) k → ℕ
  | 0, _, _ => 2 | 1, _, _ => 3 | 2, _, _ => 2

private def witnessV : Fin 3 → Fin 2 → ℝ
  | 0, 0 => 12 | 0, 1 => 6 | 1, 0 => 12 | 1, 1 => 18 | 2, 0 => 12 | 2, 1 => 6

private def witnessXiMax : Fin 2 → ℝ
  | 0 => 4 | 1 => 3

private lemma witness_hε : ∀ (k : Fin 2) (_ : Fin 2), (5 : ℝ) ≤ 100 * Real.log 2 /
    mdGamma (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 3) witnessXiMax k := by
  intro k _
  have hγ_pos : 0 < mdGamma (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 3) witnessXiMax k :=
    mdGamma_pos _ _ _ _ _ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun j ↦ by fin_cases j <;> norm_num [witnessXiMax]) k
  have harg_le : 4 * ((2 : ℝ) / 1) * (3 / 2) * witnessXiMax k + 2 ≤ (2 : ℝ) ^ 6 := by
    fin_cases k <;> norm_num [witnessXiMax]
  have harg_pos : 0 < 4 * ((2 : ℝ) / 1) * (3 / 2) * witnessXiMax k + 2 := by
    fin_cases k <;> norm_num [witnessXiMax]
  have hγ_lt : mdGamma (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 3) witnessXiMax k < 10 := by
    rw [mdGamma_def]; have hlog1 := Real.log_le_log harg_pos harg_le
    have hlog64 : Real.log ((2 : ℝ) ^ 6) = 6 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith [hlog1.trans_eq hlog64, Real.log_two_lt_d9]
  have hnum : (50 : ℝ) ≤ 100 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [le_div_iff₀ hγ_pos]; linarith

/-- Concrete 3-request, 2-resource, 2-dimensional intended-domain witness with unequal dimension
weights (`1 < ξmax k`) satisfying every hypothesis of `thm_4` and `thm_4_pure_log` and achieving
strictly positive primal objective value. -/
theorem mdOmkd_nonvacuous_witness :
    ∃ (T : Finset ℤ) (C : (k : Fin 2) → (fun _ : Fin 2 ↦ Fin 2) k → ℝ) (v : Fin 3 → Fin 2 → ℝ)
      (w : Fin 3 → (k : Fin 2) → (fun _ : Fin 2 ↦ Fin 2) k → ℝ)
      (s : Fin 3 → (k : Fin 2) → (fun _ : Fin 2 ↦ Fin 2) k → ℤ)
      (d : Fin 3 → (k : Fin 2) → (fun _ : Fin 2 ↦ Fin 2) k → ℕ)
      (ρmin ρmax dmin dmax ξmax : Fin 2 → ℝ)
      (ε : (k : Fin 2) → (fun _ : Fin 2 ↦ Fin 2) k → ℝ),
      (∀ k m, 0 ≤ C k m) ∧ (∀ n k m, 0 ≤ w n k m) ∧
      (∀ n k m, slotInterval (s n k m) (d n k m) ⊆ T) ∧
      (∀ k, 0 < ρmin k) ∧ (∀ k, ρmin k ≤ ρmax k) ∧
      (∀ n k, ρmin k * (∑ m : Fin 2, w n k m * (d n k m : ℝ)) ≤ v n k ∧
        v n k ≤ ρmax k * (∑ m : Fin 2, w n k m * (d n k m : ℝ))) ∧
      (∀ k, 0 < dmin k) ∧ (∀ k, dmin k ≤ dmax k) ∧
      (∀ n k m, dmin k ≤ (d n k m : ℝ) ∧ (d n k m : ℝ) ≤ dmax k) ∧
      (∀ k, 1 < ξmax k) ∧
      (∀ n k m, 0 < w n k m → ∑ m' : Fin 2, w n k m' ≤ ξmax k * w n k m) ∧
      (∀ n k m, w n k m ≤ ε k m) ∧ (∀ k m, ε k m ≤ C k m) ∧
      (∀ k m, ε k m ≤ C k m * Real.log 2 / mdGamma ρmin ρmax dmin dmax ξmax k) ∧
      (2 ≤ mdRhoBarMax ρmin ρmax * mdXiMax ξmax * mdDBarMax dmin dmax) ∧
      0 < mdOmkdPrimalObj v (alg4Primal C v w s d ρmin ρmax dmin dmax ξmax) := by
  let T : Finset ℤ := Finset.Ico 0 6
  let C : (k : Fin 2) → (fun _ : Fin 2 ↦ Fin 2) k → ℝ := fun _ _ ↦ 100
  let ρmin : Fin 2 → ℝ := fun _ ↦ 1; let ρmax : Fin 2 → ℝ := fun _ ↦ 2
  let dmin : Fin 2 → ℝ := fun _ ↦ 2; let dmax : Fin 2 → ℝ := fun _ ↦ 3
  let ε : (k : Fin 2) → (fun _ : Fin 2 ↦ Fin 2) k → ℝ := fun _ _ ↦ 5
  have hC_nn : ∀ k m, 0 ≤ C k m := fun _ _ ↦ by norm_num [C]
  have hw_nn : ∀ n k m, 0 ≤ witnessW n k m := fun n k m ↦ by
    fin_cases n <;> fin_cases k <;> fin_cases m <;> norm_num [witnessW]
  have hρmin_pos : ∀ k, 0 < ρmin k := fun _ ↦ by norm_num [ρmin]
  have hρ_le : ∀ k, ρmin k ≤ ρmax k := fun _ ↦ by norm_num [ρmin, ρmax]
  have hv_bnd : ∀ n k, ρmin k * (∑ m : Fin 2, witnessW n k m * (witnessD n k m : ℝ)) ≤
      witnessV n k ∧ witnessV n k ≤
      ρmax k * (∑ m : Fin 2, witnessW n k m * (witnessD n k m : ℝ)) := fun n k ↦ by
    fin_cases n <;> fin_cases k <;>
      simp [Fin.sum_univ_two, witnessW, witnessD, witnessV, ρmin, ρmax] <;> norm_num
  have hdmin_pos : ∀ k, 0 < dmin k := fun _ ↦ by norm_num [dmin]
  have hd_le : ∀ k, dmin k ≤ dmax k := fun _ ↦ by norm_num [dmin, dmax]
  have hd_bnd : ∀ n k m, dmin k ≤ (witnessD n k m : ℝ) ∧ (witnessD n k m : ℝ) ≤ dmax k :=
    fun n k m ↦ by fin_cases n <;> fin_cases k <;> fin_cases m <;> norm_num [witnessD, dmin, dmax]
  have hξ_gt1 : ∀ k, 1 < witnessXiMax k := fun k ↦ by fin_cases k <;> norm_num [witnessXiMax]
  have hξ_bnd : ∀ n k m, 0 < witnessW n k m →
      ∑ m' : Fin 2, witnessW n k m' ≤ witnessXiMax k * witnessW n k m := fun n k m _ ↦ by
    fin_cases n <;> fin_cases k <;> fin_cases m <;>
      simp [Fin.sum_univ_two, witnessW, witnessXiMax] <;> norm_num
  have hwε_le : ∀ n k m, witnessW n k m ≤ ε k m := fun n k m ↦ by
    fin_cases n <;> fin_cases k <;> fin_cases m <;> norm_num [witnessW, ε]
  refine ⟨T, C, witnessV, witnessW, witnessS, witnessD, ρmin, ρmax, dmin, dmax, witnessXiMax, ε,
    hC_nn, hw_nn, ?_, hρmin_pos, hρ_le, hv_bnd, hdmin_pos, hd_le, hd_bnd, hξ_gt1, hξ_bnd,
    hwε_le, fun _ _ ↦ by norm_num [ε, C], witness_hε, ?_, ?_⟩
  · intro n k m t ht; rw [mem_slotInterval_iff] at ht; rw [Finset.mem_Ico]
    fin_cases n <;> fin_cases k <;> fin_cases m <;> norm_num [witnessS, witnessD] at ht ⊢ <;> omega
  · have h1 : 2 ≤ mdRhoBarMax ρmin ρmax := by simp [mdRhoBarMax_def, ρmin, ρmax]
    have h2 : 4 ≤ mdXiMax witnessXiMax := by simp [mdXiMax_def, witnessXiMax]
    have h3 : (3 / 2 : ℝ) ≤ mdDBarMax dmin dmax := by simp [mdDBarMax_def, dmin, dmax]
    calc (2 : ℝ) ≤ 2 * 4 * (3 / 2) := by norm_num
      _ ≤ mdRhoBarMax ρmin ρmax * mdXiMax witnessXiMax * mdDBarMax dmin dmax := by gcongr
  · have hip := alg4_primal_feasible T C witnessV witnessW witnessS witnessD ρmin ρmax dmin dmax
      witnessXiMax ε hC_nn hw_nn hρmin_pos hρ_le (fun n k ↦ (hv_bnd n k).2) hdmin_pos hd_le hd_bnd
      (fun k ↦ (hξ_gt1 k).le) hξ_bnd hwε_le witness_hε
    set st₀ := alg4RunUpTo C witnessV witnessW witnessS witnessD ρmin ρmax dmin dmax witnessXiMax 0
    have hmargin0 : 0 < alg4Margin witnessV witnessW witnessS witnessD st₀.p 0 := by
      have h0 : mdReducedProfit witnessV witnessW witnessS witnessD st₀.p 0 0 = 12 := by
        simp [mdReducedProfit_def, st₀, alg4RunUpTo_zero, witnessV]
      linarith [mdReducedProfit_le_alg4Margin (v := witnessV) (w := witnessW)
        (s := witnessS) (d := witnessD) st₀.p 0 0]
    set kStar₀ := alg4ChoiceK witnessV witnessW witnessS witnessD st₀.p 0
    have hx0_1 : alg4Primal C witnessV witnessW witnessS witnessD ρmin ρmax dmin dmax witnessXiMax
        0 kStar₀ = 1 := by
      have hst : (alg4RunUpTo C witnessV witnessW witnessS witnessD ρmin ρmax dmin dmax
          witnessXiMax 3).x 0 kStar₀ =
          (alg4RunUpTo C witnessV witnessW witnessS witnessD ρmin ρmax dmin dmax
          witnessXiMax (0 + 1)).x 0 kStar₀ :=
        alg4RunUpTo_x_stable (by decide : (0 : Fin 3).1 < 3) kStar₀
      have hsucc : alg4RunUpTo C witnessV witnessW witnessS witnessD ρmin ρmax dmin dmax
          witnessXiMax (0 + 1) =
          alg4Step C witnessV witnessW witnessS witnessD ρmin ρmax dmin dmax witnessXiMax
            ⟨0, by decide⟩ st₀ :=
        alg4RunUpTo_succ_of_lt C witnessV witnessW witnessS witnessD
          ρmin ρmax dmin dmax witnessXiMax (by decide : 0 < 3)
      rw [alg4Primal_def, alg4Run_def, hst, hsucc]; exact alg4Step_x_self_choice hmargin0
    have hv0_ge6 : ∀ k : Fin 2, (6 : ℝ) ≤ witnessV 0 k := fun k ↦ by
      fin_cases k <;> norm_num [witnessV]
    have hv0_pos : 0 < witnessV 0 kStar₀ := lt_of_lt_of_le (by norm_num) (hv0_ge6 kStar₀)
    have hterm_le : witnessV 0 kStar₀ *
        alg4Primal C witnessV witnessW witnessS witnessD ρmin ρmax dmin dmax witnessXiMax 0 kStar₀ ≤
        mdOmkdPrimalObj witnessV
          (alg4Primal C witnessV witnessW witnessS witnessD ρmin ρmax dmin dmax witnessXiMax) := by
      rw [mdOmkdPrimalObj_def]; refine (Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (by fin_cases k <;> norm_num [witnessV]) (hip.1.1 0 k))
        (Finset.mem_univ kStar₀)).trans ?_
      exact Finset.single_le_sum
        (f := fun n : Fin 3 ↦ ∑ k : Fin 2, witnessV n k *
          alg4Primal C witnessV witnessW witnessS witnessD ρmin ρmax dmin dmax witnessXiMax n k)
        (fun n _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (by fin_cases n <;> fin_cases k <;> norm_num [witnessV]) (hip.1.1 n k))
        (Finset.mem_univ (0 : Fin 3))
    rw [hx0_1, mul_one] at hterm_le; exact hv0_pos.trans_le hterm_le

end Papers.arxiv_2510_04737
