module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinith Lakshmanan, Xavier Guichet, Antonio
   Sciarretta, "Backcasting the Optimal Decisions in Transport Systems: An Example with Electric
   Vehicle Purchase Incentives", arXiv:2502.02622, https://arxiv.org/abs/2502.02622. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2502_02622.LogitAndBass

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduced-Order Fleet Model and Optimal Backcasting Control

This module formalizes the reduced-order two-age-class passenger-car fleet backcasting model
of Lakshmanan, Guichet, and Sciarretta, including its discrete-time state integration, Hamiltonian
and Euler--Lagrange adjoint dynamics, closed-form Lambert $W$ optimal control law, exact
sensitivity derivatives, monotonicity, global optimality, and existence/uniqueness of the
shooting multiplier.

## Main declarations

* `Papers.arxiv_2502_02622.reducedSales`, `reducedStock1`, `reducedEmission`,
  `reducedCumEmission`, `reducedStock2`, `reducedTotalBudget`: reduced-order dynamics and
  cumulative budget.
* `Papers.arxiv_2502_02622.reducedStock1_eq`, `reducedCumEmission_eq`,
  `reducedCumEmission_eq_weighted_sum`, `reducedStock2_step`: integrated state trajectories and
  monotonicity theorems `reducedStock1_anti_of_le`, `reducedCumEmission_anti_of_le`,
  `reducedTotalBudget_mono_of_le`.
* `Papers.arxiv_2502_02622.reducedHamiltonian`, `reducedAdjointNu`, `reducedAdjointLambda`,
  `hasDerivAt_reducedHamiltonian_stock`, `hasDerivAt_reducedHamiltonian_cumEmission`,
  `hasDerivAt_reducedHamiltonian_control`, `hasDerivAt_reducedHamiltonian_control_eq_zero_iff`:
  discrete-time Hamiltonian, Euler--Lagrange adjoint equations, and first-order stationarity.
* `Papers.arxiv_2502_02622.reducedCoeffA`, `reducedCoeffB`, `reducedCoeffC`, `reducedLambertW`,
  `reducedOptControl`, `reducedOptPolicy`: closed-form Lambert $W$ control solution and
  uniqueness `reducedOptControl_eq_iff`.
* `Papers.arxiv_2502_02622.hasDerivAt_inv_one_add_lambertW`,
  `hasDerivAt_lambertW_budget_term`, `inv_one_add_lambertW_strictAnti`,
  `lambertW_budget_term_strictMonoOn`, `reducedCumEmission_opt_eq_lambertW_sum`,
  `reducedTotalBudget_opt_eq_lambertW_sum`, `reducedCumEmission_opt_strictAnti`,
  `reducedTotalBudget_opt_strictMonoOn`: sensitivity identities, Lambert $W$ closed forms
  (`(eqn:ETlam)`/`(eqn:ITlam)`), and monotonicity in the shooting multiplier.
* `Papers.arxiv_2502_02622.reducedOptControl_isGlobalMin`, `existsUnique_shooting_nu₀`:
  global optimality among feasible policies and existence/uniqueness of the shooting parameter.

## Source correspondence

* `main.tex`, Section 2.2 (lines 164--392), equations
  `(eqn:summ)`--`(eqn:S1)`, `(cumE)`, `(eqn:N)`, `(eqn:s1_sol)`, `(eqn:cumEsol)`, `(eqn:IT)`,
  `(eqn:H)`--`(eqn:control)`, `(eqn:ETlam)`--`(eqn:ITlam)`, and the sensitivity derivatives.

## Formalization Notes

* In `(eqn:s1_sol)` (line 223), the initial-stock decay factor is written as `\eta^T S_1(t_0)`
  rather than `\eta^{T - t_0} S_1(t_0)`; they coincide when `t_0 = 0`, and
  `reducedStock1_eq` states the corrected general-`t_0` formula while `reducedStock1_eq_zero`
  captures the `t_0 = 0` special case.
* In `(eqn:cumEsol)` (line 229) and `(eqn:ETlam)` (line 346), the initial-stock factor is
  likewise written `\eta^T`, the inner sum uses `t = t_0 + 1` to `T` instead of `\tau = t_0 + 1`
  to `t`, and `(eqn:ETlam)` omits `\mathcal{E}(t_0)`; `reducedCumEmission_eq` formalizes the
  repaired double sum.
* In the adjoint solution (line 300) and `a(t)` definition (line 340), the exponent is written
  `T - t + t_0` / `T - (t - t_0)` rather than `T - t` (agreeing when `t_0 = 0`);
  `reducedAdjointLambda_closed_form` and `reducedCoeffA_eq_div` formalize the exact `T - t` form
  matching the backward Euler--Lagrange recurrence `(eqn:euler)` with `\lambda(T) = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2502_02622

open Filter Topology

/-! ### Private Finset and geometric-sum helpers -/

private lemma Icc_succ_right_eq_insert {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma notMem_Icc_succ (a b : ℕ) : b + 1 ∉ Finset.Icc a b := by
  simp

private lemma sum_Icc_succ_right {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc a (b + 1), f t =
      (∑ t ∈ Finset.Icc a b, f t) + f (b + 1) := by
  rw [Icc_succ_right_eq_insert hab, Finset.sum_insert (notMem_Icc_succ a b), add_comm]

private lemma sum_range_pow_eq_div {η : ℝ} (hη : η ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, η ^ k = (1 - η ^ n) / (1 - η) := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr hη.symm
  exact eq_div_of_mul_eq h1 (geom_sum_mul_neg η n)

private lemma sum_range_pow_pos_of_nonneg {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    0 < ∑ k ∈ Finset.range (n + 1), η ^ k := by
  rw [Finset.sum_range_succ']
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range n, η ^ (k + 1) :=
    Finset.sum_nonneg fun k _ ↦ pow_nonneg hη _
  linarith [pow_zero η]

/-! ### Part A: Reduced-order state dynamics and integration -/

/-- Annual new vehicle sales `(G t - η * G (t - 1)) / M` in the reduced-order fleet model. -/
noncomputable def reducedSales (G : ℕ → ℝ) (η M : ℝ) (t : ℕ) : ℝ :=
  (G t - η * G (t - 1)) / M

/-- Definitional unfolding of `reducedSales`. -/
theorem reducedSales_def (G : ℕ → ℝ) (η M : ℝ) (t : ℕ) :
    reducedSales G η M t = (G t - η * G (t - 1)) / M := rfl

/-- Thermal vehicle stock `S₁(t)` evolving from initial stock `S₁₀` at time `t₀`. -/
noncomputable def reducedStock1 (G : ℕ → ℝ) (η M : ℝ) (P Q R : ℕ → ℝ) (u : ℕ → ℝ)
    (t₀ : ℕ) (S₁₀ : ℝ) : ℕ → ℝ
  | 0 => S₁₀
  | t + 1 =>
      if t < t₀ then S₁₀
      else
        η * reducedStock1 G η M P Q R u t₀ S₁₀ t +
          reducedSales G η M (t + 1) *
            logitProb1 (P (t + 1)) (Q (t + 1)) (R (t + 1)) (u (t + 1))

/-- For all `t ≤ t₀`, `reducedStock1` equals the initial stock `S₁₀`. -/
theorem reducedStock1_le (G : ℕ → ℝ) (η M : ℝ) (P Q R : ℕ → ℝ) (u : ℕ → ℝ)
    (t₀ : ℕ) (S₁₀ : ℝ) {t : ℕ} (ht : t ≤ t₀) :
    reducedStock1 G η M P Q R u t₀ S₁₀ t = S₁₀ := by
  cases t with
  | zero => rfl
  | succ k =>
      simp [reducedStock1, Nat.lt_of_succ_le ht]

/-- Base value of `reducedStock1` at the initial time `t₀`. -/
@[simp, grind =]
theorem reducedStock1_base (G : ℕ → ℝ) (η M : ℝ) (P Q R : ℕ → ℝ) (u : ℕ → ℝ)
    (t₀ : ℕ) (S₁₀ : ℝ) :
    reducedStock1 G η M P Q R u t₀ S₁₀ t₀ = S₁₀ :=
  reducedStock1_le G η M P Q R u t₀ S₁₀ le_rfl

/-- One-step recurrence of `reducedStock1` for `t₀ ≤ t`. -/
@[simp, grind =]
theorem reducedStock1_step (G : ℕ → ℝ) (η M : ℝ) (P Q R : ℕ → ℝ) (u : ℕ → ℝ)
    (t₀ : ℕ) (S₁₀ : ℝ) {t : ℕ} (ht : t₀ ≤ t) :
    reducedStock1 G η M P Q R u t₀ S₁₀ (t + 1) =
      η * reducedStock1 G η M P Q R u t₀ S₁₀ t +
        reducedSales G η M (t + 1) *
          logitProb1 (P (t + 1)) (Q (t + 1)) (R (t + 1)) (u (t + 1)) := by
  simp [reducedStock1, Nat.not_lt_of_ge ht]

/-- Annual CO₂ emissions `ε₁ * M * S₁` in the reduced-order model. -/
noncomputable def reducedEmission (ε₁ M : ℝ) (S₁ : ℝ) : ℝ :=
  ε₁ * M * S₁

/-- Definitional unfolding of `reducedEmission`. -/
theorem reducedEmission_def (ε₁ M S₁ : ℝ) :
    reducedEmission ε₁ M S₁ = ε₁ * M * S₁ := rfl

/-- Cumulative CO₂ emissions evolving from `E₀` at initial time `t₀`. -/
noncomputable def reducedCumEmission (G : ℕ → ℝ) (η M ε₁ : ℝ) (P Q R u : ℕ → ℝ)
    (t₀ : ℕ) (S₁₀ E₀ : ℝ) : ℕ → ℝ
  | 0 => E₀
  | t + 1 =>
      if t < t₀ then E₀
      else
        reducedCumEmission G η M ε₁ P Q R u t₀ S₁₀ E₀ t +
          ε₁ * M * reducedStock1 G η M P Q R u t₀ S₁₀ (t + 1)

/-- For all `t ≤ t₀`, `reducedCumEmission` equals the initial cumulative emission `E₀`. -/
theorem reducedCumEmission_le (G : ℕ → ℝ) (η M ε₁ : ℝ) (P Q R u : ℕ → ℝ)
    (t₀ : ℕ) (S₁₀ E₀ : ℝ) {t : ℕ} (ht : t ≤ t₀) :
    reducedCumEmission G η M ε₁ P Q R u t₀ S₁₀ E₀ t = E₀ := by
  cases t with
  | zero => rfl
  | succ k =>
      simp [reducedCumEmission, Nat.lt_of_succ_le ht]

/-- Base value of `reducedCumEmission` at the initial time `t₀`. -/
@[simp, grind =]
theorem reducedCumEmission_base (G : ℕ → ℝ) (η M ε₁ : ℝ) (P Q R u : ℕ → ℝ)
    (t₀ : ℕ) (S₁₀ E₀ : ℝ) :
    reducedCumEmission G η M ε₁ P Q R u t₀ S₁₀ E₀ t₀ = E₀ :=
  reducedCumEmission_le G η M ε₁ P Q R u t₀ S₁₀ E₀ le_rfl

/-- One-step recurrence of `reducedCumEmission` for `t₀ ≤ t`. -/
@[simp, grind =]
theorem reducedCumEmission_step (G : ℕ → ℝ) (η M ε₁ : ℝ) (P Q R u : ℕ → ℝ)
    (t₀ : ℕ) (S₁₀ E₀ : ℝ) {t : ℕ} (ht : t₀ ≤ t) :
    reducedCumEmission G η M ε₁ P Q R u t₀ S₁₀ E₀ (t + 1) =
      reducedCumEmission G η M ε₁ P Q R u t₀ S₁₀ E₀ t +
        ε₁ * M * reducedStock1 G η M P Q R u t₀ S₁₀ (t + 1) := by
  simp [reducedCumEmission, Nat.not_lt_of_ge ht]

/-- Electric vehicle stock `G t / M - S₁ t` inferred from total demand conservation. -/
noncomputable def reducedStock2 (G : ℕ → ℝ) (M : ℝ) (S₁ : ℕ → ℝ) (t : ℕ) : ℝ :=
  G t / M - S₁ t

/-- Definitional unfolding of `reducedStock2`. -/
theorem reducedStock2_def (G : ℕ → ℝ) (M : ℝ) (S₁ : ℕ → ℝ) (t : ℕ) :
    reducedStock2 G M S₁ t = G t / M - S₁ t := rfl

/-- Total state incentive expenditure from `t₀ + 1` to horizon `T`. -/
noncomputable def reducedTotalBudget (G : ℕ → ℝ) (η M : ℝ) (P Q R u : ℕ → ℝ)
    (t₀ T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (t₀ + 1) T,
    u t * reducedSales G η M t * (1 - logitProb1 (P t) (Q t) (R t) (u t))

/-- Definitional unfolding of `reducedTotalBudget`. -/
theorem reducedTotalBudget_def (G : ℕ → ℝ) (η M : ℝ) (P Q R u : ℕ → ℝ) (t₀ T : ℕ) :
    reducedTotalBudget G η M P Q R u t₀ T =
      ∑ t ∈ Finset.Icc (t₀ + 1) T,
        u t * reducedSales G η M t * (1 - logitProb1 (P t) (Q t) (R t) (u t)) := rfl

/-- Closed-form integration of the thermal stock recurrence for any `t₀ ≤ T`. -/
theorem reducedStock1_eq (G : ℕ → ℝ) (η M : ℝ) (P Q R : ℕ → ℝ) (u : ℕ → ℝ)
    {t₀ T : ℕ} (hT : t₀ ≤ T) (S₁₀ : ℝ) :
    reducedStock1 G η M P Q R u t₀ S₁₀ T =
      η ^ (T - t₀) * S₁₀ +
        ∑ t ∈ Finset.Icc (t₀ + 1) T,
          η ^ (T - t) * reducedSales G η M t * logitProb1 (P t) (Q t) (R t) (u t) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      rw [reducedStock1_step G η M P Q R u t₀ S₁₀ hk, ih]
      rw [sum_Icc_succ_right (Nat.add_le_add_right hk 1)]
      have hpow0 : η * η ^ (k - t₀) = η ^ (k + 1 - t₀) := by rw [Nat.succ_sub hk, pow_succ']
      have hsum :
          η * ∑ t ∈ Finset.Icc (t₀ + 1) k,
              η ^ (k - t) * reducedSales G η M t * logitProb1 (P t) (Q t) (R t) (u t) =
            ∑ t ∈ Finset.Icc (t₀ + 1) k,
              η ^ (k + 1 - t) * reducedSales G η M t * logitProb1 (P t) (Q t) (R t) (u t) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Nat.succ_sub (Finset.mem_Icc.mp ht).2, pow_succ']; ring
      have hlast :
          η ^ (k + 1 - (k + 1)) * reducedSales G η M (k + 1) *
              logitProb1 (P (k + 1)) (Q (k + 1)) (R (k + 1)) (u (k + 1)) =
            reducedSales G η M (k + 1) *
              logitProb1 (P (k + 1)) (Q (k + 1)) (R (k + 1)) (u (k + 1)) := by simp
      rw [hlast]; linear_combination S₁₀ * hpow0 + hsum

/-- Integrated thermal stock at horizon `T` starting from `t₀ = 0`. -/
theorem reducedStock1_eq_zero (G : ℕ → ℝ) (η M : ℝ) (P Q R : ℕ → ℝ) (u : ℕ → ℝ)
    (T : ℕ) (S₁₀ : ℝ) :
    reducedStock1 G η M P Q R u 0 S₁₀ T =
      η ^ T * S₁₀ +
        ∑ t ∈ Finset.Icc 1 T,
          η ^ (T - t) * reducedSales G η M t * logitProb1 (P t) (Q t) (R t) (u t) := by
  simpa using reducedStock1_eq G η M P Q R u (Nat.zero_le T) S₁₀

/-- Integrated cumulative CO₂ emissions from `t₀` to `T` for `t₀ ≤ T`. -/
theorem reducedCumEmission_eq (G : ℕ → ℝ) (η M ε₁ : ℝ) (P Q R u : ℕ → ℝ)
    {t₀ T : ℕ} (hT : t₀ ≤ T) (S₁₀ E₀ : ℝ) :
    reducedCumEmission G η M ε₁ P Q R u t₀ S₁₀ E₀ T =
      E₀ + ∑ t ∈ Finset.Icc (t₀ + 1) T,
        M * ε₁ *
          (η ^ (t - t₀) * S₁₀ +
            ∑ τ ∈ Finset.Icc (t₀ + 1) t,
              η ^ (t - τ) * reducedSales G η M τ * logitProb1 (P τ) (Q τ) (R τ) (u τ)) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      rw [reducedCumEmission_step G η M ε₁ P Q R u t₀ S₁₀ E₀ hk, ih]
      rw [sum_Icc_succ_right (Nat.add_le_add_right hk 1)]
      rw [reducedStock1_eq G η M P Q R u (Nat.le_succ_of_le hk) S₁₀]; ring

/-- Weighted-sum form of cumulative CO₂ emissions obtained by swapping the double sum. -/
theorem reducedCumEmission_eq_weighted_sum (G : ℕ → ℝ) (η M ε₁ : ℝ) (P Q R u : ℕ → ℝ)
    {t₀ T : ℕ} (hT : t₀ ≤ T) (S₁₀ E₀ : ℝ) :
    reducedCumEmission G η M ε₁ P Q R u t₀ S₁₀ E₀ T =
      E₀ + M * ε₁ * (∑ t ∈ Finset.Icc (t₀ + 1) T, η ^ (t - t₀)) * S₁₀ +
        ∑ τ ∈ Finset.Icc (t₀ + 1) T,
          (M * ε₁ * ∑ k ∈ Finset.range (T - τ + 1), η ^ k) *
            reducedSales G η M τ * logitProb1 (P τ) (Q τ) (R τ) (u τ) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      rw [reducedCumEmission_step G η M ε₁ P Q R u t₀ S₁₀ E₀ hk, ih]
      have hab : t₀ + 1 ≤ k + 1 := Nat.add_le_add_right hk 1
      rw [reducedStock1_eq G η M P Q R u (Nat.le_succ_of_le hk) S₁₀]
      rw [sum_Icc_succ_right hab, sum_Icc_succ_right hab, sum_Icc_succ_right hab]
      have hsplit :
          ∑ τ ∈ Finset.Icc (t₀ + 1) k,
              (M * ε₁ * ∑ j ∈ Finset.range (k + 1 - τ + 1), η ^ j) *
                reducedSales G η M τ * logitProb1 (P τ) (Q τ) (R τ) (u τ) =
            (∑ τ ∈ Finset.Icc (t₀ + 1) k,
              (M * ε₁ * ∑ j ∈ Finset.range (k - τ + 1), η ^ j) *
                reducedSales G η M τ * logitProb1 (P τ) (Q τ) (R τ) (u τ)) +
              M * ε₁ * ∑ τ ∈ Finset.Icc (t₀ + 1) k,
                η ^ (k + 1 - τ) * reducedSales G η M τ * logitProb1 (P τ) (Q τ) (R τ) (u τ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hτk : τ ≤ k := (Finset.mem_Icc.mp hτ).2
        have hsub : k + 1 - τ + 1 = (k - τ + 1) + 1 := by omega
        have hsub' : k + 1 - τ = k - τ + 1 := by omega
        rw [hsub, Finset.sum_range_succ, hsub']; ring
      have hlast :
          (M * ε₁ * ∑ j ∈ Finset.range (k + 1 - (k + 1) + 1), η ^ j) *
              reducedSales G η M (k + 1) *
                logitProb1 (P (k + 1)) (Q (k + 1)) (R (k + 1)) (u (k + 1)) =
            M * ε₁ * reducedSales G η M (k + 1) *
              logitProb1 (P (k + 1)) (Q (k + 1)) (R (k + 1)) (u (k + 1)) := by simp
      rw [hsplit, hlast]
      simp only [Nat.succ_eq_add_one, Nat.sub_self, pow_zero, one_mul]; ring

/-- Initial value of the EV stock `reducedStock2` when total initial stock matches `G t₀ / M`. -/
theorem reducedStock2_base (G : ℕ → ℝ) (η M : ℝ) (P Q R u : ℕ → ℝ) (t₀ : ℕ)
    {S₁₀ S₂₀ : ℝ} (hinit : S₁₀ + S₂₀ = G t₀ / M) :
    reducedStock2 G M (reducedStock1 G η M P Q R u t₀ S₁₀) t₀ = S₂₀ := by
  rw [reducedStock2_def, reducedStock1_base]; linarith

/-- Electric vehicle stock recurrence satisfied by `reducedStock2` when `M ≠ 0` and `t₀ ≤ t`. -/
theorem reducedStock2_step (G : ℕ → ℝ) (η M : ℝ) (P Q R u : ℕ → ℝ) (t₀ : ℕ)
    (S₁₀ : ℝ) (hM : M ≠ 0) {t : ℕ} (ht : t₀ ≤ t) :
    reducedStock2 G M (reducedStock1 G η M P Q R u t₀ S₁₀) (t + 1) =
      η * reducedStock2 G M (reducedStock1 G η M P Q R u t₀ S₁₀) t +
        reducedSales G η M (t + 1) *
          (1 - logitProb1 (P (t + 1)) (Q (t + 1)) (R (t + 1)) (u (t + 1))) := by
  rw [reducedStock2_def, reducedStock2_def, reducedStock1_step G η M P Q R u t₀ S₁₀ ht,
    reducedSales_def]
  simp only [Nat.add_sub_cancel]; field_simp [hM]; ring

/-- Thermal stock is antitone with respect to pointwise nondecreasing incentives `u₁ ≤ u₂`. -/
theorem reducedStock1_anti_of_le (G : ℕ → ℝ) {η M : ℝ} (hη : 0 ≤ η)
    (P Q R u₁ u₂ : ℕ → ℝ) (t₀ T : ℕ) (S₁₀ : ℝ)
    (hu : ∀ t ∈ Finset.Icc (t₀ + 1) T, u₁ t ≤ u₂ t)
    (hN : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ reducedSales G η M t)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t) :
    reducedStock1 G η M P Q R u₂ t₀ S₁₀ T ≤
      reducedStock1 G η M P Q R u₁ t₀ S₁₀ T := by
  by_cases hT : t₀ ≤ T
  · rw [reducedStock1_eq G η M P Q R u₂ hT S₁₀, reducedStock1_eq G η M P Q R u₁ hT S₁₀]
    refine add_le_add le_rfl (Finset.sum_le_sum fun t ht ↦ ?_)
    exact mul_le_mul_of_nonneg_left
      ((logitProb1_strictAnti (hP t ht) (hQ t ht) (hR t ht)).antitone (hu t ht))
      (mul_nonneg (pow_nonneg hη _) (hN t ht))
  · have hle : T ≤ t₀ := le_of_not_ge hT
    rw [reducedStock1_le G η M P Q R u₂ t₀ S₁₀ hle,
      reducedStock1_le G η M P Q R u₁ t₀ S₁₀ hle]

/-- Cumulative CO₂ emissions are antitone in pointwise nondecreasing incentives `u₁ ≤ u₂`. -/
theorem reducedCumEmission_anti_of_le (G : ℕ → ℝ) {η M ε₁ : ℝ}
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hε : 0 ≤ ε₁)
    (P Q R u₁ u₂ : ℕ → ℝ) (t₀ T : ℕ) (S₁₀ E₀ : ℝ)
    (hu : ∀ t ∈ Finset.Icc (t₀ + 1) T, u₁ t ≤ u₂ t)
    (hN : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ reducedSales G η M t)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t) :
    reducedCumEmission G η M ε₁ P Q R u₂ t₀ S₁₀ E₀ T ≤
      reducedCumEmission G η M ε₁ P Q R u₁ t₀ S₁₀ E₀ T := by
  by_cases hT : t₀ ≤ T
  · rw [reducedCumEmission_eq_weighted_sum G η M ε₁ P Q R u₂ hT S₁₀ E₀,
      reducedCumEmission_eq_weighted_sum G η M ε₁ P Q R u₁ hT S₁₀ E₀]
    refine add_le_add le_rfl (Finset.sum_le_sum fun τ hτ ↦ ?_)
    have hcoeff : 0 ≤ (M * ε₁ * ∑ k ∈ Finset.range (T - τ + 1), η ^ k) *
        reducedSales G η M τ :=
      mul_nonneg (mul_nonneg (mul_nonneg hM hε)
        (Finset.sum_nonneg fun k _ ↦ pow_nonneg hη _)) (hN τ hτ)
    exact mul_le_mul_of_nonneg_left
      ((logitProb1_strictAnti (hP τ hτ) (hQ τ hτ) (hR τ hτ)).antitone (hu τ hτ)) hcoeff
  · have hle : T ≤ t₀ := le_of_not_ge hT
    rw [reducedCumEmission_le G η M ε₁ P Q R u₂ t₀ S₁₀ E₀ hle,
      reducedCumEmission_le G η M ε₁ P Q R u₁ t₀ S₁₀ E₀ hle]

/-- Total incentive expenditure is monotone in nonnegative nondecreasing incentives. -/
theorem reducedTotalBudget_mono_of_le (G : ℕ → ℝ) (η M : ℝ)
    (P Q R u₁ u₂ : ℕ → ℝ) (t₀ T : ℕ)
    (hu0 : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ u₁ t)
    (hu : ∀ t ∈ Finset.Icc (t₀ + 1) T, u₁ t ≤ u₂ t)
    (hN : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ reducedSales G η M t)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t) :
    reducedTotalBudget G η M P Q R u₁ t₀ T ≤
      reducedTotalBudget G η M P Q R u₂ t₀ T := by
  rw [reducedTotalBudget_def, reducedTotalBudget_def]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have h1 : u₁ t * (1 - logitProb1 (P t) (Q t) (R t) (u₁ t)) ≤
      u₂ t * (1 - logitProb1 (P t) (Q t) (R t) (u₂ t)) := by
    simpa [logitProb2_def] using (mul_logitProb2_strictMonoOn (hP t ht) (hQ t ht)
      (hR t ht)).monotoneOn (hu0 t ht) (le_trans (hu0 t ht) (hu t ht)) (hu t ht)
  rw [show u₁ t * reducedSales G η M t * (1 - logitProb1 (P t) (Q t) (R t) (u₁ t)) =
      reducedSales G η M t * (u₁ t * (1 - logitProb1 (P t) (Q t) (R t) (u₁ t))) by ring,
    show u₂ t * reducedSales G η M t * (1 - logitProb1 (P t) (Q t) (R t) (u₂ t)) =
      reducedSales G η M t * (u₂ t * (1 - logitProb1 (P t) (Q t) (R t) (u₂ t))) by ring]
  exact mul_le_mul_of_nonneg_left h1 (hN t ht)

/-! ### Part B: Hamiltonian, Euler--Lagrange adjoints, and control stationarity -/

/-- Discrete-time Hamiltonian for the reduced-order backcasting optimal control problem. -/
noncomputable def reducedHamiltonian (N M ε₁ η P Q R S_prev E_prev u lam nu : ℝ) : ℝ :=
  u * N * (1 - logitProb1 P Q R u) +
    lam * (η * S_prev + N * logitProb1 P Q R u) +
    nu * (E_prev + M * ε₁ * (η * S_prev + N * logitProb1 P Q R u))

/-- Definitional unfolding of `reducedHamiltonian`. -/
theorem reducedHamiltonian_def (N M ε₁ η P Q R S_prev E_prev u lam nu : ℝ) :
    reducedHamiltonian N M ε₁ η P Q R S_prev E_prev u lam nu =
      u * N * (1 - logitProb1 P Q R u) +
        lam * (η * S_prev + N * logitProb1 P Q R u) +
        nu * (E_prev + M * ε₁ * (η * S_prev + N * logitProb1 P Q R u)) := rfl

/-- Partial derivative of the reduced Hamiltonian with respect to the previous thermal stock. -/
theorem hasDerivAt_reducedHamiltonian_stock (N M ε₁ η P Q R S_prev E_prev u lam nu : ℝ) :
    HasDerivAt (fun s ↦ reducedHamiltonian N M ε₁ η P Q R s E_prev u lam nu)
      (η * (lam + M * ε₁ * nu)) S_prev := by
  let c : ℝ := u * N * (1 - logitProb1 P Q R u) +
    (lam + M * ε₁ * nu) * (N * logitProb1 P Q R u) + nu * E_prev
  have hfn : (fun s ↦ reducedHamiltonian N M ε₁ η P Q R s E_prev u lam nu) =
      fun s ↦ η * (lam + M * ε₁ * nu) * s + c := by
    ext s; rw [reducedHamiltonian_def]; dsimp [c]; ring
  rw [hfn]
  simpa using (((hasDerivAt_id S_prev).const_mul (η * (lam + M * ε₁ * nu))).fun_add
    (hasDerivAt_const S_prev c))

/-- Partial derivative of the reduced Hamiltonian with respect to cumulative emissions. -/
theorem hasDerivAt_reducedHamiltonian_cumEmission (N M ε₁ η P Q R S_prev E_prev u lam nu : ℝ) :
    HasDerivAt (fun e ↦ reducedHamiltonian N M ε₁ η P Q R S_prev e u lam nu) nu E_prev := by
  let c : ℝ := u * N * (1 - logitProb1 P Q R u) +
    (lam + M * ε₁ * nu) * (η * S_prev + N * logitProb1 P Q R u)
  have hfn : (fun e ↦ reducedHamiltonian N M ε₁ η P Q R S_prev e u lam nu) =
      fun e ↦ nu * e + c := by
    ext e; rw [reducedHamiltonian_def]; dsimp [c]; ring
  rw [hfn]
  simpa using (((hasDerivAt_id E_prev).const_mul nu).fun_add (hasDerivAt_const E_prev c))

/-- Constant cumulative-emission adjoint `ν(t) = ν₀`. -/
def reducedAdjointNu (nu₀ : ℝ) (_t : ℕ) : ℝ := nu₀

/-- Definitional unfolding of `reducedAdjointNu`. -/
theorem reducedAdjointNu_def (nu₀ : ℝ) (t : ℕ) :
    reducedAdjointNu nu₀ t = nu₀ := rfl

/-- Backward-integrated thermal-stock adjoint `λ(t)` satisfying `λ(T) = 0`. -/
def reducedAdjointLambda (nu₀ M ε₁ η : ℝ) (T t : ℕ) : ℝ :=
  nu₀ * M * ε₁ * ∑ k ∈ Finset.range (T - t), η ^ (k + 1)

/-- Definitional unfolding of `reducedAdjointLambda`. -/
theorem reducedAdjointLambda_def (nu₀ M ε₁ η : ℝ) (T t : ℕ) :
    reducedAdjointLambda nu₀ M ε₁ η T t =
      nu₀ * M * ε₁ * ∑ k ∈ Finset.range (T - t), η ^ (k + 1) := rfl

/-- Transversality condition `λ(T) = 0` for the thermal-stock adjoint. -/
@[simp, grind =]
theorem reducedAdjointLambda_terminal (nu₀ M ε₁ η : ℝ) (T : ℕ) :
    reducedAdjointLambda nu₀ M ε₁ η T T = 0 := by
  simp [reducedAdjointLambda_def]

/-- Backward Euler--Lagrange recurrence for `λ(t)` when `t < T`. -/
theorem reducedAdjointLambda_step (nu₀ M ε₁ η : ℝ) {T t : ℕ} (ht : t < T) :
    reducedAdjointLambda nu₀ M ε₁ η T t =
      η * (reducedAdjointLambda nu₀ M ε₁ η T (t + 1) + M * ε₁ * nu₀) := by
  rw [reducedAdjointLambda_def, reducedAdjointLambda_def]
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  rw [hsub, Finset.sum_range_succ']
  have hshift :
      ∑ k ∈ Finset.range (T - (t + 1)), η ^ (k + 1 + 1) =
        η * ∑ k ∈ Finset.range (T - (t + 1)), η ^ (k + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ']
  rw [hshift]; ring

/-- Closed-form geometric-series formula for `reducedAdjointLambda` when `η ≠ 1`. -/
theorem reducedAdjointLambda_closed_form (nu₀ M ε₁ : ℝ) {η : ℝ} (hη : η ≠ 1) (T t : ℕ) :
    reducedAdjointLambda nu₀ M ε₁ η T t =
      nu₀ * M * ε₁ * η * (1 - η ^ (T - t)) / (1 - η) := by
  rw [reducedAdjointLambda_def]
  have hsum :
      ∑ k ∈ Finset.range (T - t), η ^ (k + 1) =
        η * ∑ k ∈ Finset.range (T - t), η ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ']
  rw [hsum, sum_range_pow_eq_div hη]; ring

/-- Derivative of the reduced Hamiltonian with respect to the purchase incentive control `u`. -/
theorem hasDerivAt_reducedHamiltonian_control (N M ε₁ η : ℝ) {P Q : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (R S_prev E_prev u lam nu : ℝ) :
    HasDerivAt (fun x ↦ reducedHamiltonian N M ε₁ η P Q R S_prev E_prev x lam nu)
      (N * (1 - logitProb1 P Q R u) *
        (1 - (lam + M * ε₁ * nu - u) * logitProb1 P Q R u * Real.log R)) u := by
  have hp : HasDerivAt (logitProb1 P Q R)
      (-logitProb1 P Q R u * (1 - logitProb1 P Q R u) * Real.log R) u :=
    hasDerivAt_logitProb1 hP hQ R u
  have h1p : HasDerivAt (fun x ↦ 1 - logitProb1 P Q R x)
      (0 - (-logitProb1 P Q R u * (1 - logitProb1 P Q R u) * Real.log R)) u :=
    (hasDerivAt_const u 1).fun_sub hp
  have h1 : HasDerivAt (fun x ↦ x * N * (1 - logitProb1 P Q R x))
      ((1 * N) * (1 - logitProb1 P Q R u) +
        (u * N) * (0 - (-logitProb1 P Q R u * (1 - logitProb1 P Q R u) * Real.log R))) u :=
    ((hasDerivAt_id u).mul_const N).fun_mul h1p
  have hstate : HasDerivAt (fun x ↦ η * S_prev + N * logitProb1 P Q R x)
      (0 + N * (-logitProb1 P Q R u * (1 - logitProb1 P Q R u) * Real.log R)) u :=
    (hasDerivAt_const u (η * S_prev)).fun_add (hp.const_mul N)
  have h2 := hstate.const_mul lam
  have h3 := ((hasDerivAt_const u E_prev).fun_add (hstate.const_mul (M * ε₁))).const_mul nu
  have hfn : (fun x ↦ reducedHamiltonian N M ε₁ η P Q R S_prev E_prev x lam nu) =
      fun x ↦ x * N * (1 - logitProb1 P Q R x) + lam * (η * S_prev + N * logitProb1 P Q R x) +
        nu * (E_prev + M * ε₁ * (η * S_prev + N * logitProb1 P Q R x)) := rfl
  rw [hfn]; convert (h1.fun_add h2).fun_add h3 using 1; ring

/-- Characterization of control stationarity `∂H/∂u = 0` when `N ≠ 0`, `0 < P`, and `0 < Q`. -/
theorem hasDerivAt_reducedHamiltonian_control_eq_zero_iff {N : ℝ} (hN : N ≠ 0)
    (M ε₁ : ℝ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (R u lam nu : ℝ) :
    N * (1 - logitProb1 P Q R u) *
        (1 - (lam + M * ε₁ * nu - u) * logitProb1 P Q R u * Real.log R) = 0 ↔
      Q * Real.exp (u * Real.log R) / P + Real.log R * u =
        Real.log R * lam + M * ε₁ * Real.log R * nu - 1 := by
  have h1p_pos : 0 < 1 - logitProb1 P Q R u := sub_pos.mpr (logitProb1_lt_one hP hQ R u)
  rw [mul_eq_zero, or_iff_right (mul_ne_zero hN h1p_pos.ne'), logitProb1_def]
  have hden_pos : 0 < P + Q * Real.exp (u * Real.log R) := by positivity
  constructor <;> intro h
  · have hmul : P + Q * Real.exp (u * Real.log R) -
        (lam + M * ε₁ * nu - u) * P * Real.log R = 0 := by
      field_simp [hden_pos.ne'] at h; linarith
    field_simp [hP.ne']; linarith
  · have hmul : P + Q * Real.exp (u * Real.log R) -
        (lam + M * ε₁ * nu - u) * P * Real.log R = 0 := by
      field_simp [hP.ne'] at h; linarith
    field_simp [hden_pos.ne']; linarith

/-! ### Part C: Lambert W control solution, sensitivities, monotonicity, and optimality -/

/-- Coefficient `a(t)` in the Lambert `W` representation of the optimal control law. -/
def reducedCoeffA (M ε₁ η nu₀ c : ℝ) (T t : ℕ) : ℝ :=
  M * ε₁ * nu₀ * c * (∑ k ∈ Finset.range (T - t + 1), η ^ k) - 1

/-- Definitional unfolding of `reducedCoeffA`. -/
theorem reducedCoeffA_def (M ε₁ η nu₀ c : ℝ) (T t : ℕ) :
    reducedCoeffA M ε₁ η nu₀ c T t =
      M * ε₁ * nu₀ * c * (∑ k ∈ Finset.range (T - t + 1), η ^ k) - 1 := rfl

/-- Expression of `reducedCoeffA` in terms of the adjoint variables `λ(t)` and `ν(t)`. -/
theorem reducedCoeffA_eq_adjoint (M ε₁ η nu₀ c : ℝ) (T t : ℕ) :
    reducedCoeffA M ε₁ η nu₀ c T t =
      c * reducedAdjointLambda nu₀ M ε₁ η T t + M * ε₁ * c * reducedAdjointNu nu₀ t - 1 := by
  rw [reducedCoeffA_def, reducedAdjointLambda_def, reducedAdjointNu_def, Finset.sum_range_succ']
  simp only [pow_zero]
  ring

/-- Closed-form quotient formulas for `reducedCoeffA` when `η ≠ 0` and `η ≠ 1`. -/
theorem reducedCoeffA_eq_div (M ε₁ : ℝ) {η : ℝ} (hη₀ : η ≠ 0) (hη₁ : η ≠ 1)
    (nu₀ c : ℝ) (T t : ℕ) :
    reducedCoeffA M ε₁ η nu₀ c T t =
      M * ε₁ * nu₀ * c * ((η ^ (T - t) - η⁻¹) / (1 - η⁻¹)) - 1 := by
  rw [reducedCoeffA_def, sum_range_pow_eq_div hη₁]
  have h1 : 1 - η⁻¹ ≠ 0 := by intro h; exact hη₁ (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  have h2 : 1 - η ≠ 0 := sub_ne_zero.mpr hη₁.symm
  have hfrac : (1 - η ^ (T - t + 1)) / (1 - η) = (η ^ (T - t) - η⁻¹) / (1 - η⁻¹) := by
    field_simp [hη₀, h1, h2]; rw [pow_succ']; ring
  rw [hfrac]

/-- Closed-form quotient formula for `reducedCoeffA` when `η ≠ 1`. -/
theorem reducedCoeffA_eq_div_one_sub (M ε₁ : ℝ) {η : ℝ} (hη₁ : η ≠ 1)
    (nu₀ c : ℝ) (T t : ℕ) :
    reducedCoeffA M ε₁ η nu₀ c T t =
      M * ε₁ * nu₀ * c * ((1 - η ^ (T - t + 1)) / (1 - η)) - 1 := by
  rw [reducedCoeffA_def, sum_range_pow_eq_div hη₁]

/-- Coefficient `b(t) = -Q / P` in the Lambert `W` control formula. -/
noncomputable def reducedCoeffB (P Q : ℝ) : ℝ := -Q / P

/-- Definitional unfolding of `reducedCoeffB`. -/
theorem reducedCoeffB_def (P Q : ℝ) : reducedCoeffB P Q = -Q / P := rfl

/-- Coefficient `c(t) = log R` in the Lambert `W` control formula. -/
noncomputable def reducedCoeffC (R : ℝ) : ℝ := Real.log R

/-- Definitional unfolding of `reducedCoeffC`. -/
theorem reducedCoeffC_def (R : ℝ) : reducedCoeffC R = Real.log R := rfl

/-- Shorthand `W₀(-b * exp a)` for the principal Lambert `W` value arising in the control law. -/
noncomputable def reducedLambertW (a b : ℝ) : ℝ := Real.lambertW (-b * Real.exp a)

/-- Definitional unfolding of `reducedLambertW`. -/
theorem reducedLambertW_def (a b : ℝ) :
    reducedLambertW a b = Real.lambertW (-b * Real.exp a) := rfl

/-- Closed-form optimal incentive `(a - W₀(-b * exp a)) / c`. -/
noncomputable def reducedOptControl (a b c : ℝ) : ℝ := (a - reducedLambertW a b) / c

/-- Definitional unfolding of `reducedOptControl`. -/
theorem reducedOptControl_def (a b c : ℝ) :
    reducedOptControl a b c = (a - reducedLambertW a b) / c := rfl

/-- Optimal incentive trajectory `u*(t)` parameterized by the shooting multiplier `nu₀`. -/
noncomputable def reducedOptPolicy (M ε₁ η nu₀ : ℝ) (P Q R : ℕ → ℝ) (T t : ℕ) : ℝ :=
  reducedOptControl (reducedCoeffA M ε₁ η nu₀ (Real.log (R t)) T t)
    (-Q t / P t) (Real.log (R t))

/-- Definitional unfolding of `reducedOptPolicy`. -/
theorem reducedOptPolicy_def (M ε₁ η nu₀ : ℝ) (P Q R : ℕ → ℝ) (T t : ℕ) :
    reducedOptPolicy M ε₁ η nu₀ P Q R T t =
      reducedOptControl (reducedCoeffA M ε₁ η nu₀ (Real.log (R t)) T t)
        (-Q t / P t) (Real.log (R t)) := rfl

private lemma neg_exp_neg_one_le_pos {x : ℝ} (hx : 0 < x) : -Real.exp (-1) ≤ x :=
  le_trans (neg_lt_zero.mpr (Real.exp_pos (-1))).le hx.le

private lemma neg_exp_neg_one_lt_pos {x : ℝ} (hx : 0 < x) : -Real.exp (-1) < x :=
  lt_of_lt_of_le (neg_lt_zero.mpr (Real.exp_pos (-1))) hx.le

/-- Uniqueness of the Lambert `W` solution to the implicit control stationarity equation. -/
theorem reducedOptControl_eq_iff {P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 1 < R)
    (a u : ℝ) :
    Q * Real.exp (u * Real.log R) / P + Real.log R * u = a ↔
      u = reducedOptControl a (-Q / P) (Real.log R) := by
  have hlog_pos : 0 < Real.log R := Real.log_pos hR
  have hB_pos : 0 < -(-Q / P) * Real.exp a := by
    have hqp : -(-Q / P) = Q / P := by ring
    rw [hqp]
    positivity
  have harg_ge : -Real.exp (-1) ≤ -(-Q / P) * Real.exp a := neg_exp_neg_one_le_pos hB_pos
  have hWeq : reducedLambertW a (-Q / P) * Real.exp (reducedLambertW a (-Q / P)) =
      (Q / P) * Real.exp a := by
    rw [reducedLambertW_def]
    simpa [neg_div, neg_neg] using Real.lambertW_mul_exp harg_ge
  rw [reducedOptControl_def]
  have hswap : u = (a - reducedLambertW a (-Q / P)) / Real.log R ↔
      reducedLambertW a (-Q / P) = a - Real.log R * u := by
    constructor <;> intro h
    · rw [h, mul_div_cancel₀ _ hlog_pos.ne']
      ring
    · rw [h]
      field_simp [hlog_pos.ne']
      ring
  rw [hswap]
  constructor
  · intro h
    have hw : a - Real.log R * u = (Q / P) * Real.exp (u * Real.log R) := by
      linarith [show Q * Real.exp (u * Real.log R) / P = (Q / P) * Real.exp (u * Real.log R) by
        ring]
    have hw_ge : -1 ≤ a - Real.log R * u := by
      have hpos : 0 < (Q / P) * Real.exp (u * Real.log R) := by positivity
      linarith
    rw [reducedLambertW_def, Real.lambertW_eq_iff harg_ge hw_ge]
    calc
      (a - Real.log R * u) * Real.exp (a - Real.log R * u)
          = (Q / P) * Real.exp (u * Real.log R) * Real.exp (a - Real.log R * u) := by rw [hw]
      _ = (Q / P) * Real.exp (u * Real.log R + (a - Real.log R * u)) := by
            rw [mul_assoc, Real.exp_add]
      _ = -(-Q / P) * Real.exp a := by
            have hadd : u * Real.log R + (a - Real.log R * u) = a := by ring
            rw [hadd]
            ring
  · intro h
    have hcu : u * Real.log R = a - reducedLambertW a (-Q / P) := by
      linarith
    have hW_pos : 0 < reducedLambertW a (-Q / P) := by
      rw [reducedLambertW_def]
      exact Real.lambertW_pos hB_pos
    have hexp_mul : Real.exp (u * Real.log R) * Real.exp (reducedLambertW a (-Q / P)) =
        Real.exp a := by
      rw [← Real.exp_add, hcu, sub_add_cancel]
    have hterm : Q * Real.exp (u * Real.log R) / P = reducedLambertW a (-Q / P) := by
      have h1 : (Q / P) * Real.exp (u * Real.log R) * Real.exp (reducedLambertW a (-Q / P)) =
          reducedLambertW a (-Q / P) * Real.exp (reducedLambertW a (-Q / P)) := by
        calc
          (Q / P) * Real.exp (u * Real.log R) * Real.exp (reducedLambertW a (-Q / P))
              = (Q / P) * (Real.exp (u * Real.log R) * Real.exp (reducedLambertW a (-Q / P))) := by
                  ring
          _ = (Q / P) * Real.exp a := by rw [hexp_mul]
          _ = reducedLambertW a (-Q / P) * Real.exp (reducedLambertW a (-Q / P)) := hWeq.symm
      have h2 := mul_right_cancel₀ (Real.exp_ne_zero _) h1
      linarith [show Q * Real.exp (u * Real.log R) / P = (Q / P) * Real.exp (u * Real.log R) by
        ring]
    linarith

/-- Control stationarity with the backward Euler--Lagrange adjoints is uniquely solved by
`reducedOptPolicy`. -/
theorem hasDerivAt_reducedHamiltonian_adjoint_eq_zero_iff {N : ℝ} (hN : N ≠ 0)
    (M ε₁ η nu₀ : ℝ) (P Q R : ℕ → ℝ) (T t : ℕ)
    (hP : 0 < P t) (hQ : 0 < Q t) (hR : 1 < R t) (u : ℝ) :
    N * (1 - logitProb1 (P t) (Q t) (R t) u) *
        (1 - (reducedAdjointLambda nu₀ M ε₁ η T t +
          M * ε₁ * reducedAdjointNu nu₀ t - u) *
          logitProb1 (P t) (Q t) (R t) u * Real.log (R t)) = 0 ↔
      u = reducedOptPolicy M ε₁ η nu₀ P Q R T t := by
  rw [hasDerivAt_reducedHamiltonian_control_eq_zero_iff hN M ε₁ hP hQ]
  rw [← reducedCoeffA_eq_adjoint M ε₁ η nu₀ (Real.log (R t)) T t]
  exact reducedOptControl_eq_iff hP hQ hR _ u

/-- Logit thermal choice share at the Lambert `W` optimal control equals `(1 + W)⁻¹`. -/
theorem logitProb1_reducedOptControl {P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 1 < R)
    (a : ℝ) :
    logitProb1 P Q R (reducedOptControl a (-Q / P) (Real.log R)) =
      (1 + reducedLambertW a (-Q / P))⁻¹ := by
  set u := reducedOptControl a (-Q / P) (Real.log R)
  have heq := (reducedOptControl_eq_iff hP hQ hR a u).mpr rfl
  have hlog_pos : 0 < Real.log R := Real.log_pos hR
  have hcu : Real.log R * u = a - reducedLambertW a (-Q / P) := by
    dsimp [u]
    rw [reducedOptControl_def]
    field_simp [hlog_pos.ne']
  have hQexp : Q * Real.exp (u * Real.log R) / P = reducedLambertW a (-Q / P) := by
    linarith
  have hB_pos : 0 < -(-Q / P) * Real.exp a := by rw [show -(-Q / P) = Q / P by ring]; positivity
  have hW_pos : 0 < reducedLambertW a (-Q / P) := by
    rw [reducedLambertW_def]; exact Real.lambertW_pos hB_pos
  have hden : P + Q * Real.exp (u * Real.log R) ≠ 0 := by positivity
  rw [logitProb1_def]
  have hratio : Q * Real.exp (u * Real.log R) = P * reducedLambertW a (-Q / P) := by
    calc
      Q * Real.exp (u * Real.log R)
          = P * (Q * Real.exp (u * Real.log R) / P) := by field_simp [hP.ne']
      _ = P * reducedLambertW a (-Q / P) := by rw [hQexp]
  rw [hratio]
  have h1W : 1 + reducedLambertW a (-Q / P) ≠ 0 := by positivity
  field_simp [hP.ne', h1W]

/-- Budget integrand term at the Lambert `W` optimal control. -/
theorem budgetTerm_reducedOptControl {P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 1 < R)
    (a : ℝ) :
    reducedOptControl a (-Q / P) (Real.log R) *
        (1 - logitProb1 P Q R (reducedOptControl a (-Q / P) (Real.log R))) =
      ((a - reducedLambertW a (-Q / P)) / Real.log R) *
        reducedLambertW a (-Q / P) * (1 + reducedLambertW a (-Q / P))⁻¹ := by
  rw [logitProb1_reducedOptControl hP hQ hR a, reducedOptControl_def]
  have hlog_pos : 0 < Real.log R := Real.log_pos hR
  have hB_pos : 0 < -(-Q / P) * Real.exp a := by rw [show -(-Q / P) = Q / P by ring]; positivity
  have hW_pos : 0 < reducedLambertW a (-Q / P) := by
    rw [reducedLambertW_def]; exact Real.lambertW_pos hB_pos
  have h1W : 1 + reducedLambertW a (-(Q / P)) ≠ 0 := by rw [← neg_div]; positivity
  field_simp [h1W, hlog_pos.ne']; ring

private lemma hasDerivAt_lambertW_comp_exp {B : ℝ} (hB : 0 < B) (a : ℝ) :
    HasDerivAt (fun x ↦ Real.lambertW (B * Real.exp x))
      (Real.lambertW (B * Real.exp a) / (1 + Real.lambertW (B * Real.exp a))) a := by
  have hx_pos : 0 < B * Real.exp a := mul_pos hB (Real.exp_pos a)
  have hW := Real.hasDerivAt_lambertW_of_ne_zero (neg_exp_neg_one_lt_pos hx_pos) hx_pos.ne'
  have hexp : HasDerivAt (fun x ↦ B * Real.exp x) (B * Real.exp a) a := by
    simpa using (Real.hasDerivAt_exp a).const_mul B
  have hcomp := hW.comp a hexp
  have h1W : 1 + Real.lambertW (B * Real.exp a) ≠ 0 := by
    linarith [Real.lambertW_pos hx_pos]
  refine hcomp.congr_deriv ?_
  field_simp [hx_pos.ne', h1W]

/-- Derivative of `a ↦ (1 + W₀(B * exp a))⁻¹` for `B > 0`. -/
theorem hasDerivAt_inv_one_add_lambertW {B : ℝ} (hB : 0 < B) (a : ℝ) :
    HasDerivAt (fun x ↦ (1 + Real.lambertW (B * Real.exp x))⁻¹)
      (-Real.lambertW (B * Real.exp a) / (1 + Real.lambertW (B * Real.exp a)) ^ 3) a := by
  have hx_pos : 0 < B * Real.exp a := mul_pos hB (Real.exp_pos a)
  have hW_pos : 0 < Real.lambertW (B * Real.exp a) := Real.lambertW_pos hx_pos
  have h1W : 1 + Real.lambertW (B * Real.exp a) ≠ 0 := by positivity
  have hden : HasDerivAt (fun x ↦ 1 + Real.lambertW (B * Real.exp x))
      (Real.lambertW (B * Real.exp a) / (1 + Real.lambertW (B * Real.exp a))) a := by
    simpa using (hasDerivAt_const a (1 : ℝ)).fun_add (hasDerivAt_lambertW_comp_exp hB a)
  have hinv := hden.inv h1W
  convert hinv using 1
  field_simp [h1W]

/-- Derivative of `a ↦ (a * W₀(B * exp a) - W₀(B * exp a)^2) / (1 + W₀(B * exp a))`. -/
theorem hasDerivAt_lambertW_budget_term {B : ℝ} (hB : 0 < B) (a : ℝ) :
    HasDerivAt
      (fun x ↦
        (x * Real.lambertW (B * Real.exp x) - Real.lambertW (B * Real.exp x) ^ 2) /
          (1 + Real.lambertW (B * Real.exp x)))
      (Real.lambertW (B * Real.exp a) * (1 + a) /
        (1 + Real.lambertW (B * Real.exp a)) ^ 3) a := by
  have hx_pos : 0 < B * Real.exp a := mul_pos hB (Real.exp_pos a)
  have hW_pos : 0 < Real.lambertW (B * Real.exp a) := Real.lambertW_pos hx_pos
  have h1W : 1 + Real.lambertW (B * Real.exp a) ≠ 0 := by positivity
  have hW := hasDerivAt_lambertW_comp_exp hB a
  have hdiff : HasDerivAt (fun x ↦ x - Real.lambertW (B * Real.exp x))
      (1 - Real.lambertW (B * Real.exp a) / (1 + Real.lambertW (B * Real.exp a))) a :=
    (hasDerivAt_id a).fun_sub hW
  have hfrac : HasDerivAt (fun x ↦ 1 - (1 + Real.lambertW (B * Real.exp x))⁻¹)
      (0 - -Real.lambertW (B * Real.exp a) / (1 + Real.lambertW (B * Real.exp a)) ^ 3) a := by
    convert (hasDerivAt_const a (1 : ℝ)).fun_sub (hasDerivAt_inv_one_add_lambertW hB a) using 1
  have hprod := hdiff.fun_mul hfrac
  have hfn :
      (fun x ↦ (x - Real.lambertW (B * Real.exp x)) *
          (1 - (1 + Real.lambertW (B * Real.exp x))⁻¹)) =
        fun x ↦
          (x * Real.lambertW (B * Real.exp x) - Real.lambertW (B * Real.exp x) ^ 2) /
            (1 + Real.lambertW (B * Real.exp x)) := by
    ext x
    have hx' : 0 < B * Real.exp x := mul_pos hB (Real.exp_pos x)
    have h1Wx : 1 + Real.lambertW (B * Real.exp x) ≠ 0 := by
      linarith [Real.lambertW_pos hx']
    field_simp [h1Wx]
    ring
  rw [hfn] at hprod
  convert hprod using 1
  field_simp [h1W]
  ring

/-- Strict antitonicity of `a ↦ (1 + W₀(B * exp a))⁻¹` on `ℝ` for `B > 0`. -/
theorem inv_one_add_lambertW_strictAnti {B : ℝ} (hB : 0 < B) :
    StrictAnti (fun a ↦ (1 + Real.lambertW (B * Real.exp a))⁻¹) := by
  refine strictAnti_of_hasDerivAt_neg (fun a ↦ hasDerivAt_inv_one_add_lambertW hB a) fun a ↦ ?_
  have hW_pos : 0 < Real.lambertW (B * Real.exp a) :=
    Real.lambertW_pos (mul_pos hB (Real.exp_pos a))
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hW_pos) (pow_pos (by linarith) 3)

/-- Strict monotonicity of `a ↦ (a * W - W^2) / (1 + W)` on `[-1, ∞)` for `B > 0`. -/
theorem lambertW_budget_term_strictMonoOn {B : ℝ} (hB : 0 < B) :
    StrictMonoOn
      (fun a ↦
        (a * Real.lambertW (B * Real.exp a) - Real.lambertW (B * Real.exp a) ^ 2) /
          (1 + Real.lambertW (B * Real.exp a)))
      (Set.Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1)) ?_ ?_
  · intro a _
    exact (hasDerivAt_lambertW_budget_term hB a).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    rw [(hasDerivAt_lambertW_budget_term hB a).deriv]
    have ha1 : 0 < 1 + a := by linarith [Set.mem_Ioi.mp ha]
    have hW_pos : 0 < Real.lambertW (B * Real.exp a) :=
      Real.lambertW_pos (mul_pos hB (Real.exp_pos a))
    positivity

private lemma logitProb1_reducedOptPolicy_le {M ε₁ η nu₁ nu₂ : ℝ}
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hε : 0 ≤ ε₁) {P Q R : ℕ → ℝ} (T t : ℕ)
    (hP : 0 < P t) (hQ : 0 < Q t) (hR : 1 < R t) (hnu : nu₁ ≤ nu₂) :
    logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₂ P Q R T t) ≤
      logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₁ P Q R T t) := by
  rw [reducedOptPolicy_def, reducedOptPolicy_def,
    logitProb1_reducedOptControl hP hQ hR, logitProb1_reducedOptControl hP hQ hR,
    reducedLambertW_def, reducedLambertW_def]
  have hB : 0 < -(-Q t / P t) := by
    rw [show -(-Q t / P t) = Q t / P t by ring]
    exact div_pos hQ hP
  have hsum : 0 ≤ ∑ k ∈ Finset.range (T - t + 1), η ^ k :=
    (sum_range_pow_pos_of_nonneg hη (T - t)).le
  have hslope : 0 ≤ M * ε₁ * Real.log (R t) * ∑ k ∈ Finset.range (T - t + 1), η ^ k :=
    mul_nonneg (mul_nonneg (mul_nonneg hM hε) (Real.log_pos hR).le) hsum
  have ha : reducedCoeffA M ε₁ η nu₁ (Real.log (R t)) T t ≤
      reducedCoeffA M ε₁ η nu₂ (Real.log (R t)) T t := by
    rw [reducedCoeffA_def, reducedCoeffA_def]
    nlinarith
  exact (inv_one_add_lambertW_strictAnti hB).antitone ha

private lemma logitProb1_reducedOptPolicy_lt {M ε₁ η nu₁ nu₂ : ℝ}
    (hη : 0 ≤ η) (hM : 0 < M) (hε : 0 < ε₁) {P Q R : ℕ → ℝ} (T t : ℕ)
    (hP : 0 < P t) (hQ : 0 < Q t) (hR : 1 < R t) (hnu : nu₁ < nu₂) :
    logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₂ P Q R T t) <
      logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₁ P Q R T t) := by
  rw [reducedOptPolicy_def, reducedOptPolicy_def,
    logitProb1_reducedOptControl hP hQ hR, logitProb1_reducedOptControl hP hQ hR,
    reducedLambertW_def, reducedLambertW_def]
  have hB : 0 < -(-Q t / P t) := by
    rw [show -(-Q t / P t) = Q t / P t by ring]
    exact div_pos hQ hP
  have hsum : 0 < ∑ k ∈ Finset.range (T - t + 1), η ^ k :=
    sum_range_pow_pos_of_nonneg hη (T - t)
  have hslope : 0 < M * ε₁ * Real.log (R t) * ∑ k ∈ Finset.range (T - t + 1), η ^ k :=
    mul_pos (mul_pos (mul_pos hM hε) (Real.log_pos hR)) hsum
  have ha : reducedCoeffA M ε₁ η nu₁ (Real.log (R t)) T t <
      reducedCoeffA M ε₁ η nu₂ (Real.log (R t)) T t := by
    rw [reducedCoeffA_def, reducedCoeffA_def]
    nlinarith
  exact inv_one_add_lambertW_strictAnti hB ha

/-- Cumulative emissions along the Lambert `W` policy decrease monotonically in `nu₀`. -/
theorem reducedCumEmission_opt_anti (G : ℕ → ℝ) {η M ε₁ : ℝ}
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hε : 0 ≤ ε₁)
    (P Q R : ℕ → ℝ) (t₀ T : ℕ) (S₁₀ E₀ : ℝ)
    (hN : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ reducedSales G η M t)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t) :
    Antitone (fun nu₀ ↦
      reducedCumEmission G η M ε₁ P Q R
        (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ S₁₀ E₀ T) := by
  intro nu₁ nu₂ hnu
  dsimp only
  by_cases hT : t₀ ≤ T
  · rw [reducedCumEmission_eq_weighted_sum G η M ε₁ P Q R _ hT S₁₀ E₀,
      reducedCumEmission_eq_weighted_sum G η M ε₁ P Q R _ hT S₁₀ E₀]
    refine add_le_add le_rfl (Finset.sum_le_sum fun τ hτ ↦ ?_)
    have hcoeff : 0 ≤ (M * ε₁ * ∑ k ∈ Finset.range (T - τ + 1), η ^ k) *
        reducedSales G η M τ :=
      mul_nonneg (mul_nonneg (mul_nonneg hM hε)
        (sum_range_pow_pos_of_nonneg hη (T - τ)).le) (hN τ hτ)
    exact mul_le_mul_of_nonneg_left
      (logitProb1_reducedOptPolicy_le hη hM hε T τ (hP τ hτ) (hQ τ hτ) (hR τ hτ) hnu) hcoeff
  · have hle : T ≤ t₀ := le_of_not_ge hT
    rw [reducedCumEmission_le G η M ε₁ P Q R _ t₀ S₁₀ E₀ hle,
      reducedCumEmission_le G η M ε₁ P Q R _ t₀ S₁₀ E₀ hle]

/-- Cumulative emissions along the Lambert `W` policy are strictly decreasing in `nu₀` whenever
at least one period has strictly positive new sales. -/
theorem reducedCumEmission_opt_strictAnti (G : ℕ → ℝ) {η M ε₁ : ℝ}
    (hη : 0 ≤ η) (hM : 0 < M) (hε : 0 < ε₁)
    (P Q R : ℕ → ℝ) {t₀ T : ℕ} (S₁₀ E₀ : ℝ)
    (hN : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ reducedSales G η M t)
    (hN_pos : ∃ t ∈ Finset.Icc (t₀ + 1) T, 0 < reducedSales G η M t)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t) :
    StrictAnti (fun nu₀ ↦
      reducedCumEmission G η M ε₁ P Q R
        (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ S₁₀ E₀ T) := by
  intro nu₁ nu₂ hnu
  dsimp only
  obtain ⟨tstar, htstar, hNt⟩ := hN_pos
  have hT : t₀ ≤ T := by
    have hmem := Finset.mem_Icc.mp htstar
    omega
  rw [reducedCumEmission_eq_weighted_sum G η M ε₁ P Q R _ hT S₁₀ E₀,
    reducedCumEmission_eq_weighted_sum G η M ε₁ P Q R _ hT S₁₀ E₀]
  refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum (fun τ hτ ↦ ?_) ⟨tstar, htstar, ?_⟩)
  · have hcoeff : 0 ≤ (M * ε₁ * ∑ k ∈ Finset.range (T - τ + 1), η ^ k) *
        reducedSales G η M τ :=
      mul_nonneg (mul_nonneg (mul_nonneg hM.le hε.le)
        (sum_range_pow_pos_of_nonneg hη (T - τ)).le) (hN τ hτ)
    exact mul_le_mul_of_nonneg_left
      (logitProb1_reducedOptPolicy_le hη hM.le hε.le T τ
        (hP τ hτ) (hQ τ hτ) (hR τ hτ) hnu.le) hcoeff
  · have hcoeff : 0 < (M * ε₁ * ∑ k ∈ Finset.range (T - tstar + 1), η ^ k) *
        reducedSales G η M tstar :=
      mul_pos (mul_pos (mul_pos hM hε) (sum_range_pow_pos_of_nonneg hη (T - tstar))) hNt
    exact mul_lt_mul_of_pos_left
      (logitProb1_reducedOptPolicy_lt hη hM hε T tstar
        (hP tstar htstar) (hQ tstar htstar) (hR tstar htstar) hnu) hcoeff

private lemma budgetTerm_opt_rew {M ε₁ η nu₀ : ℝ} {P Q R : ℕ → ℝ} (T t : ℕ)
    (hP : 0 < P t) (hQ : 0 < Q t) (hR : 1 < R t) :
    reducedOptPolicy M ε₁ η nu₀ P Q R T t *
        (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₀ P Q R T t)) =
      (Real.log (R t))⁻¹ *
        ((reducedCoeffA M ε₁ η nu₀ (Real.log (R t)) T t *
            Real.lambertW ((Q t / P t) *
              Real.exp (reducedCoeffA M ε₁ η nu₀ (Real.log (R t)) T t)) -
          Real.lambertW ((Q t / P t) *
            Real.exp (reducedCoeffA M ε₁ η nu₀ (Real.log (R t)) T t)) ^ 2) /
          (1 + Real.lambertW ((Q t / P t) *
            Real.exp (reducedCoeffA M ε₁ η nu₀ (Real.log (R t)) T t)))) := by
  rw [reducedOptPolicy_def, budgetTerm_reducedOptControl hP hQ hR, reducedLambertW_def,
    show -(-Q t / P t) = Q t / P t by ring]; ring

private lemma budgetSummand_opt_le {G : ℕ → ℝ} {η M ε₁ nu₁ nu₂ : ℝ}
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hε : 0 ≤ ε₁) (hnu₁ : 0 ≤ nu₁) (hnu : nu₁ ≤ nu₂)
    {P Q R : ℕ → ℝ} (T t : ℕ) (hN : 0 ≤ reducedSales G η M t)
    (hP : 0 < P t) (hQ : 0 < Q t) (hR : 1 < R t) :
    reducedOptPolicy M ε₁ η nu₁ P Q R T t * reducedSales G η M t *
        (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₁ P Q R T t)) ≤
      reducedOptPolicy M ε₁ η nu₂ P Q R T t * reducedSales G η M t *
        (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₂ P Q R T t)) := by
  have h1 := budgetTerm_opt_rew (M := M) (ε₁ := ε₁) (η := η) (nu₀ := nu₁) T t hP hQ hR
  have h2 := budgetTerm_opt_rew (M := M) (ε₁ := ε₁) (η := η) (nu₀ := nu₂) T t hP hQ hR
  have hr₁ : reducedOptPolicy M ε₁ η nu₁ P Q R T t * reducedSales G η M t *
      (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₁ P Q R T t)) =
      reducedSales G η M t * (reducedOptPolicy M ε₁ η nu₁ P Q R T t *
        (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₁ P Q R T t))) := by ring
  have hr₂ : reducedOptPolicy M ε₁ η nu₂ P Q R T t * reducedSales G η M t *
      (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₂ P Q R T t)) =
      reducedSales G η M t * (reducedOptPolicy M ε₁ η nu₂ P Q R T t *
        (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₂ P Q R T t))) := by ring
  rw [hr₁, hr₂, h1, h2]
  have hslope : 0 ≤ M * ε₁ * Real.log (R t) * ∑ k ∈ Finset.range (T - t + 1), η ^ k :=
    mul_nonneg (mul_nonneg (mul_nonneg hM hε) (Real.log_pos hR).le)
      (sum_range_pow_pos_of_nonneg hη (T - t)).le
  have ha₁ : (-1 : ℝ) ≤ reducedCoeffA M ε₁ η nu₁ (Real.log (R t)) T t := by
    rw [reducedCoeffA_def]; nlinarith
  have ha₂ : (-1 : ℝ) ≤ reducedCoeffA M ε₁ η nu₂ (Real.log (R t)) T t := by
    rw [reducedCoeffA_def]; nlinarith
  have ha_le : reducedCoeffA M ε₁ η nu₁ (Real.log (R t)) T t ≤
      reducedCoeffA M ε₁ η nu₂ (Real.log (R t)) T t := by
    rw [reducedCoeffA_def, reducedCoeffA_def]; nlinarith
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      ((lambertW_budget_term_strictMonoOn (div_pos hQ hP)).monotoneOn ha₁ ha₂ ha_le)
      (inv_nonneg.mpr (Real.log_pos hR).le)) hN

private lemma budgetSummand_opt_lt {G : ℕ → ℝ} {η M ε₁ nu₁ nu₂ : ℝ}
    (hη : 0 ≤ η) (hM : 0 < M) (hε : 0 < ε₁) (hnu₁ : 0 ≤ nu₁) (hnu : nu₁ < nu₂)
    {P Q R : ℕ → ℝ} (T t : ℕ) (hN : 0 < reducedSales G η M t)
    (hP : 0 < P t) (hQ : 0 < Q t) (hR : 1 < R t) :
    reducedOptPolicy M ε₁ η nu₁ P Q R T t * reducedSales G η M t *
        (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₁ P Q R T t)) <
      reducedOptPolicy M ε₁ η nu₂ P Q R T t * reducedSales G η M t *
        (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₂ P Q R T t)) := by
  have h1 := budgetTerm_opt_rew (M := M) (ε₁ := ε₁) (η := η) (nu₀ := nu₁) T t hP hQ hR
  have h2 := budgetTerm_opt_rew (M := M) (ε₁ := ε₁) (η := η) (nu₀ := nu₂) T t hP hQ hR
  have hr₁ : reducedOptPolicy M ε₁ η nu₁ P Q R T t * reducedSales G η M t *
      (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₁ P Q R T t)) =
      reducedSales G η M t * (reducedOptPolicy M ε₁ η nu₁ P Q R T t *
        (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₁ P Q R T t))) := by ring
  have hr₂ : reducedOptPolicy M ε₁ η nu₂ P Q R T t * reducedSales G η M t *
      (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₂ P Q R T t)) =
      reducedSales G η M t * (reducedOptPolicy M ε₁ η nu₂ P Q R T t *
        (1 - logitProb1 (P t) (Q t) (R t) (reducedOptPolicy M ε₁ η nu₂ P Q R T t))) := by ring
  rw [hr₁, hr₂, h1, h2]
  have hslope : 0 < M * ε₁ * Real.log (R t) * ∑ k ∈ Finset.range (T - t + 1), η ^ k :=
    mul_pos (mul_pos (mul_pos hM hε) (Real.log_pos hR)) (sum_range_pow_pos_of_nonneg hη (T - t))
  have ha₁ : (-1 : ℝ) ≤ reducedCoeffA M ε₁ η nu₁ (Real.log (R t)) T t := by
    rw [reducedCoeffA_def]; nlinarith
  have ha₂ : (-1 : ℝ) ≤ reducedCoeffA M ε₁ η nu₂ (Real.log (R t)) T t := by
    rw [reducedCoeffA_def]; nlinarith
  have ha_lt : reducedCoeffA M ε₁ η nu₁ (Real.log (R t)) T t <
      reducedCoeffA M ε₁ η nu₂ (Real.log (R t)) T t := by
    rw [reducedCoeffA_def, reducedCoeffA_def]; nlinarith
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (lambertW_budget_term_strictMonoOn (div_pos hQ hP) ha₁ ha₂ ha_lt)
      (inv_pos.mpr (Real.log_pos hR))) hN

/-- Lambert `W` closed form for total optimal incentive expenditure summed over `[t₀ + 1, T]`. -/
theorem reducedTotalBudget_opt_eq_lambertW_sum (G : ℕ → ℝ) (η M ε₁ nu₀ : ℝ)
    (P Q R : ℕ → ℝ) (t₀ T : ℕ) (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t) (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t) :
    reducedTotalBudget G η M P Q R (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ T =
      ∑ t ∈ Finset.Icc (t₀ + 1) T, reducedSales G η M t * (Real.log (R t))⁻¹ *
        ((reducedCoeffA M ε₁ η nu₀ (Real.log (R t)) T t * Real.lambertW ((Q t / P t) *
            Real.exp (reducedCoeffA M ε₁ η nu₀ (Real.log (R t)) T t)) - Real.lambertW
            ((Q t / P t) * Real.exp (reducedCoeffA M ε₁ η nu₀ (Real.log (R t)) T t)) ^ 2) /
          (1 + Real.lambertW ((Q t / P t) *
            Real.exp (reducedCoeffA M ε₁ η nu₀ (Real.log (R t)) T t)))) := by
  rw [reducedTotalBudget_def]; refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [mul_right_comm, budgetTerm_opt_rew T t (hP t ht) (hQ t ht) (hR t ht)]; ring

/-- Total incentive expenditure along the optimal policy is monotone on `nu₀ ≥ 0`. -/
theorem reducedTotalBudget_opt_monoOn (G : ℕ → ℝ) {η M ε₁ : ℝ}
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hε : 0 ≤ ε₁)
    (P Q R : ℕ → ℝ) (t₀ T : ℕ)
    (hN : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ reducedSales G η M t)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t) :
    MonotoneOn (fun nu₀ ↦
      reducedTotalBudget G η M P Q R
        (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ T) (Set.Ici 0) := by
  intro nu₁ hnu₁ nu₂ _ hnu
  dsimp only
  rw [reducedTotalBudget_def, reducedTotalBudget_def]
  exact Finset.sum_le_sum fun t ht ↦
    budgetSummand_opt_le hη hM hε hnu₁ hnu T t (hN t ht) (hP t ht) (hQ t ht) (hR t ht)

/-- Total incentive expenditure along the optimal policy is strictly increasing on `nu₀ ≥ 0`
whenever at least one period has strictly positive new sales. -/
theorem reducedTotalBudget_opt_strictMonoOn (G : ℕ → ℝ) {η M ε₁ : ℝ}
    (hη : 0 ≤ η) (hM : 0 < M) (hε : 0 < ε₁)
    (P Q R : ℕ → ℝ) (t₀ T : ℕ)
    (hN : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ reducedSales G η M t)
    (hN_pos : ∃ t ∈ Finset.Icc (t₀ + 1) T, 0 < reducedSales G η M t)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t) :
    StrictMonoOn (fun nu₀ ↦
      reducedTotalBudget G η M P Q R
        (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ T) (Set.Ici 0) := by
  intro nu₁ hnu₁ nu₂ _ hnu
  dsimp only
  obtain ⟨tstar, htstar, hNt⟩ := hN_pos
  rw [reducedTotalBudget_def, reducedTotalBudget_def]
  refine Finset.sum_lt_sum (fun t ht ↦
      budgetSummand_opt_le hη hM.le hε.le hnu₁ hnu.le T t
        (hN t ht) (hP t ht) (hQ t ht) (hR t ht))
    ⟨tstar, htstar,
      budgetSummand_opt_lt hη hM hε hnu₁ hnu T tstar hNt
        (hP tstar htstar) (hQ tstar htstar) (hR tstar htstar)⟩

/-- Scalar unimodal Lagrangian minimization: the Lambert `W` control minimizes
`u * (1 - P₁(u)) + w * P₁(u)` over all `u : ℝ`. -/
theorem scalar_lagrangian_le_opt {P Q R : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 1 < R)
    (w u : ℝ) :
    let uStar := reducedOptControl (w * Real.log R - 1) (-Q / P) (Real.log R)
    uStar * (1 - logitProb1 P Q R uStar) + w * logitProb1 P Q R uStar ≤
      u * (1 - logitProb1 P Q R u) + w * logitProb1 P Q R u := by
  intro uStar
  let φ : ℝ → ℝ := fun x ↦ x * (1 - logitProb1 P Q R x) + w * logitProb1 P Q R x
  have hderiv : ∀ x : ℝ, HasDerivAt φ ((1 - logitProb1 P Q R x) * logitProb1 P Q R x *
      (Q * Real.exp (x * Real.log R) / P + Real.log R * x - (w * Real.log R - 1))) x := by
    intro x
    have hp := hasDerivAt_logitProb1 hP hQ R x
    have h1p : HasDerivAt (fun t ↦ 1 - logitProb1 P Q R t)
        (0 - (-logitProb1 P Q R x * (1 - logitProb1 P Q R x) * Real.log R)) x :=
      (hasDerivAt_const x 1).fun_sub hp
    refine (((hasDerivAt_id x).fun_mul h1p).fun_add (hp.const_mul w)).congr_deriv ?_
    change 1 * (1 - logitProb1 P Q R x) + id x * (0 - -logitProb1 P Q R x *
        (1 - logitProb1 P Q R x) * Real.log R) +
        w * (-logitProb1 P Q R x * (1 - logitProb1 P Q R x) * Real.log R) = _
    rw [id_eq, logitProb1_def]
    have hden : P + Q * Real.exp (x * Real.log R) ≠ 0 := by positivity
    field_simp [hP.ne', hden]; ring
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  have hroot : Q * Real.exp (uStar * Real.log R) / P + Real.log R * uStar -
      (w * Real.log R - 1) = 0 := by
    have heq := (reducedOptControl_eq_iff hP hQ hR (w * Real.log R - 1) uStar).mpr rfl
    linarith
  have hlog : 0 < Real.log R := Real.log_pos hR
  have hanti : StrictAntiOn φ (Set.Iic uStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic uStar) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Iic] at hx; rw [(hderiv x).deriv]
    have h1p : 0 < 1 - logitProb1 P Q R x := sub_pos.mpr (logitProb1_lt_one hP hQ R x)
    have hexp : Real.exp (x * Real.log R) < Real.exp (uStar * Real.log R) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (Set.mem_Iio.mp hx) hlog)
    have hdiv : Q * Real.exp (x * Real.log R) / P < Q * Real.exp (uStar * Real.log R) / P :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hexp hQ) hP
    exact mul_neg_of_pos_of_neg (mul_pos h1p (logitProb1_pos hP hQ R x))
      (by nlinarith [Set.mem_Iio.mp hx])
  have hmono : StrictMonoOn φ (Set.Ici uStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici uStar) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [(hderiv x).deriv]
    have h1p : 0 < 1 - logitProb1 P Q R x := sub_pos.mpr (logitProb1_lt_one hP hQ R x)
    have hexp : Real.exp (uStar * Real.log R) < Real.exp (x * Real.log R) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (Set.mem_Ioi.mp hx) hlog)
    have hdiv : Q * Real.exp (uStar * Real.log R) / P < Q * Real.exp (x * Real.log R) / P :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hexp hQ) hP
    exact mul_pos (mul_pos h1p (logitProb1_pos hP hQ R x)) (by nlinarith [Set.mem_Ioi.mp hx])
  rcases le_total u uStar with hu | hu
  · exact hanti.antitoneOn hu Set.self_mem_Iic hu
  · exact hmono.monotoneOn Set.self_mem_Ici hu hu

/-- Global optimality of the Lambert `W` policy: if `nu₀ ≥ 0` achieves the emission target `Ebar`,
then any control achieving cumulative emissions `≤ Ebar` incurs at least as much total budget. -/
theorem reducedOptControl_isGlobalMin (G : ℕ → ℝ) {η M ε₁ nu₀ : ℝ} (hnu : 0 ≤ nu₀)
    (P Q R : ℕ → ℝ) (t₀ T : ℕ) (S₁₀ E₀ Ebar : ℝ)
    (hN : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ reducedSales G η M t)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t)
    (htarget : reducedCumEmission G η M ε₁ P Q R
      (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ S₁₀ E₀ T = Ebar)
    {u : ℕ → ℝ}
    (hfeas : reducedCumEmission G η M ε₁ P Q R u t₀ S₁₀ E₀ T ≤ Ebar) :
    reducedTotalBudget G η M P Q R (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ T ≤
      reducedTotalBudget G η M P Q R u t₀ T := by
  by_cases hT : t₀ ≤ T
  · let uStar := reducedOptPolicy M ε₁ η nu₀ P Q R T
    have hpt : ∀ t ∈ Finset.Icc (t₀ + 1) T,
        uStar t * reducedSales G η M t * (1 - logitProb1 (P t) (Q t) (R t) (uStar t)) +
          nu₀ * ((M * ε₁ * ∑ k ∈ Finset.range (T - t + 1), η ^ k) *
            reducedSales G η M t * logitProb1 (P t) (Q t) (R t) (uStar t)) ≤
        u t * reducedSales G η M t * (1 - logitProb1 (P t) (Q t) (R t) (u t)) +
          nu₀ * ((M * ε₁ * ∑ k ∈ Finset.range (T - t + 1), η ^ k) *
            reducedSales G η M t * logitProb1 (P t) (Q t) (R t) (u t)) := by
      intro t ht
      let w := nu₀ * (M * ε₁ * ∑ k ∈ Finset.range (T - t + 1), η ^ k)
      have hsc := scalar_lagrangian_le_opt (hP t ht) (hQ t ht) (hR t ht) w (u t)
      have huStar : reducedOptControl (w * Real.log (R t) - 1) (-Q t / P t) (Real.log (R t)) =
          uStar t := by
        dsimp [uStar, w]; rw [reducedOptPolicy_def, reducedCoeffA_def]; congr 1; ring
      rw [huStar] at hsc
      have hmul := mul_le_mul_of_nonneg_left hsc (hN t ht)
      have h1 : reducedSales G η M t * (uStar t * (1 - logitProb1 (P t) (Q t) (R t) (uStar t)) +
          w * logitProb1 (P t) (Q t) (R t) (uStar t)) = uStar t * reducedSales G η M t *
          (1 - logitProb1 (P t) (Q t) (R t) (uStar t)) + nu₀ * ((M * ε₁ *
          ∑ k ∈ Finset.range (T - t + 1), η ^ k) * reducedSales G η M t *
          logitProb1 (P t) (Q t) (R t) (uStar t)) := by dsimp [w]; ring
      have h2 : reducedSales G η M t * (u t * (1 - logitProb1 (P t) (Q t) (R t) (u t)) +
          w * logitProb1 (P t) (Q t) (R t) (u t)) = u t * reducedSales G η M t *
          (1 - logitProb1 (P t) (Q t) (R t) (u t)) + nu₀ * ((M * ε₁ *
          ∑ k ∈ Finset.range (T - t + 1), η ^ k) * reducedSales G η M t *
          logitProb1 (P t) (Q t) (R t) (u t)) := by dsimp [w]; ring
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hE_star := reducedCumEmission_eq_weighted_sum G η M ε₁ P Q R uStar hT S₁₀ E₀
    have hE_u := reducedCumEmission_eq_weighted_sum G η M ε₁ P Q R u hT S₁₀ E₀
    have hnuE : nu₀ * reducedCumEmission G η M ε₁ P Q R u t₀ S₁₀ E₀ T ≤
        nu₀ * reducedCumEmission G η M ε₁ P Q R uStar t₀ S₁₀ E₀ T :=
      mul_le_mul_of_nonneg_left (hfeas.trans_eq htarget.symm) hnu
    have hnuS :
        nu₀ * ∑ t ∈ Finset.Icc (t₀ + 1) T,
            (M * ε₁ * ∑ k ∈ Finset.range (T - t + 1), η ^ k) *
              reducedSales G η M t * logitProb1 (P t) (Q t) (R t) (u t) ≤
          nu₀ * ∑ t ∈ Finset.Icc (t₀ + 1) T,
            (M * ε₁ * ∑ k ∈ Finset.range (T - t + 1), η ^ k) *
              reducedSales G η M t * logitProb1 (P t) (Q t) (R t) (uStar t) := by nlinarith
    rw [reducedTotalBudget_def, reducedTotalBudget_def]
    linarith
  · have hIcc : Finset.Icc (t₀ + 1) T = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [reducedTotalBudget_def, hIcc]

/-- ICEV-ban floor cumulative emissions `E_BI` (zero thermal sales after `t₀`). -/
noncomputable def reducedBanEmission (η M ε₁ : ℝ) (t₀ T : ℕ) (S₁₀ E₀ : ℝ) : ℝ :=
  E₀ + M * ε₁ * (∑ t ∈ Finset.Icc (t₀ + 1) T, η ^ (t - t₀)) * S₁₀

/-- Definitional unfolding of `reducedBanEmission`. -/
theorem reducedBanEmission_def (η M ε₁ : ℝ) (t₀ T : ℕ) (S₁₀ E₀ : ℝ) :
    reducedBanEmission η M ε₁ t₀ T S₁₀ E₀ =
      E₀ + M * ε₁ * (∑ t ∈ Finset.Icc (t₀ + 1) T, η ^ (t - t₀)) * S₁₀ := rfl

/-- Upper limiting cumulative emissions as `nu₀ → -∞` (full thermal new-sales share). -/
noncomputable def reducedMaxEmission (G : ℕ → ℝ) (η M ε₁ : ℝ) (t₀ T : ℕ) (S₁₀ E₀ : ℝ) : ℝ :=
  reducedBanEmission η M ε₁ t₀ T S₁₀ E₀ +
    ∑ τ ∈ Finset.Icc (t₀ + 1) T,
      (M * ε₁ * ∑ k ∈ Finset.range (T - τ + 1), η ^ k) * reducedSales G η M τ

/-- Definitional unfolding of `reducedMaxEmission`. -/
theorem reducedMaxEmission_def (G : ℕ → ℝ) (η M ε₁ : ℝ) (t₀ T : ℕ) (S₁₀ E₀ : ℝ) :
    reducedMaxEmission G η M ε₁ t₀ T S₁₀ E₀ =
      reducedBanEmission η M ε₁ t₀ T S₁₀ E₀ +
        ∑ τ ∈ Finset.Icc (t₀ + 1) T,
          (M * ε₁ * ∑ k ∈ Finset.range (T - τ + 1), η ^ k) * reducedSales G η M τ := rfl

/-- Any admissible control produces cumulative emissions strictly below `reducedMaxEmission`
whenever at least one period has strictly positive new sales. -/
theorem reducedCumEmission_lt_maxEmission (G : ℕ → ℝ) {η M ε₁ : ℝ}
    (hη : 0 ≤ η) (hM : 0 < M) (hε : 0 < ε₁)
    (P Q R u : ℕ → ℝ) {t₀ T : ℕ} (S₁₀ E₀ : ℝ)
    (hN : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ reducedSales G η M t)
    (hN_pos : ∃ t ∈ Finset.Icc (t₀ + 1) T, 0 < reducedSales G η M t)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t) :
    reducedCumEmission G η M ε₁ P Q R u t₀ S₁₀ E₀ T <
      reducedMaxEmission G η M ε₁ t₀ T S₁₀ E₀ := by
  obtain ⟨tstar, htstar, hNt⟩ := hN_pos
  have hT : t₀ ≤ T := by have := Finset.mem_Icc.mp htstar; omega
  rw [reducedCumEmission_eq_weighted_sum G η M ε₁ P Q R u hT S₁₀ E₀,
    reducedMaxEmission_def, reducedBanEmission_def]
  refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum (fun τ hτ ↦ ?_) ⟨tstar, htstar, ?_⟩)
  · have hcoeff : 0 ≤ (M * ε₁ * ∑ k ∈ Finset.range (T - τ + 1), η ^ k) *
        reducedSales G η M τ :=
      mul_nonneg (mul_nonneg (mul_nonneg hM.le hε.le)
        (sum_range_pow_pos_of_nonneg hη (T - τ)).le) (hN τ hτ)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left
      (logitProb1_lt_one (hP τ hτ) (hQ τ hτ) _ _).le hcoeff
  · have hcoeff : 0 < (M * ε₁ * ∑ k ∈ Finset.range (T - tstar + 1), η ^ k) *
        reducedSales G η M tstar :=
      mul_pos (mul_pos (mul_pos hM hε) (sum_range_pow_pos_of_nonneg hη (T - tstar))) hNt
    simpa [mul_assoc] using mul_lt_mul_of_pos_left
      (logitProb1_lt_one (hP tstar htstar) (hQ tstar htstar) _ _) hcoeff

private lemma continuous_inv_one_add_lambertW_arg {B s : ℝ} (hB : 0 < B) :
    Continuous (fun nu₀ : ℝ ↦ (1 + Real.lambertW (B * Real.exp (s * nu₀ - 1)))⁻¹) := by
  refine continuous_iff_continuousAt.mpr fun nu₀ ↦ ?_
  have harg_pos : 0 < B * Real.exp (s * nu₀ - 1) := mul_pos hB (Real.exp_pos _)
  have hW_pos : 0 < Real.lambertW (B * Real.exp (s * nu₀ - 1)) := Real.lambertW_pos harg_pos
  have h1W : 1 + Real.lambertW (B * Real.exp (s * nu₀ - 1)) ≠ 0 := by positivity
  have harg : ContinuousAt (fun x : ℝ ↦ B * Real.exp (s * x - 1)) nu₀ :=
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub continuous_const))).continuousAt
  have hW : ContinuousAt (fun x : ℝ ↦ Real.lambertW (B * Real.exp (s * x - 1))) nu₀ :=
    (Real.continuousAt_lambertW (neg_exp_neg_one_lt_pos harg_pos)).comp
      (x := nu₀) harg
  exact (continuousAt_const.add hW).inv₀ h1W

/-- Lambert `W` closed form for optimal cumulative CO₂ emissions as a function of `nu₀`. -/
theorem reducedCumEmission_opt_eq_lambertW_sum (G : ℕ → ℝ) (η M ε₁ : ℝ)
    (P Q R : ℕ → ℝ) {t₀ T : ℕ} (hT : t₀ ≤ T) (S₁₀ E₀ : ℝ)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t) :
    (fun nu₀ ↦ reducedCumEmission G η M ε₁ P Q R
      (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ S₁₀ E₀ T) =
    fun nu₀ ↦ reducedBanEmission η M ε₁ t₀ T S₁₀ E₀ +
      ∑ τ ∈ Finset.Icc (t₀ + 1) T,
        (M * ε₁ * ∑ k ∈ Finset.range (T - τ + 1), η ^ k) * reducedSales G η M τ *
          (1 + Real.lambertW ((Q τ / P τ) * Real.exp (M * ε₁ * Real.log (R τ) *
            (∑ k ∈ Finset.range (T - τ + 1), η ^ k) * nu₀ - 1)))⁻¹ := by
  ext nu₀
  rw [reducedCumEmission_eq_weighted_sum G η M ε₁ P Q R _ hT S₁₀ E₀, reducedBanEmission_def]
  congr 1; refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  rw [reducedOptPolicy_def, logitProb1_reducedOptControl (hP τ hτ) (hQ τ hτ) (hR τ hτ),
    reducedLambertW_def, reducedCoeffA_def, show -(-Q τ / P τ) = Q τ / P τ by ring]
  congr 2; ring_nf

private lemma continuous_sum_of_mem {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; rw [Finset.sum_insert ha]
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_of_mem {α : Type*} {F : Filter ℝ} (s : Finset α)
    (f : α → ℝ → ℝ) (l : α → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (l i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; rw [Finset.sum_insert ha]
      rw [hsum, Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of cumulative emissions along the optimal policy as a function of `nu₀`. -/
theorem continuous_reducedCumEmission_opt (G : ℕ → ℝ) (η M ε₁ : ℝ)
    (P Q R : ℕ → ℝ) {t₀ T : ℕ} (hT : t₀ ≤ T) (S₁₀ E₀ : ℝ)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t) :
    Continuous (fun nu₀ ↦
      reducedCumEmission G η M ε₁ P Q R
        (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ S₁₀ E₀ T) := by
  rw [reducedCumEmission_opt_eq_lambertW_sum G η M ε₁ P Q R hT S₁₀ E₀ hP hQ hR]
  exact continuous_const.add (continuous_sum_of_mem _ _ fun τ hτ ↦
    continuous_const.mul (continuous_inv_one_add_lambertW_arg (div_pos (hQ τ hτ) (hP τ hτ))))

/-- As `nu₀ → +∞`, optimal cumulative emissions converge to the ICEV-ban floor `E_BI`. -/
theorem tendsto_reducedCumEmission_opt_atTop (G : ℕ → ℝ) {η M ε₁ : ℝ}
    (hη : 0 ≤ η) (hM : 0 < M) (hε : 0 < ε₁)
    (P Q R : ℕ → ℝ) {t₀ T : ℕ} (hT : t₀ ≤ T) (S₁₀ E₀ : ℝ)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t) :
    Tendsto
      (fun nu₀ ↦ reducedCumEmission G η M ε₁ P Q R
        (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ S₁₀ E₀ T)
      atTop (𝓝 (reducedBanEmission η M ε₁ t₀ T S₁₀ E₀)) := by
  rw [reducedCumEmission_opt_eq_lambertW_sum G η M ε₁ P Q R hT S₁₀ E₀ hP hQ hR]
  have hzero : Tendsto
      (fun nu₀ : ℝ ↦ ∑ τ ∈ Finset.Icc (t₀ + 1) T,
        (M * ε₁ * ∑ k ∈ Finset.range (T - τ + 1), η ^ k) * reducedSales G η M τ *
          (1 + Real.lambertW ((Q τ / P τ) * Real.exp (M * ε₁ * Real.log (R τ) *
            (∑ k ∈ Finset.range (T - τ + 1), η ^ k) * nu₀ - 1)))⁻¹)
      atTop (𝓝 (∑ _τ ∈ Finset.Icc (t₀ + 1) T, (0 : ℝ))) := by
    refine tendsto_sum_of_mem _ _ _ fun τ hτ ↦ ?_
    have hs : 0 < M * ε₁ * Real.log (R τ) * ∑ k ∈ Finset.range (T - τ + 1), η ^ k :=
      mul_pos (mul_pos (mul_pos hM hε) (Real.log_pos (hR τ hτ)))
        (sum_range_pow_pos_of_nonneg hη (T - τ))
    have hlin : Tendsto (fun nu₀ : ℝ ↦
        M * ε₁ * Real.log (R τ) * (∑ k ∈ Finset.range (T - τ + 1), η ^ k) * nu₀ - 1)
        atTop atTop := (tendsto_id.const_mul_atTop hs).atTop_add tendsto_const_nhds
    have harg : Tendsto (fun nu₀ : ℝ ↦ (Q τ / P τ) * Real.exp (M * ε₁ * Real.log (R τ) *
        (∑ k ∈ Finset.range (T - τ + 1), η ^ k) * nu₀ - 1)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp hlin).const_mul_atTop (div_pos (hQ τ hτ) (hP τ hτ))
    have h1W : Tendsto (fun nu₀ : ℝ ↦ 1 + Real.lambertW ((Q τ / P τ) *
        Real.exp (M * ε₁ * Real.log (R τ) * (∑ k ∈ Finset.range (T - τ + 1), η ^ k) * nu₀ - 1)))
        atTop atTop := tendsto_const_nhds.add_atTop (Real.tendsto_lambertW_atTop.comp harg)
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1W)
  simpa using tendsto_const_nhds.add hzero

/-- As `nu₀ → -∞`, optimal cumulative emissions converge to `reducedMaxEmission`. -/
theorem tendsto_reducedCumEmission_opt_atBot (G : ℕ → ℝ) {η M ε₁ : ℝ}
    (hη : 0 ≤ η) (hM : 0 < M) (hε : 0 < ε₁)
    (P Q R : ℕ → ℝ) {t₀ T : ℕ} (hT : t₀ ≤ T) (S₁₀ E₀ : ℝ)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t) :
    Tendsto
      (fun nu₀ ↦ reducedCumEmission G η M ε₁ P Q R
        (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ S₁₀ E₀ T)
      atBot (𝓝 (reducedMaxEmission G η M ε₁ t₀ T S₁₀ E₀)) := by
  rw [reducedCumEmission_opt_eq_lambertW_sum G η M ε₁ P Q R hT S₁₀ E₀ hP hQ hR,
    reducedMaxEmission_def]
  refine tendsto_const_nhds.add (tendsto_sum_of_mem _ _ _ fun τ hτ ↦ ?_)
  have hs : 0 < M * ε₁ * Real.log (R τ) * ∑ k ∈ Finset.range (T - τ + 1), η ^ k :=
    mul_pos (mul_pos (mul_pos hM hε) (Real.log_pos (hR τ hτ)))
      (sum_range_pow_pos_of_nonneg hη (T - τ))
  have hneg_lin : Tendsto (fun nu₀ : ℝ ↦ -(M * ε₁ * Real.log (R τ) *
      (∑ k ∈ Finset.range (T - τ + 1), η ^ k) * nu₀ - 1)) atBot atTop := by
    have h1 := (tendsto_neg_atBot_atTop.const_mul_atTop hs).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))
    convert h1 using 1; ext nu₀; ring
  have hexp : Tendsto (fun nu₀ : ℝ ↦ Real.exp (M * ε₁ * Real.log (R τ) *
      (∑ k ∈ Finset.range (T - τ + 1), η ^ k) * nu₀ - 1)) atBot (𝓝 0) := by
    simpa [Function.comp_def, neg_neg] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hneg_lin
  have harg : Tendsto (fun nu₀ : ℝ ↦ (Q τ / P τ) * Real.exp (M * ε₁ * Real.log (R τ) *
      (∑ k ∈ Finset.range (T - τ + 1), η ^ k) * nu₀ - 1)) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Q τ / P τ)).mul hexp
  have hW : Tendsto (fun nu₀ : ℝ ↦ Real.lambertW ((Q τ / P τ) * Real.exp (M * ε₁ *
      Real.log (R τ) * (∑ k ∈ Finset.range (T - τ + 1), η ^ k) * nu₀ - 1))) atBot (𝓝 0) := by
    have h0 : -Real.exp (-1) < (0 : ℝ) := neg_lt_zero.mpr (Real.exp_pos (-1))
    simpa [Function.comp_def, Real.lambertW_zero] using
      (Real.continuousAt_lambertW h0).tendsto.comp harg
  have hinv : Tendsto (fun nu₀ : ℝ ↦ (1 + Real.lambertW ((Q τ / P τ) * Real.exp (M * ε₁ *
      Real.log (R τ) * (∑ k ∈ Finset.range (T - τ + 1), η ^ k) * nu₀ - 1)))⁻¹) atBot (𝓝 1) := by
    have hden : Tendsto (fun nu₀ : ℝ ↦ 1 + Real.lambertW ((Q τ / P τ) * Real.exp (M * ε₁ *
        Real.log (R τ) * (∑ k ∈ Finset.range (T - τ + 1), η ^ k) * nu₀ - 1)))
        atBot (𝓝 (1 + 0)) := tendsto_const_nhds.add hW
    simpa using hden.inv₀ (by norm_num)
  simpa using tendsto_const_nhds.mul hinv

/-- Existence and uniqueness of the shooting parameter `nu₀` hitting any target `Ebar` strictly
between the ICEV-ban floor `reducedBanEmission` and the upper limit `reducedMaxEmission`. -/
theorem existsUnique_shooting_nu₀ (G : ℕ → ℝ) {η M ε₁ : ℝ}
    (hη : 0 ≤ η) (hM : 0 < M) (hε : 0 < ε₁)
    (P Q R : ℕ → ℝ) {t₀ T : ℕ} (S₁₀ E₀ Ebar : ℝ)
    (hN : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ reducedSales G η M t)
    (hN_pos : ∃ t ∈ Finset.Icc (t₀ + 1) T, 0 < reducedSales G η M t)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t)
    (hlow : reducedBanEmission η M ε₁ t₀ T S₁₀ E₀ < Ebar)
    (hhigh : Ebar < reducedMaxEmission G η M ε₁ t₀ T S₁₀ E₀) :
    ∃! nu₀ : ℝ,
      reducedCumEmission G η M ε₁ P Q R
        (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ S₁₀ E₀ T = Ebar := by
  obtain ⟨tstar, htstar, hNt⟩ := hN_pos
  have hN_pos' : ∃ t ∈ Finset.Icc (t₀ + 1) T, 0 < reducedSales G η M t := ⟨tstar, htstar, hNt⟩
  have hT : t₀ ≤ T := by have := Finset.mem_Icc.mp htstar; omega
  let f : ℝ → ℝ := fun nu₀ ↦
    reducedCumEmission G η M ε₁ P Q R (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ S₁₀ E₀ T
  have hanti : StrictAnti f :=
    reducedCumEmission_opt_strictAnti G hη hM hε P Q R S₁₀ E₀ hN hN_pos' hP hQ hR
  have hcont : Continuous f := continuous_reducedCumEmission_opt G η M ε₁ P Q R hT S₁₀ E₀ hP hQ hR
  have htop := tendsto_reducedCumEmission_opt_atTop G hη hM hε P Q R hT S₁₀ E₀ hP hQ hR
  have hbot := tendsto_reducedCumEmission_opt_atBot G hη hM hε P Q R hT S₁₀ E₀ hP hQ hR
  obtain ⟨b, hb⟩ := (htop.eventually (gt_mem_nhds hlow)).exists
  obtain ⟨a, ha⟩ := (hbot.eventually (lt_mem_nhds hhigh)).exists
  have hab : a ≤ b := by
    by_contra hba
    have hfab := hanti (lt_of_not_ge hba)
    linarith
  have hmem : -Ebar ∈ Set.Icc ((-f) a) ((-f) b) := ⟨by dsimp; linarith, by dsimp; linarith⟩
  obtain ⟨nu₀, _, hnu₀⟩ := intermediate_value_Icc hab hcont.neg.continuousOn hmem
  have hEq : f nu₀ = Ebar := by have hneg : -f nu₀ = -Ebar := hnu₀; linarith
  exact ⟨nu₀, hEq, fun nu₁ hnu₁ ↦ hanti.injective (hnu₁.trans hEq.symm)⟩

/-- Shooting parameter existence and uniqueness for any target `Ebar` strictly above the ICEV-ban
floor and at most the zero-incentive emission level. -/
theorem existsUnique_shooting_nu₀_of_le_zero (G : ℕ → ℝ) {η M ε₁ : ℝ}
    (hη : 0 ≤ η) (hM : 0 < M) (hε : 0 < ε₁)
    (P Q R : ℕ → ℝ) {t₀ T : ℕ} (S₁₀ E₀ Ebar : ℝ)
    (hN : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ reducedSales G η M t)
    (hN_pos : ∃ t ∈ Finset.Icc (t₀ + 1) T, 0 < reducedSales G η M t)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t)
    (hlow : reducedBanEmission η M ε₁ t₀ T S₁₀ E₀ < Ebar)
    (hhigh : Ebar ≤ reducedCumEmission G η M ε₁ P Q R (fun _ ↦ 0) t₀ S₁₀ E₀ T) :
    ∃! nu₀ : ℝ,
      reducedCumEmission G η M ε₁ P Q R
        (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ S₁₀ E₀ T = Ebar :=
  existsUnique_shooting_nu₀ G hη hM hε P Q R S₁₀ E₀ Ebar hN hN_pos hP hQ hR hlow
    (lt_of_le_of_lt hhigh (reducedCumEmission_lt_maxEmission G hη hM hε P Q R _ S₁₀ E₀ hN
      hN_pos hP hQ))

/-- Nonnegative shooting parameter existence and uniqueness when the target `Ebar` lies strictly
above `reducedBanEmission` and at most the `nu₀ = 0` emission level. -/
theorem existsUnique_shooting_nu₀_nonneg (G : ℕ → ℝ) {η M ε₁ : ℝ}
    (hη : 0 ≤ η) (hM : 0 < M) (hε : 0 < ε₁)
    (P Q R : ℕ → ℝ) {t₀ T : ℕ} (S₁₀ E₀ Ebar : ℝ)
    (hN : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ reducedSales G η M t)
    (hN_pos : ∃ t ∈ Finset.Icc (t₀ + 1) T, 0 < reducedSales G η M t)
    (hP : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < P t)
    (hQ : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 < Q t)
    (hR : ∀ t ∈ Finset.Icc (t₀ + 1) T, 1 < R t)
    (hlow : reducedBanEmission η M ε₁ t₀ T S₁₀ E₀ < Ebar)
    (hhigh : Ebar ≤ reducedCumEmission G η M ε₁ P Q R
      (reducedOptPolicy M ε₁ η 0 P Q R T) t₀ S₁₀ E₀ T) :
    ∃! nu₀ : ℝ, 0 ≤ nu₀ ∧
      reducedCumEmission G η M ε₁ P Q R
        (reducedOptPolicy M ε₁ η nu₀ P Q R T) t₀ S₁₀ E₀ T = Ebar := by
  obtain ⟨tstar, htstar, hNt⟩ := hN_pos
  have hN_pos' : ∃ t ∈ Finset.Icc (t₀ + 1) T, 0 < reducedSales G η M t := ⟨tstar, htstar, hNt⟩
  have hmax := reducedCumEmission_lt_maxEmission G hη hM hε P Q R
    (reducedOptPolicy M ε₁ η 0 P Q R T) S₁₀ E₀ hN hN_pos' hP hQ
  obtain ⟨nu₀, hnu₀, huniq⟩ := existsUnique_shooting_nu₀ G hη hM hε P Q R S₁₀ E₀ Ebar
    hN hN_pos' hP hQ hR hlow (lt_of_le_of_lt hhigh hmax)
  have h0 : 0 ≤ nu₀ := by
    by_contra hlt
    have hgt := reducedCumEmission_opt_strictAnti G hη hM hε P Q R S₁₀ E₀ hN hN_pos' hP hQ hR
      (lt_of_not_ge hlt)
    linarith
  exact ⟨nu₀, ⟨h0, hnu₀⟩, fun nu₁ ⟨_, hnu₁⟩ ↦ huniq nu₁ hnu₁⟩

end Papers.arxiv_2502_02622
