module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tania Daiana Tobares, Margarita Miguelina
   Mieras, Fabricio Orlando Sanchez Varretti, José Luis Iguain, Antonio José Ramirez-Pastor, "A
   physical model approach to order lot sizing", arXiv:2502.06856 (v1),
   https://arxiv.org/abs/2502.06856. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2502_06856.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mechanical Spring-Chain Equilibrium and Fixed-`N` Cost Minimization

Formalization of the linear-spring mechanical analogy and fixed-order-count continuous cost
minimization from Section `MBD` of `arXiv:2502.06856v1` under standard Lean axioms.

## Main declarations

- **Coordinate partial derivatives and critical point**: `hasDerivAt_reducedCost_coord`,
  `deriv_reducedCost_coord`, `deriv_reducedCost_eq_zero_iff`, `reducedCost_critical_iff_uniform`,
  `extendLastConfig_uniform_of_critical`.
- **Mechanical spring-chain force balance**: `particleNetForce_eq_mul_sub`,
  `particleNetForce_eq_zero_iff_uniform`.
- **Exact fixed-`N` quadratic lower bound and attainment**: `sum_sq_eq_mean_plus_variance`,
  `relaxedCost_ge_minCostFixedOrders`, `relaxedCost_eq_minCostFixedOrders_iff`,
  `relaxedCost_uniform_eq_minCostFixedOrders`.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2502.06856v1`), Section
`MBD` (`\label{MBD}`, `template.tex:147-188`, Fig. `\label{fig:resortes}`,
Eqs. `\label{min_config}`, `\label{min-conditions}`, `\label{minct}`).
-/

public section

namespace Papers.arxiv_2502_06856

/-! ### Coordinate partial derivatives of `reducedCost` and stationary point -/

private lemma sum_update_real {N : ℕ} (f : Fin N → ℝ) (i : Fin N) (y : ℝ) :
    (∑ j : Fin N, Function.update f i y j) = (∑ j : Fin N, f j) - f i + y := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (Function.update f i y) (Finset.mem_univ i)
  have herase :
      (∑ j ∈ Finset.univ.erase i, Function.update f i y j) =
        ∑ j ∈ Finset.univ.erase i, f j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) y f
  rw [Function.update_self, herase] at h2
  linarith

private lemma sum_update_sq {N : ℕ} (u : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    (∑ j : Fin N, Function.update u i t j ^ 2) = (∑ j : Fin N, u j ^ 2) - u i ^ 2 + t ^ 2 := by
  have hfn :
      (fun j : Fin N ↦ Function.update u i t j ^ 2) =
        Function.update (fun j : Fin N ↦ u j ^ 2) i (t ^ 2) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  simp_rw [congrFun hfn]
  exact sum_update_real (fun j : Fin N ↦ u j ^ 2) i (t ^ 2)

private lemma reducedCost_update_eq {N : ℕ} (co ch M : ℝ) (u : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    reducedCost co ch M (Function.update u i t) =
      ((N + 1 : ℕ) : ℝ) * co +
        ch / 2 *
          (((∑ j : Fin N, u j ^ 2) - u i ^ 2 + t ^ 2) +
            (M - ((∑ j : Fin N, u j) - u i + t)) ^ 2 - M) := by
  rw [reducedCost_def, sum_update_sq, sum_update_real]

/-- Coordinate derivative of the unconstrained `(N + 1)`-order reduced cost with respect to the
`i`-th independent order interval `u i` (`template.tex:168-174`). -/
theorem hasDerivAt_reducedCost_coord {N : ℕ} (co ch M : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun t ↦ reducedCost co ch M (Function.update u i t))
      (ch * (u i - (M - ∑ j : Fin N, u j))) (u i) := by
  have ht : HasDerivAt (fun t : ℝ ↦ t) 1 (u i) := hasDerivAt_id (u i)
  have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u i) (u i) := by
    convert ht.pow 2 using 1
    ring
  have hsq1 :
      HasDerivAt (fun t : ℝ ↦ (∑ j : Fin N, u j ^ 2) - u i ^ 2 + t ^ 2) (2 * u i) (u i) :=
    ht2.const_add _
  have hlin :
      HasDerivAt (fun t : ℝ ↦ M - ((∑ j : Fin N, u j) - u i + t)) (-1) (u i) := by
    have hadd : HasDerivAt (fun t : ℝ ↦ (∑ j : Fin N, u j) - u i + t) 1 (u i) := ht.const_add _
    convert (hasDerivAt_const (u i) M).sub hadd using 1
    ring
  have hsq2 :
      HasDerivAt (fun t : ℝ ↦ (M - ((∑ j : Fin N, u j) - u i + t)) ^ 2)
        (2 * (M - ∑ j : Fin N, u j) * (-1)) (u i) := by
    convert hlin.pow 2 using 1
    ring
  have hbr :
      HasDerivAt
        (fun t : ℝ ↦
          ((∑ j : Fin N, u j ^ 2) - u i ^ 2 + t ^ 2) +
            (M - ((∑ j : Fin N, u j) - u i + t)) ^ 2 - M)
        (2 * u i + 2 * (M - ∑ j : Fin N, u j) * (-1)) (u i) :=
    (hsq1.add hsq2).sub_const M
  have hall := (hbr.const_mul (ch / 2)).const_add (((N + 1 : ℕ) : ℝ) * co)
  rw [← funext (reducedCost_update_eq co ch M u i)] at hall
  convert hall using 1
  ring

/-- Closed-form partial derivative `(∂C_T / ∂n_i)` of `reducedCost` evaluated at `u`
(`template.tex:172-177`). -/
theorem deriv_reducedCost_coord {N : ℕ} (co ch M : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    deriv (fun t ↦ reducedCost co ch M (Function.update u i t)) (u i) =
      ch * (u i - (M - ∑ j : Fin N, u j)) :=
  (hasDerivAt_reducedCost_coord co ch M u i).deriv

/-- First-order stationarity condition `(∂C_T / ∂n_i) = 0 ↔ n_i = M - ∑_{j=1}^{N-1} n_j`
(`template.tex:172-179`, Eq. `min-conditions`). -/
theorem deriv_reducedCost_eq_zero_iff {N : ℕ} (co : ℝ) {ch : ℝ} (hch : ch ≠ 0) (M : ℝ)
    (u : Fin N → ℝ) (i : Fin N) :
    deriv (fun t ↦ reducedCost co ch M (Function.update u i t)) (u i) = 0 ↔
      u i = M - ∑ j : Fin N, u j := by
  rw [deriv_reducedCost_coord, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hch, fun h ↦ Or.inr h⟩

/-- Simultaneous stationarity of all `N` independent coordinates of `reducedCost` holds if and
only if every coordinate equals `M / (N + 1)` (`template.tex:176-180`, Eq. `min_config`). -/
theorem reducedCost_critical_iff_uniform {N : ℕ} (co : ℝ) {ch : ℝ} (hch : ch ≠ 0) (M : ℝ)
    (u : Fin N → ℝ) :
    (∀ i : Fin N, deriv (fun t ↦ reducedCost co ch M (Function.update u i t)) (u i) = 0) ↔
      ∀ i : Fin N, u i = M / ((N + 1 : ℕ) : ℝ) := by
  simp_rw [deriv_reducedCost_eq_zero_iff co hch M u]
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  constructor
  · intro h
    have hsum : (∑ i : Fin N, u i) = (N : ℝ) * (M - ∑ j : Fin N, u j) := by
      calc
        (∑ i : Fin N, u i) = ∑ _i : Fin N, (M - ∑ j : Fin N, u j) :=
          Finset.sum_congr rfl fun i _ ↦ h i
        _ = (N : ℝ) * (M - ∑ j : Fin N, u j) := by simp [mul_sub]
    have hsum_val : (∑ j : Fin N, u j) = (N : ℝ) * M / ((N + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hN1]
      push_cast at hN1 ⊢
      linarith [mul_sub (N : ℝ) M (∑ j : Fin N, u j)]
    intro i
    rw [h i, hsum_val, sub_eq_iff_eq_add]
    field_simp
    push_cast
    ring
  · intro h i
    have hsum : (∑ j : Fin N, u j) = (N : ℝ) * (M / ((N + 1 : ℕ) : ℝ)) := by
      calc
        (∑ j : Fin N, u j) = ∑ _j : Fin N, (M / ((N + 1 : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun j _ ↦ h j
        _ = (N : ℝ) * (M / ((N + 1 : ℕ) : ℝ)) := by simp
    rw [h i, hsum, eq_sub_iff_add_eq]
    field_simp
    push_cast
    ring

/-- Extending a critical point `u : Fin N → ℝ` of `reducedCost` via `extendLastConfig M u` yields
the uniform configuration `M / (N + 1)` across all `N + 1` spring intervals
(`template.tex:161-180`, Eq. `min_config`). -/
theorem extendLastConfig_uniform_of_critical {N : ℕ} (co : ℝ) {ch : ℝ} (hch : ch ≠ 0) (M : ℝ)
    (u : Fin N → ℝ)
    (hcrit : ∀ i : Fin N, deriv (fun t ↦ reducedCost co ch M (Function.update u i t)) (u i) = 0)
    (k : Fin (N + 1)) :
    extendLastConfig M u k = M / ((N + 1 : ℕ) : ℝ) := by
  have hu := (reducedCost_critical_iff_uniform co hch M u).mp hcrit
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  refine Fin.lastCases ?_ ?_ k
  · rw [extendLastConfig_last]
    have hsum : (∑ i : Fin N, u i) = (N : ℝ) * (M / ((N + 1 : ℕ) : ℝ)) := by
      calc
        (∑ i : Fin N, u i) = ∑ _i : Fin N, (M / ((N + 1 : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ hu i
        _ = (N : ℝ) * (M / ((N + 1 : ℕ) : ℝ)) := by simp
    rw [hsum, sub_eq_iff_eq_add]
    field_simp
    push_cast
    ring
  · intro i
    rw [extendLastConfig_castSucc, hu i]

/-! ### Mechanical linear-spring chain force balance -/

/-- Net Hookean force on the `i`-th internal particle between springs `i` and `i + 1` equals
`C_H (n_{i+1} - n_i)` (`template.tex:157-164`, Fig. `fig:resortes`). -/
theorem particleNetForce_eq_mul_sub {N : ℕ} (ch : ℝ) (n : Fin N → ℝ) (i : Fin (N - 1)) :
    particleNetForce ch n i = ch * (n ⟨i.1 + 1, by omega⟩ - n ⟨i.1, by omega⟩) := by
  simp only [particleNetForce_def, hookeanForce_def, sub_zero]
  ring

/-- Mechanical equilibrium (`particleNetForce ch n i = 0` for all `N - 1` internal particles)
under total length `∑ k, n k = M` and positive spring constant `0 < ch` holds if and only if all
springs have equal length `n_k = M / N` (`template.tex:160-164`, Fig. `fig:resortes`,
Eq. `min_config`). -/
theorem particleNetForce_eq_zero_iff_uniform {N : ℕ} {ch : ℝ} (hch : 0 < ch) (M : ℝ)
    {n : Fin N → ℝ} (hsum : ∑ k : Fin N, n k = M) :
    (∀ i : Fin (N - 1), particleNetForce ch n i = 0) ↔ ∀ k : Fin N, n k = M / (N : ℝ) := by
  constructor
  · intro hforce
    have hstep : ∀ m : ℕ, (hm : m < N) → n ⟨m, hm⟩ = n ⟨0, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hfi : particleNetForce ch n ⟨m, by omega⟩ = 0 := hforce ⟨m, by omega⟩
        rw [particleNetForce_eq_mul_sub] at hfi
        have hdiff : n ⟨m + 1, hm⟩ - n ⟨m, by omega⟩ = 0 :=
          (mul_eq_zero.mp hfi).resolve_left hch.ne'
        linarith [ih (by omega)]
    intro k
    have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 k)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hall : ∀ j : Fin N, n j = n ⟨0, hN⟩ := fun j ↦ hstep j.1 j.2
    have hsum0 : (∑ j : Fin N, n j) = (N : ℝ) * n ⟨0, hN⟩ := by
      calc
        (∑ j : Fin N, n j) = ∑ _j : Fin N, n ⟨0, hN⟩ :=
          Finset.sum_congr rfl fun j _ ↦ hall j
        _ = (N : ℝ) * n ⟨0, hN⟩ := by simp
    rw [hall k, eq_div_iff hN_ne, mul_comm, ← hsum0, hsum]
  · intro hunif i
    rw [particleNetForce_eq_mul_sub, hunif ⟨i.1 + 1, by omega⟩, hunif ⟨i.1, by omega⟩]
    ring

/-! ### Exact fixed-`N` quadratic lower bound and attainment -/

/-- Orthogonal decomposition of the sum of squares `∑_{i=1}^N n_i^2 = M^2 / N + ∑_{i=1}^N
(n_i - M / N)^2` under `∑_{i=1}^N n_i = M`. -/
theorem sum_sq_eq_mean_plus_variance {N : ℕ} (hN : 0 < N) (M : ℝ) {n : Fin N → ℝ}
    (hsum : ∑ i : Fin N, n i = M) :
    ∑ i : Fin N, n i ^ 2 = M ^ 2 / (N : ℝ) + ∑ i : Fin N, (n i - M / (N : ℝ)) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hvar :
      (∑ i : Fin N, (n i - M / (N : ℝ)) ^ 2) =
        (∑ i : Fin N, n i ^ 2) - 2 * (M / (N : ℝ)) * (∑ i : Fin N, n i) +
          (N : ℝ) * (M / (N : ℝ)) ^ 2 := by
    calc
      (∑ i : Fin N, (n i - M / (N : ℝ)) ^ 2)
        = ∑ i : Fin N, (n i ^ 2 - 2 * (M / (N : ℝ)) * n i + (M / (N : ℝ)) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = (∑ i : Fin N, n i ^ 2) - (∑ i : Fin N, 2 * (M / (N : ℝ)) * n i) +
            ∑ _i : Fin N, (M / (N : ℝ)) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i : Fin N, n i ^ 2) - 2 * (M / (N : ℝ)) * (∑ i : Fin N, n i) +
            (N : ℝ) * (M / (N : ℝ)) ^ 2 := by
            rw [← Finset.mul_sum]
            simp
  rw [hvar, hsum]
  field_simp
  ring

private lemma relaxedCost_eq_minCostFixedOrders_add_variance {N : ℕ} (hN : 0 < N) (co ch M : ℝ)
    {n : Fin N → ℝ} (hsum : ∑ i : Fin N, n i = M) :
    relaxedCost co ch n =
      minCostFixedOrders co ch N M + ch / 2 * ∑ i : Fin N, (n i - M / (N : ℝ)) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [relaxedCost_eq_quadSum co ch M hsum, sum_sq_eq_mean_plus_variance hN M hsum,
    minCostFixedOrders_def]
  field_simp
  ring

/-- Global fixed-`N` lower bound `C_{T,0}(N, M) ≤ C_T(N, {n_i})` for any continuous configuration
`n : Fin N → ℝ` satisfying `∑ i, n i = M` (`template.tex:183-187`, Eq. `minct`). -/
theorem relaxedCost_ge_minCostFixedOrders {N : ℕ} (hN : 0 < N) (co : ℝ) {ch : ℝ} (hch : 0 ≤ ch)
    (M : ℝ) {n : Fin N → ℝ} (hsum : ∑ i : Fin N, n i = M) :
    minCostFixedOrders co ch N M ≤ relaxedCost co ch n := by
  rw [relaxedCost_eq_minCostFixedOrders_add_variance hN co ch M hsum]
  have hnonneg : 0 ≤ ch / 2 * ∑ i : Fin N, (n i - M / (N : ℝ)) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-- For `0 < ch`, `relaxedCost co ch n` attains the fixed-`N` minimum `minCostFixedOrders co ch N M`
if and only if `n_i = M / N` for every `i : Fin N` (`template.tex:160-187`, Eqs. `min_config`,
`minct`). -/
theorem relaxedCost_eq_minCostFixedOrders_iff {N : ℕ} (hN : 0 < N) (co : ℝ) {ch : ℝ} (hch : 0 < ch)
    (M : ℝ) {n : Fin N → ℝ} (hsum : ∑ i : Fin N, n i = M) :
    relaxedCost co ch n = minCostFixedOrders co ch N M ↔ ∀ i : Fin N, n i = M / (N : ℝ) := by
  rw [relaxedCost_eq_minCostFixedOrders_add_variance hN co ch M hsum, add_eq_left, mul_eq_zero]
  have hch2 : ch / 2 ≠ 0 := by linarith
  rw [or_iff_right hch2,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (n i - M / (N : ℝ)))]
  simp [sub_eq_zero]

/-- Direct evaluation of `relaxedCost` at the uniform configuration `n_i = M / N` gives
`minCostFixedOrders co ch N M` (`template.tex:183-187`, Eq. `minct`). -/
theorem relaxedCost_uniform_eq_minCostFixedOrders {N : ℕ} (hN : 0 < N) (co ch M : ℝ) :
    relaxedCost co ch (fun _ : Fin N ↦ M / (N : ℝ)) = minCostFixedOrders co ch N M := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : (∑ _i : Fin N, M / (N : ℝ)) = M := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [relaxedCost_eq_minCostFixedOrders_add_variance hN co ch M hsum]
  simp

end Papers.arxiv_2502_06856
