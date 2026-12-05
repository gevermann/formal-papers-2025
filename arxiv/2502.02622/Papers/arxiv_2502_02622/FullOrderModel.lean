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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2502_02622.LogitAndBass

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-Order Age-Structured Fleet Model and Reference Scenarios

This module formalizes the full-order age-structured passenger-car fleet dynamics, optimal control
Hamiltonian, first-order optimality conditions, reference policy comparisons, and Metropolitan
France case-study non-vacuity witness from Lakshmanan, Guichet, and Sciarretta:

1. **Age-structured fleet dynamics**: total vehicle sales `fullSales` (with exact repaired grouping
   `fullSales_eq_repaired`), one-year state transition `fullStep` across `A + 1` age classes and two
   vehicle technologies (`0` = thermal/ICEV, `1` = EV), fleet conservation `fullStep_sum_eq_div`,
   recursive fleet trajectories `fullStockWithProb` and `fullStock`, annual and cumulative CO2
   emissions `fullEmission` and `fullCumEmission`, total state budget `fullTotalBudget`, and
   control independence of total age-class stock and sales
   (`fullStockWithProb_sum_types_indep`, `fullSalesAt_indep`).
2. **Full-order Hamiltonian and Pontryagin conditions**: the discrete-time Hamiltonian
   `fullHamiltonian` (`fullHamiltonian_eq_inner`) and all four exact first-order optimality
   derivatives (`hasDerivAt_fullHamiltonian_control`, `hasDerivAt_fullHamiltonian_stock_lt`,
   `hasDerivAt_fullHamiltonian_stock_last`, and `hasDerivAt_fullHamiltonian_cumEmission`).
3. **Reference scenarios and Metropolitan France witness**: policies `policyI0`, `policyIC`,
   `policyIP`, and the ICEV sales ban (`p₁ ≡ 0`), monotonicity of stocks and cumulative emissions
   (`fullStockWithProb_mono_of_prob_le`, `fullCumEmissionWithProb_mono_of_prob_le`), the complete
   policy ordering theorem `policy_order_cumEmission_and_evStock`, and the Metropolitan France
   case-study witness `france_params_valid` and `france_policy_ordering`.

## Main declarations

* `Papers.arxiv_2502_02622.fullSales`, `fullSales_eq_repaired`, `fullStep`, `fullStep_sum_eq_div`:
  age-structured fleet transition and conservation.
* `Papers.arxiv_2502_02622.fullStockWithProb`, `fullStock`, `fullSalesAt`, `fullEmission`,
  `fullCumEmissionWithProb`, `fullCumEmission`, `fullTotalBudgetWithProb`, `fullTotalBudget`:
  fleet trajectories, emissions, and incentive expenditure.
* `Papers.arxiv_2502_02622.fullStockWithProb_sum_types_indep`, `fullSalesAt_indep`:
  control independence of total age-class stock and annual vehicle sales.
* `Papers.arxiv_2502_02622.fullHamiltonian`, `fullHamiltonian_eq_inner`,
  `hasDerivAt_fullHamiltonian_control`, `hasDerivAt_fullHamiltonian_stock_lt`,
  `hasDerivAt_fullHamiltonian_stock_last`, `hasDerivAt_fullHamiltonian_cumEmission`:
  full-order Hamiltonian and adjoint/optimality derivatives.
* `Papers.arxiv_2502_02622.policyI0`, `policyIC`, `policyIP`,
  `policy_order_cumEmission_and_evStock`, `france_params_valid`, `france_policy_ordering`:
  reference scenarios, ordering inequalities, and Metropolitan France parameter witness.

## Source correspondence

* Fleet dynamics and emissions: `main.tex`, Section 2.3, lines
  405, 411–413, 419, and repaired line 427.
* Hamiltonian and optimality conditions: `main.tex`, Section 2.3, lines 440–447 and 456–474.
* Reference scenarios and France calibration: `main.tex`, Sections 3.1–3.3, Table `tab:param`, and
  `figParc/{na,Demand,Costs,Costs2,Infra,AdoptionCoeff}.tex`.

## Formalization Notes

Two minor typographical discrepancies in `main.tex`
(arXiv:2502.02622) are handled in the formalization:
1. Line 427 omits parentheses around `\sum_{a=1}^{A-1} \eta_a S_{v,a-1}(t-1) +
   \eta_A S_{v,A-1}(t-1) + \eta_A S_{vA}(t-1)` and omits `\sum_v` over the `\eta_A` terms;
   fleet conservation and lines 461 and 468 require subtracting the full `v`-sum (`fullSales`
   and `fullSales_eq_repaired`).
2. Line 446 writes `\eta_A(t)` instead of time-independent `\eta_A`, whereas the model
   assumptions and lines 413, 443, and 468 treat `\eta_a` as time-independent.
-/

@[expose] public section

namespace Papers.arxiv_2502_02622

/-! ### Age-structured fleet dynamics -/

private theorem sum_fin_succ_eq_zero_add_Icc_add_last {A : ℕ} (hA : 0 < A)
    (f : Fin (A + 1) → ℝ) :
    ∑ a : Fin (A + 1), f a =
      f 0 +
        (∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
          ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩, f a) +
        f ⟨A, Nat.lt_succ_self A⟩ := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hA.ne'
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hlast : (Fin.last B).succ = ⟨B + 1, Nat.lt_succ_self (B + 1)⟩ := Fin.ext rfl
  have hIcc :
      ∑ j : Fin B, f j.castSucc.succ =
        ∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ (Nat.succ_pos B)⟩ : Fin (B + 2))
          ⟨(B + 1) - 1, Nat.lt_succ_of_le (Nat.sub_le (B + 1) 1)⟩, f a := by
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; rw [Finset.mem_Icc]
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt j.isLt⟩
    · intro j₁ _ j₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro a ha; rw [Finset.mem_Icc] at ha
      have ha1 : (1 : ℕ) ≤ a.1 := ha.1
      have ha2 : a.1 ≤ B := ha.2
      refine ⟨⟨a.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro j _; congr 1
  rw [hlast, hIcc]; ring

/-- Total annual new vehicle sales in the full-order age-structured model, defined as total vehicle
stock demand `G / M` minus surviving vehicles across all age classes and both vehicle types. -/
noncomputable def fullSales (A : ℕ) (G M : ℝ) (η : Fin (A + 1) → ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) : ℝ :=
  G / M - ∑ v : Fin 2, ∑ a : Fin (A + 1),
    if h : a.1 < A then η ⟨a.1 + 1, Nat.succ_lt_succ h⟩ * sPrev v a
    else η ⟨A, Nat.lt_succ_self A⟩ * sPrev v a

/-- Unfolding lemma for `fullSales`. -/
theorem fullSales_def (A : ℕ) (G M : ℝ) (η : Fin (A + 1) → ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) :
    fullSales A G M η sPrev =
      G / M - ∑ v : Fin 2, ∑ a : Fin (A + 1),
        if h : a.1 < A then η ⟨a.1 + 1, Nat.succ_lt_succ h⟩ * sPrev v a
        else η ⟨A, Nat.lt_succ_self A⟩ * sPrev v a := rfl

/-- Repaired explicit expansion of total annual vehicle sales separating the interior age classes
`1 ≤ a ≤ A - 1` from the two terminal survival terms at age `A`. -/
theorem fullSales_eq_repaired (A : ℕ) (hA : 0 < A) (G M : ℝ) (η : Fin (A + 1) → ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) :
    fullSales A G M η sPrev =
      G / M - ∑ v : Fin 2,
        ((∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
            ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
          η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
         η ⟨A, Nat.lt_succ_self A⟩ *
           sPrev v ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
         η ⟨A, Nat.lt_succ_self A⟩ * sPrev v ⟨A, Nat.lt_succ_self A⟩) := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hA.ne'
  rw [fullSales_def]; congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  have hlast_eq : (if h : (Fin.last (B + 1)).1 < B + 1 then
      η ⟨(Fin.last (B + 1)).1 + 1, Nat.succ_lt_succ h⟩ * sPrev v (Fin.last (B + 1))
      else η ⟨B + 1, Nat.lt_succ_self (B + 1)⟩ * sPrev v (Fin.last (B + 1))) =
      η ⟨B + 1, Nat.lt_succ_self (B + 1)⟩ * sPrev v (Fin.last (B + 1)) :=
    dite_eq_right (lt_irrefl (B + 1))
  rw [hlast_eq]
  have hcast : (Fin.last (B + 1) : Fin (B + 2)) = ⟨B + 1, Nat.lt_succ_self (B + 1)⟩ :=
    Fin.ext rfl
  have hlt :
      ∑ i : Fin (B + 1),
          (if h : i.castSucc.1 < B + 1 then
            η ⟨i.castSucc.1 + 1, Nat.succ_lt_succ h⟩ * sPrev v i.castSucc
          else η ⟨B + 1, Nat.lt_succ_self (B + 1)⟩ * sPrev v i.castSucc) =
        ∑ i : Fin (B + 1),
          η ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ * sPrev v i.castSucc :=
    Finset.sum_congr rfl fun i _ ↦ dite_eq_left i.isLt
  rw [hcast, hlt, Fin.sum_univ_castSucc]
  have hmid :
      ∑ j : Fin B, η ⟨j.castSucc.1 + 1, Nat.succ_lt_succ j.castSucc.isLt⟩ *
          sPrev v j.castSucc.castSucc =
        ∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ (Nat.succ_pos B)⟩ : Fin (B + 2))
            ⟨(B + 1) - 1, Nat.lt_succ_of_le (Nat.sub_le (B + 1) 1)⟩,
          η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ := by
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; rw [Finset.mem_Icc]
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt j.isLt⟩
    · intro j₁ _ j₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro a ha; rw [Finset.mem_Icc] at ha
      have ha1 : (1 : ℕ) ≤ a.1 := ha.1
      have ha2 : a.1 ≤ B := ha.2
      refine ⟨⟨a.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro j _; congr 2
  have hlastC : (Fin.last B : Fin (B + 1)).castSucc =
      ⟨(B + 1) - 1, Nat.lt_succ_of_le (Nat.sub_le (B + 1) 1)⟩ := Fin.ext (by simp)
  have hlastEta :
      (⟨(Fin.last B : Fin (B + 1)).1 + 1, Nat.succ_lt_succ (Fin.last B).isLt⟩ : Fin (B + 2)) =
        ⟨B + 1, Nat.lt_succ_self (B + 1)⟩ := Fin.ext rfl
  rw [hmid, hlastEta, hlastC]

/-- Repaired explicit expansion of `fullSales` indexed over the natural-number interval
`Finset.Icc 1 (A - 1)`. -/
theorem fullSales_eq_repaired_nat (A : ℕ) (hA : 0 < A) (G M : ℝ) (η : Fin (A + 1) → ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) :
    fullSales A G M η sPrev =
      G / M - ∑ v : Fin 2,
        ((∑ a ∈ (Finset.Icc 1 (A - 1)).attach,
          η ⟨a.1, Nat.lt_succ_of_le (le_trans (Finset.mem_Icc.mp a.2).2 (Nat.sub_le A 1))⟩ *
            sPrev v ⟨a.1 - 1, Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _)
              (le_trans (Finset.mem_Icc.mp a.2).2 (Nat.sub_le A 1)))⟩) +
         η ⟨A, Nat.lt_succ_self A⟩ *
           sPrev v ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
         η ⟨A, Nat.lt_succ_self A⟩ * sPrev v ⟨A, Nat.lt_succ_self A⟩) := by
  rw [fullSales_eq_repaired A hA G M η sPrev]; congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_; congr 2
  refine Finset.sum_bij
    (fun a ha ↦ ⟨a.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, (Finset.mem_Icc.mp ha).2⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg Subtype.val h))
    (fun b _ ↦ ⟨⟨b.1, by have := (Finset.mem_Icc.mp b.2).2; omega⟩,
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp b.2).1, (Finset.mem_Icc.mp b.2).2⟩, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

/-- One-year full-order fleet stock transition for vehicle type `v` (`0` = thermal, `1` = EV) and
age class `a : Fin (A + 1)`, given thermal market share `P₁` and previous-year stock `sPrev`. -/
noncomputable def fullStep (A : ℕ) (G M : ℝ) (η : Fin (A + 1) → ℝ) (P₁ : ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) (v : Fin 2) (a : Fin (A + 1)) : ℝ :=
  if a.1 = 0 then
    (if v = 0 then P₁ else 1 - P₁) * fullSales A G M η sPrev
  else if a.1 < A then
    η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩
  else
    η a * (sPrev v ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
      sPrev v ⟨A, Nat.lt_succ_self A⟩)

/-- Unfolding lemma for `fullStep`. -/
theorem fullStep_def (A : ℕ) (G M : ℝ) (η : Fin (A + 1) → ℝ) (P₁ : ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) (v : Fin 2) (a : Fin (A + 1)) :
    fullStep A G M η P₁ sPrev v a =
      if a.1 = 0 then
        (if v = 0 then P₁ else 1 - P₁) * fullSales A G M η sPrev
      else if a.1 < A then
        η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩
      else
        η a * (sPrev v ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
          sPrev v ⟨A, Nat.lt_succ_self A⟩) := rfl

/-- New-vehicle (`a = 0`) transition equation in `fullStep`. -/
@[simp, grind =]
theorem fullStep_zero (A : ℕ) (G M : ℝ) (η : Fin (A + 1) → ℝ) (P₁ : ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) (v : Fin 2) :
    fullStep A G M η P₁ sPrev v 0 =
      (if v = 0 then P₁ else 1 - P₁) * fullSales A G M η sPrev := by
  simp [fullStep_def]

/-- New thermal-vehicle (`v = 0, a = 0`) sales equation in `fullStep`. -/
theorem fullStep_zero_zero (A : ℕ) (G M : ℝ) (η : Fin (A + 1) → ℝ) (P₁ : ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) :
    fullStep A G M η P₁ sPrev 0 0 = P₁ * fullSales A G M η sPrev := by simp

/-- New electric-vehicle (`v = 1, a = 0`) sales equation in `fullStep`. -/
theorem fullStep_zero_one (A : ℕ) (G M : ℝ) (η : Fin (A + 1) → ℝ) (P₁ : ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) :
    fullStep A G M η P₁ sPrev 1 0 = (1 - P₁) * fullSales A G M η sPrev := by simp

/-- Interior-age (`0 < a < A`) survival transition equation in `fullStep`. -/
theorem fullStep_of_pos_of_lt (A : ℕ) (G M : ℝ) (η : Fin (A + 1) → ℝ) (P₁ : ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) (v : Fin 2) {a : Fin (A + 1)}
    (ha0 : 0 < a.1) (haA : a.1 < A) :
    fullStep A G M η P₁ sPrev v a =
      η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ := by
  rw [fullStep_def, ite_eq_right ha0.ne', ite_eq_left haA]

/-- Interior-age transition equation for `a ∈ Finset.Icc 1 (A - 1)` inside `Fin (A + 1)`. -/
theorem fullStep_mem_Icc (A : ℕ) (hA : 0 < A) (G M : ℝ) (η : Fin (A + 1) → ℝ) (P₁ : ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) (v : Fin 2) {a : Fin (A + 1)}
    (ha : a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
      ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩) :
    fullStep A G M η P₁ sPrev v a =
      η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ := by
  rw [Finset.mem_Icc] at ha
  have ha1 : (1 : ℕ) ≤ a.1 := ha.1
  have ha2 : a.1 ≤ A - 1 := ha.2
  exact fullStep_of_pos_of_lt A G M η P₁ sPrev v (by omega) (by omega)

/-- Oldest-age (`a = A`) accumulation transition equation in `fullStep`. -/
@[simp, grind =]
theorem fullStep_last (A : ℕ) (hA : 0 < A) (G M : ℝ) (η : Fin (A + 1) → ℝ) (P₁ : ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) (v : Fin 2) :
    fullStep A G M η P₁ sPrev v ⟨A, Nat.lt_succ_self A⟩ =
      η ⟨A, Nat.lt_succ_self A⟩ *
        (sPrev v ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
          sPrev v ⟨A, Nat.lt_succ_self A⟩) := by
  rw [fullStep_def, ite_eq_right hA.ne', ite_eq_right (lt_irrefl A)]

/-- Fleet conservation for `fullStep`: the total vehicle stock across both vehicle types and all
`A + 1` age classes after one transition equals `G / M`. -/
theorem fullStep_sum_eq_div (A : ℕ) (hA : 0 < A) (G M : ℝ) (η : Fin (A + 1) → ℝ) (P₁ : ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) :
    ∑ v : Fin 2, ∑ a : Fin (A + 1), fullStep A G M η P₁ sPrev v a = G / M := by
  have hrow : ∀ v : Fin 2,
      ∑ a : Fin (A + 1), fullStep A G M η P₁ sPrev v a =
        (if v = 0 then P₁ else 1 - P₁) * fullSales A G M η sPrev +
          ((∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
              ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
            η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
           η ⟨A, Nat.lt_succ_self A⟩ *
             sPrev v ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
           η ⟨A, Nat.lt_succ_self A⟩ * sPrev v ⟨A, Nat.lt_succ_self A⟩) := by
    intro v; rw [sum_fin_succ_eq_zero_add_Icc_add_last hA, fullStep_zero, fullStep_last A hA]
    have hIcc := Finset.sum_congr rfl fun a (ha : a ∈ Finset.Icc
        (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1)) ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩) ↦
      fullStep_mem_Icc A hA G M η P₁ sPrev v ha
    rw [hIcc]; ring
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Fin.sum_univ_two]
  have hrep := fullSales_eq_repaired A hA G M η sPrev
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, ↓reduceIte]
  rw [ite_eq_right h10]; linarith

/-- Multi-year full-order fleet trajectory parameterized by an arbitrary thermal new-sales share
schedule `p₁ : ℕ → ℝ`, fixed to `s₀` for `t ≤ t₀` and evolving via `fullStep` for `t > t₀`. -/
noncomputable def fullStockWithProb (A : ℕ) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (p₁ : ℕ → ℝ) (t₀ : ℕ) (s₀ : Fin 2 → Fin (A + 1) → ℝ) :
    ℕ → Fin 2 → Fin (A + 1) → ℝ
  | 0 => s₀
  | t + 1 =>
      if t₀ ≤ t then
        fullStep A (G (t + 1)) (M (t + 1)) η (p₁ (t + 1))
          (fullStockWithProb A G M η p₁ t₀ s₀ t)
      else
        s₀

/-- Initial-time value of `fullStockWithProb` at `t = 0`. -/
@[simp, grind =]
theorem fullStockWithProb_zero (A : ℕ) (G M : ℕ → ℝ) (η : Fin (A + 1) → ℝ)
    (p₁ : ℕ → ℝ) (t₀ : ℕ) (s₀ : Fin 2 → Fin (A + 1) → ℝ) :
    fullStockWithProb A G M η p₁ t₀ s₀ 0 = s₀ := rfl

/-- For `t ≤ t₀`, `fullStockWithProb` equals the initial stock `s₀`. -/
theorem fullStockWithProb_le (A : ℕ) (G M : ℕ → ℝ) (η : Fin (A + 1) → ℝ)
    (p₁ : ℕ → ℝ) {t₀ t : ℕ} (ht : t ≤ t₀) (s₀ : Fin 2 → Fin (A + 1) → ℝ) :
    fullStockWithProb A G M η p₁ t₀ s₀ t = s₀ := by
  cases t with
  | zero => rfl
  | succ k =>
      have hk : ¬ t₀ ≤ k := by omega
      simp [fullStockWithProb, hk]

/-- Recursive one-year step of `fullStockWithProb` for `t₀ ≤ t`. -/
theorem fullStockWithProb_succ (A : ℕ) (G M : ℕ → ℝ) (η : Fin (A + 1) → ℝ)
    (p₁ : ℕ → ℝ) {t₀ t : ℕ} (ht : t₀ ≤ t) (s₀ : Fin 2 → Fin (A + 1) → ℝ) :
    fullStockWithProb A G M η p₁ t₀ s₀ (t + 1) =
      fullStep A (G (t + 1)) (M (t + 1)) η (p₁ (t + 1))
        (fullStockWithProb A G M η p₁ t₀ s₀ t) := by
  simp [fullStockWithProb, ht]

/-- Fleet conservation along `fullStockWithProb` for every year `t > t₀`. -/
theorem fullStockWithProb_sum_eq_div (A : ℕ) (hA : 0 < A) (G M : ℕ → ℝ) (η : Fin (A + 1) → ℝ)
    (p₁ : ℕ → ℝ) {t₀ t : ℕ} (ht : t₀ < t) (s₀ : Fin 2 → Fin (A + 1) → ℝ) :
    ∑ v : Fin 2, ∑ a : Fin (A + 1), fullStockWithProb A G M η p₁ t₀ s₀ t v a =
      G t / M t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [fullStockWithProb_succ A G M η p₁ (by omega) s₀]
  exact fullStep_sum_eq_div A hA (G (k + 1)) (M (k + 1)) η (p₁ (k + 1)) _

/-- Multi-year full-order fleet trajectory driven by the logit discrete choice probability
`logitProb1 (P t) (Q t) (R t) (u t)`. -/
noncomputable def fullStock (A : ℕ) (G M : ℕ → ℝ) (η : Fin (A + 1) → ℝ)
    (P Q R u : ℕ → ℝ) (t₀ : ℕ) (s₀ : Fin 2 → Fin (A + 1) → ℝ) :
    ℕ → Fin 2 → Fin (A + 1) → ℝ :=
  fullStockWithProb A G M η (fun t ↦ logitProb1 (P t) (Q t) (R t) (u t)) t₀ s₀

/-- Unfolding lemma for `fullStock`. -/
theorem fullStock_def (A : ℕ) (G M : ℕ → ℝ) (η : Fin (A + 1) → ℝ)
    (P Q R u : ℕ → ℝ) (t₀ : ℕ) (s₀ : Fin 2 → Fin (A + 1) → ℝ) (t : ℕ) :
    fullStock A G M η P Q R u t₀ s₀ t =
      fullStockWithProb A G M η (fun τ ↦ logitProb1 (P τ) (Q τ) (R τ) (u τ)) t₀ s₀ t := rfl

/-- Total annual new vehicle sales at year `t` along a trajectory with probability schedule `p₁`. -/
noncomputable def fullSalesAt (A : ℕ) (G M : ℕ → ℝ) (η : Fin (A + 1) → ℝ)
    (p₁ : ℕ → ℝ) (t₀ : ℕ) (s₀ : Fin 2 → Fin (A + 1) → ℝ) (t : ℕ) : ℝ :=
  fullSales A (G t) (M t) η (fullStockWithProb A G M η p₁ t₀ s₀ (t - 1))

/-- Unfolding lemma for `fullSalesAt`. -/
theorem fullSalesAt_def (A : ℕ) (G M : ℕ → ℝ) (η : Fin (A + 1) → ℝ)
    (p₁ : ℕ → ℝ) (t₀ : ℕ) (s₀ : Fin 2 → Fin (A + 1) → ℝ) (t : ℕ) :
    fullSalesAt A G M η p₁ t₀ s₀ t =
      fullSales A (G t) (M t) η (fullStockWithProb A G M η p₁ t₀ s₀ (t - 1)) := rfl

/-- Annual tailpipe CO2 emissions from thermal vehicles (`v = 0`) across all `A + 1` age classes. -/
noncomputable def fullEmission (A : ℕ) (ε₁ : Fin (A + 1) → ℝ) (M : ℝ)
    (s : Fin 2 → Fin (A + 1) → ℝ) : ℝ :=
  ∑ a : Fin (A + 1), ε₁ a * M * s 0 a

/-- Unfolding lemma for `fullEmission`. -/
theorem fullEmission_def (A : ℕ) (ε₁ : Fin (A + 1) → ℝ) (M : ℝ)
    (s : Fin 2 → Fin (A + 1) → ℝ) :
    fullEmission A ε₁ M s = ∑ a : Fin (A + 1), ε₁ a * M * s 0 a := rfl

/-- Cumulative CO2 emissions from initial year `t₀` (starting at `E₀`) to horizon `T` under
arbitrary thermal choice share `p₁`. -/
noncomputable def fullCumEmissionWithProb (A : ℕ) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (ε₁ : ℕ → Fin (A + 1) → ℝ) (p₁ : ℕ → ℝ) (t₀ : ℕ)
    (s₀ : Fin 2 → Fin (A + 1) → ℝ) (E₀ : ℝ) (T : ℕ) : ℝ :=
  E₀ + ∑ t ∈ Finset.Icc (t₀ + 1) T,
    fullEmission A (ε₁ t) (M t) (fullStockWithProb A G M η p₁ t₀ s₀ t)

/-- Unfolding lemma for `fullCumEmissionWithProb`. -/
theorem fullCumEmissionWithProb_def (A : ℕ) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (ε₁ : ℕ → Fin (A + 1) → ℝ) (p₁ : ℕ → ℝ) (t₀ : ℕ)
    (s₀ : Fin 2 → Fin (A + 1) → ℝ) (E₀ : ℝ) (T : ℕ) :
    fullCumEmissionWithProb A G M η ε₁ p₁ t₀ s₀ E₀ T =
      E₀ + ∑ t ∈ Finset.Icc (t₀ + 1) T,
        fullEmission A (ε₁ t) (M t) (fullStockWithProb A G M η p₁ t₀ s₀ t) := rfl

/-- Cumulative CO2 emissions equal `E₀` for `T ≤ t₀`. -/
theorem fullCumEmissionWithProb_le (A : ℕ) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (ε₁ : ℕ → Fin (A + 1) → ℝ) (p₁ : ℕ → ℝ) {t₀ T : ℕ}
    (hT : T ≤ t₀) (s₀ : Fin 2 → Fin (A + 1) → ℝ) (E₀ : ℝ) :
    fullCumEmissionWithProb A G M η ε₁ p₁ t₀ s₀ E₀ T = E₀ := by
  have hempty : Finset.Icc (t₀ + 1) T = ∅ := Finset.Icc_eq_empty (by omega)
  simp [fullCumEmissionWithProb_def, hempty]

/-- One-year recurrence for cumulative CO2 emissions when `t₀ ≤ T`. -/
theorem fullCumEmissionWithProb_succ (A : ℕ) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (ε₁ : ℕ → Fin (A + 1) → ℝ) (p₁ : ℕ → ℝ) {t₀ T : ℕ}
    (hT : t₀ ≤ T) (s₀ : Fin 2 → Fin (A + 1) → ℝ) (E₀ : ℝ) :
    fullCumEmissionWithProb A G M η ε₁ p₁ t₀ s₀ E₀ (T + 1) =
      fullCumEmissionWithProb A G M η ε₁ p₁ t₀ s₀ E₀ T +
        fullEmission A (ε₁ (T + 1)) (M (T + 1))
          (fullStockWithProb A G M η p₁ t₀ s₀ (T + 1)) := by
  rw [fullCumEmissionWithProb_def, fullCumEmissionWithProb_def]
  have hIcc : Finset.Icc (t₀ + 1) (T + 1) = insert (T + 1) (Finset.Icc (t₀ + 1) T) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]; ring

/-- Cumulative CO2 emissions from `t₀` to `T` under logit incentive control `u`. -/
noncomputable def fullCumEmission (A : ℕ) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (ε₁ : ℕ → Fin (A + 1) → ℝ) (P Q R u : ℕ → ℝ) (t₀ : ℕ)
    (s₀ : Fin 2 → Fin (A + 1) → ℝ) (E₀ : ℝ) (T : ℕ) : ℝ :=
  fullCumEmissionWithProb A G M η ε₁
    (fun t ↦ logitProb1 (P t) (Q t) (R t) (u t)) t₀ s₀ E₀ T

/-- Unfolding lemma for `fullCumEmission`. -/
theorem fullCumEmission_def (A : ℕ) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (ε₁ : ℕ → Fin (A + 1) → ℝ) (P Q R u : ℕ → ℝ) (t₀ : ℕ)
    (s₀ : Fin 2 → Fin (A + 1) → ℝ) (E₀ : ℝ) (T : ℕ) :
    fullCumEmission A G M η ε₁ P Q R u t₀ s₀ E₀ T =
      fullCumEmissionWithProb A G M η ε₁
        (fun t ↦ logitProb1 (P t) (Q t) (R t) (u t)) t₀ s₀ E₀ T := rfl

/-- Total government incentive expenditure from `t₀ + 1` to `T` for probability schedule `p₁`. -/
noncomputable def fullTotalBudgetWithProb (A : ℕ) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (p₁ u : ℕ → ℝ) (t₀ : ℕ)
    (s₀ : Fin 2 → Fin (A + 1) → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (t₀ + 1) T, u t * fullSalesAt A G M η p₁ t₀ s₀ t * (1 - p₁ t)

/-- Unfolding lemma for `fullTotalBudgetWithProb`. -/
theorem fullTotalBudgetWithProb_def (A : ℕ) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (p₁ u : ℕ → ℝ) (t₀ : ℕ)
    (s₀ : Fin 2 → Fin (A + 1) → ℝ) (T : ℕ) :
    fullTotalBudgetWithProb A G M η p₁ u t₀ s₀ T =
      ∑ t ∈ Finset.Icc (t₀ + 1) T, u t * fullSalesAt A G M η p₁ t₀ s₀ t * (1 - p₁ t) := rfl

/-- Total government incentive expenditure from `t₀ + 1` to `T` under logit incentive `u`. -/
noncomputable def fullTotalBudget (A : ℕ) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (P Q R u : ℕ → ℝ) (t₀ : ℕ)
    (s₀ : Fin 2 → Fin (A + 1) → ℝ) (T : ℕ) : ℝ :=
  fullTotalBudgetWithProb A G M η (fun t ↦ logitProb1 (P t) (Q t) (R t) (u t)) u t₀ s₀ T

/-- Unfolding lemma for `fullTotalBudget`. -/
theorem fullTotalBudget_def (A : ℕ) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (P Q R u : ℕ → ℝ) (t₀ : ℕ)
    (s₀ : Fin 2 → Fin (A + 1) → ℝ) (T : ℕ) :
    fullTotalBudget A G M η P Q R u t₀ s₀ T =
      fullTotalBudgetWithProb A G M η
        (fun t ↦ logitProb1 (P t) (Q t) (R t) (u t)) u t₀ s₀ T := rfl

private theorem fullSales_eq_of_sum_types_eq (A : ℕ) (G M : ℝ) (η : Fin (A + 1) → ℝ)
    {s₁ s₂ : Fin 2 → Fin (A + 1) → ℝ}
    (hs : ∀ a : Fin (A + 1), ∑ v : Fin 2, s₁ v a = ∑ v : Fin 2, s₂ v a) :
    fullSales A G M η s₁ = fullSales A G M η s₂ := by
  let c : Fin (A + 1) → ℝ := fun a ↦
    if h : a.1 < A then η ⟨a.1 + 1, Nat.succ_lt_succ h⟩ else η ⟨A, Nat.lt_succ_self A⟩
  have hterm : ∀ s : Fin 2 → Fin (A + 1) → ℝ,
      (∑ v : Fin 2, ∑ a : Fin (A + 1),
        if h : a.1 < A then η ⟨a.1 + 1, Nat.succ_lt_succ h⟩ * s v a
        else η ⟨A, Nat.lt_succ_self A⟩ * s v a) =
        ∑ a : Fin (A + 1), c a * ∑ v : Fin 2, s v a := by
    intro s; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp [c]; split_ifs <;> rfl
  rw [fullSales_def, fullSales_def, hterm s₁, hterm s₂]; simp_rw [hs]

/-- Control independence of total stock by age class: because the survival rate `η` is identical
for thermal and electric vehicles, the sum `∑ v, S_{v,a}(t)` is independent of the choice
probability schedule `p₁`. -/
theorem fullStockWithProb_sum_types_indep (A : ℕ) (hA : 0 < A) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (p₁ p₁' : ℕ → ℝ) (t₀ : ℕ)
    (s₀ : Fin 2 → Fin (A + 1) → ℝ) (t : ℕ) (a : Fin (A + 1)) :
    ∑ v : Fin 2, fullStockWithProb A G M η p₁ t₀ s₀ t v a =
      ∑ v : Fin 2, fullStockWithProb A G M η p₁' t₀ s₀ t v a := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
      by_cases ht : t₀ ≤ t
      · rw [fullStockWithProb_succ A G M η p₁ ht s₀,
          fullStockWithProb_succ A G M η p₁' ht s₀]
        have hN := fullSales_eq_of_sum_types_eq A (G (t + 1)) (M (t + 1)) η ih
        by_cases ha0 : a.1 = 0
        · have ha : a = 0 := Fin.ext ha0; subst ha
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [fullStep_zero, Fin.sum_univ_two, Fin.isValue, ↓reduceIte]
          simp [h10, hN]; ring
        · by_cases haA : a.1 < A
          · simp_rw [fullStep_of_pos_of_lt A _ _ _ _ _ _ (Nat.pos_of_ne_zero ha0) haA,
              ← Finset.mul_sum, ih ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩]
          · have ha_lt := a.isLt
            have ha : a = ⟨A, Nat.lt_succ_self A⟩ := Fin.ext (by dsimp; omega); subst ha
            simp_rw [fullStep_last A hA, ← Finset.mul_sum, Finset.sum_add_distrib, ih]
      · simp [fullStockWithProb, ht]

/-- Control independence of total annual vehicle sales: `fullSalesAt` at any year `t` does not
depend on the choice probability schedule `p₁` (and hence not on the incentive policy `u`). -/
theorem fullSalesAt_indep (A : ℕ) (hA : 0 < A) (G M : ℕ → ℝ) (η : Fin (A + 1) → ℝ)
    (p₁ p₁' : ℕ → ℝ) (t₀ : ℕ) (s₀ : Fin 2 → Fin (A + 1) → ℝ) (t : ℕ) :
    fullSalesAt A G M η p₁ t₀ s₀ t = fullSalesAt A G M η p₁' t₀ s₀ t := by
  rw [fullSalesAt_def, fullSalesAt_def]
  exact fullSales_eq_of_sum_types_eq A (G t) (M t) η
    (fullStockWithProb_sum_types_indep A hA G M η p₁ p₁' t₀ s₀ (t - 1))

/-! ### Full-order Hamiltonian and first-order optimality conditions -/

/-- Discrete-time Pontryagin Hamiltonian for the full-order age-structured EV incentive problem,
using time-independent survival rates `η a`. -/
noncomputable def fullHamiltonian (A : ℕ) (hA : 0 < A) (G M : ℝ) (η ε₁ : Fin (A + 1) → ℝ)
    (P Q R : ℝ) (sPrev : Fin 2 → Fin (A + 1) → ℝ) (EPrev u : ℝ)
    (lam : Fin 2 → Fin (A + 1) → ℝ) (nu : ℝ) : ℝ :=
  let P₁ := logitProb1 P Q R u
  let N := fullSales A G M η sPrev
  u * (1 - P₁) * N +
    (∑ v : Fin 2, lam v 0 * (if v = 0 then P₁ else 1 - P₁) * N) +
    (∑ v : Fin 2, ∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
        ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
      lam v a * η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
    (∑ v : Fin 2, lam v ⟨A, Nat.lt_succ_self A⟩ * η ⟨A, Nat.lt_succ_self A⟩ *
      (sPrev v ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
        sPrev v ⟨A, Nat.lt_succ_self A⟩)) +
    nu * (EPrev + M * ε₁ 0 * P₁ * N +
      (∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
          ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
        M * ε₁ a * η a * sPrev 0 ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
      M * ε₁ ⟨A, Nat.lt_succ_self A⟩ * η ⟨A, Nat.lt_succ_self A⟩ *
        (sPrev 0 ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
          sPrev 0 ⟨A, Nat.lt_succ_self A⟩))

/-- Unfolding lemma for `fullHamiltonian`. -/
theorem fullHamiltonian_def (A : ℕ) (hA : 0 < A) (G M : ℝ) (η ε₁ : Fin (A + 1) → ℝ)
    (P Q R : ℝ) (sPrev : Fin 2 → Fin (A + 1) → ℝ) (EPrev u : ℝ)
    (lam : Fin 2 → Fin (A + 1) → ℝ) (nu : ℝ) :
    fullHamiltonian A hA G M η ε₁ P Q R sPrev EPrev u lam nu =
      u * (1 - logitProb1 P Q R u) * fullSales A G M η sPrev +
        (∑ v : Fin 2,
          lam v 0 * (if v = 0 then logitProb1 P Q R u else 1 - logitProb1 P Q R u) *
            fullSales A G M η sPrev) +
        (∑ v : Fin 2, ∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
            ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
          lam v a * η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
        (∑ v : Fin 2, lam v ⟨A, Nat.lt_succ_self A⟩ * η ⟨A, Nat.lt_succ_self A⟩ *
          (sPrev v ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
            sPrev v ⟨A, Nat.lt_succ_self A⟩)) +
        nu * (EPrev + M * ε₁ 0 * logitProb1 P Q R u * fullSales A G M η sPrev +
          (∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
              ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
            M * ε₁ a * η a * sPrev 0 ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
          M * ε₁ ⟨A, Nat.lt_succ_self A⟩ * η ⟨A, Nat.lt_succ_self A⟩ *
            (sPrev 0 ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
              sPrev 0 ⟨A, Nat.lt_succ_self A⟩)) := rfl

/-- Inner-product representation of `fullHamiltonian` in terms of `fullStep`. -/
theorem fullHamiltonian_eq_inner (A : ℕ) (hA : 0 < A) (G M : ℝ) (η ε₁ : Fin (A + 1) → ℝ)
    (P Q R : ℝ) (sPrev : Fin 2 → Fin (A + 1) → ℝ) (EPrev u : ℝ)
    (lam : Fin 2 → Fin (A + 1) → ℝ) (nu : ℝ) :
    fullHamiltonian A hA G M η ε₁ P Q R sPrev EPrev u lam nu =
      u * (1 - logitProb1 P Q R u) * fullSales A G M η sPrev +
        ∑ v : Fin 2, ∑ a : Fin (A + 1),
          lam v a * fullStep A G M η (logitProb1 P Q R u) sPrev v a +
        nu * (EPrev + ∑ a : Fin (A + 1),
          M * ε₁ a * fullStep A G M η (logitProb1 P Q R u) sPrev 0 a) := by
  let P₁ := logitProb1 P Q R u
  have hsum : ∀ (g : Fin (A + 1) → ℝ) (v : Fin 2),
      ∑ a : Fin (A + 1), g a * fullStep A G M η (logitProb1 P Q R u) sPrev v a =
        g 0 * (if v = 0 then logitProb1 P Q R u else 1 - logitProb1 P Q R u) *
            fullSales A G M η sPrev +
          (∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
              ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
            g a * η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
          g ⟨A, Nat.lt_succ_self A⟩ * η ⟨A, Nat.lt_succ_self A⟩ *
            (sPrev v ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
              sPrev v ⟨A, Nat.lt_succ_self A⟩) := by
    intro g v
    rw [sum_fin_succ_eq_zero_add_Icc_add_last hA, fullStep_zero, fullStep_last A hA]
    have hIcc :
        ∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
            ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
          g a * fullStep A G M η (logitProb1 P Q R u) sPrev v a =
        ∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
            ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
          g a * η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [fullStep_mem_Icc A hA G M η (logitProb1 P Q R u) sPrev v ha]; ring
    rw [hIcc]; ring
  rw [fullHamiltonian_def]
  simp_rw [fun v ↦ hsum (lam v) v]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum (fun a ↦ M * ε₁ a) 0]
  rw [ite_eq_left rfl]; ring

/-- First-order optimality derivative of `fullHamiltonian` with respect to the EV purchase
incentive `u`. -/
theorem hasDerivAt_fullHamiltonian_control (A : ℕ) (hA : 0 < A) (G M : ℝ)
    (η ε₁ : Fin (A + 1) → ℝ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (R : ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) (EPrev u : ℝ) (lam : Fin 2 → Fin (A + 1) → ℝ)
    (nu : ℝ) :
    HasDerivAt
      (fun u' ↦ fullHamiltonian A hA G M η ε₁ P Q R sPrev EPrev u' lam nu)
      (fullSales A G M η sPrev *
        (1 - logitProb1 P Q R u +
          (-logitProb1 P Q R u * (1 - logitProb1 P Q R u) * Real.log R) *
            (M * ε₁ 0 * nu + lam 0 0 - lam 1 0 - u)))
      u := by
  let P₁ := logitProb1 P Q R u
  let dP₁ := -P₁ * (1 - P₁) * Real.log R
  let N := fullSales A G M η sPrev
  have hP₁ : HasDerivAt (logitProb1 P Q R) dP₁ u := hasDerivAt_logitProb1 hP hQ R u
  have h1mP₁ := (hasDerivAt_const u 1).fun_sub hP₁
  have hterm1 := ((hasDerivAt_id u).fun_mul h1mP₁).mul_const N
  have hterm2 :
      HasDerivAt
        (fun u' ↦ ∑ v : Fin 2,
          lam v 0 * (if v = 0 then logitProb1 P Q R u' else 1 - logitProb1 P Q R u') * N)
        ((lam 0 0 * dP₁ + lam 1 0 * (0 - dP₁)) * N) u := by
    have hsum :
        (fun u' ↦ ∑ v : Fin 2,
            lam v 0 * (if v = 0 then logitProb1 P Q R u' else 1 - logitProb1 P Q R u') * N) =
          fun u' ↦
            lam 0 0 * logitProb1 P Q R u' * N + lam 1 0 * (1 - logitProb1 P Q R u') * N := by
      ext u'; rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [h10]
    rw [hsum]
    convert ((hP₁.const_mul (lam 0 0)).mul_const N).fun_add
      ((h1mP₁.const_mul (lam 1 0)).mul_const N) using 1; ring
  have hterm3 := (hP₁.const_mul (M * ε₁ 0)).mul_const N
  let c1 : ℝ :=
    (∑ v : Fin 2, ∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
        ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
      lam v a * η a * sPrev v ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
    (∑ v : Fin 2, lam v ⟨A, Nat.lt_succ_self A⟩ * η ⟨A, Nat.lt_succ_self A⟩ *
      (sPrev v ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
        sPrev v ⟨A, Nat.lt_succ_self A⟩))
  let c2 : ℝ :=
    (∑ a ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
        ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
      M * ε₁ a * η a * sPrev 0 ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩) +
    M * ε₁ ⟨A, Nat.lt_succ_self A⟩ * η ⟨A, Nat.lt_succ_self A⟩ *
      (sPrev 0 ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ +
        sPrev 0 ⟨A, Nat.lt_succ_self A⟩)
  have hnu :=
    ((((hasDerivAt_const u EPrev).fun_add hterm3).fun_add (hasDerivAt_const u c2)).const_mul nu)
  have htot := ((hterm1.fun_add hterm2).fun_add (hasDerivAt_const u c1)).fun_add hnu
  convert htot using 1
  · ext u'; rw [fullHamiltonian_def]; dsimp [c1, c2]; ring
  · dsimp [N, dP₁, P₁]; ring

private theorem hasDerivAt_update_entry {A : ℕ} (sPrev : Fin 2 → Fin (A + 1) → ℝ)
    (v : Fin 2) (a : Fin (A + 1)) (w : Fin 2) (b : Fin (A + 1)) :
    HasDerivAt
      (fun x ↦ Function.update sPrev v (Function.update (sPrev v) a x) w b)
      (if w = v ∧ b = a then (1 : ℝ) else 0) (sPrev v a) := by
  by_cases hw : w = v
  · subst hw
    by_cases hb : b = a
    · subst hb; simpa using hasDerivAt_id' (sPrev w b)
    · simp only [Function.update_self, Function.update_of_ne hb, true_and]
      rw [ite_eq_right hb]
      exact hasDerivAt_const (sPrev w a) (sPrev w b)
  · simp only [Function.update_of_ne hw, hw, false_and, ↓reduceIte]
    exact hasDerivAt_const (sPrev v a) (sPrev w b)

private theorem hasDerivAt_fullSales_update (A : ℕ) (G M : ℝ) (η : Fin (A + 1) → ℝ)
    (sPrev : Fin 2 → Fin (A + 1) → ℝ) (v : Fin 2) (a : Fin (A + 1)) :
    HasDerivAt
      (fun x ↦ fullSales A G M η (Function.update sPrev v (Function.update (sPrev v) a x)))
      (-(if h : a.1 < A then η ⟨a.1 + 1, Nat.succ_lt_succ h⟩ else η ⟨A, Nat.lt_succ_self A⟩))
      (sPrev v a) := by
  let c : Fin (A + 1) → ℝ := fun b ↦
    if h : b.1 < A then η ⟨b.1 + 1, Nat.succ_lt_succ h⟩ else η ⟨A, Nat.lt_succ_self A⟩
  have hsum :
      HasDerivAt
        (fun x ↦ ∑ w : Fin 2, ∑ b : Fin (A + 1),
          c b * Function.update sPrev v (Function.update (sPrev v) a x) w b)
        (∑ w : Fin 2, ∑ b : Fin (A + 1),
          c b * (if w = v ∧ b = a then (1 : ℝ) else 0)) (sPrev v a) :=
    HasDerivAt.fun_sum fun w _ ↦ HasDerivAt.fun_sum fun b _ ↦
      (hasDerivAt_update_entry sPrev v a w b).const_mul (c b)
  have hval :
      (∑ w : Fin 2, ∑ b : Fin (A + 1), c b * (if w = v ∧ b = a then (1 : ℝ) else 0)) = c a := by
    have hinner : ∀ w : Fin 2,
        (∑ b : Fin (A + 1), c b * (if w = v ∧ b = a then (1 : ℝ) else 0)) =
          if w = v then c a else 0 := by
      intro w; by_cases hw : w = v
      · subst hw; simp only [true_and, ↓reduceIte]
        trans ∑ b : Fin (A + 1), (if b = a then c b else 0)
        · refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs <;> ring
        · simp
      · simp [hw]
    simp_rw [hinner]; simp
  convert (hasDerivAt_const (sPrev v a) (G / M)).fun_sub hsum using 1
  · ext x; simp [fullSales_def, c]
  · rw [hval]; ring

private noncomputable def fullStepDeriv (A : ℕ) (η : Fin (A + 1) → ℝ) (P₁ : ℝ)
    (v : Fin 2) (a : Fin (A + 1)) (w : Fin 2) (b : Fin (A + 1)) : ℝ :=
  if b.1 = 0 then
    (if w = 0 then P₁ else 1 - P₁) *
      -(if h : a.1 < A then η ⟨a.1 + 1, Nat.succ_lt_succ h⟩ else η ⟨A, Nat.lt_succ_self A⟩)
  else if b.1 < A then
    η b * (if w = v ∧ (⟨b.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ : Fin (A + 1)) = a
      then (1 : ℝ) else 0)
  else
    η b *
      ((if w = v ∧ (⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ : Fin (A + 1)) = a
        then (1 : ℝ) else 0) +
       (if w = v ∧ (⟨A, Nat.lt_succ_self A⟩ : Fin (A + 1)) = a then (1 : ℝ) else 0))

private theorem hasDerivAt_fullStep_update (A : ℕ) (G M : ℝ)
    (η : Fin (A + 1) → ℝ) (P₁ : ℝ) (sPrev : Fin 2 → Fin (A + 1) → ℝ)
    (v : Fin 2) (a : Fin (A + 1)) (w : Fin 2) (b : Fin (A + 1)) :
    HasDerivAt
      (fun x ↦ fullStep A G M η P₁
        (Function.update sPrev v (Function.update (sPrev v) a x)) w b)
      (fullStepDeriv A η P₁ v a w b) (sPrev v a) := by
  by_cases hb0 : b.1 = 0
  · simp only [fullStepDeriv, fullStep_def, hb0, ↓reduceIte]
    exact (hasDerivAt_fullSales_update A G M η sPrev v a).const_mul _
  · by_cases hbA : b.1 < A
    · simp only [fullStepDeriv, fullStep_def, hb0, ↓reduceIte, hbA]
      exact (hasDerivAt_update_entry sPrev v a w _).const_mul (η b)
    · simp only [fullStepDeriv, fullStep_def, hb0, ↓reduceIte, hbA]
      exact ((hasDerivAt_update_entry sPrev v a w _).fun_add
        (hasDerivAt_update_entry sPrev v a w _)).const_mul (η b)

private theorem sum_fullStepDeriv_lt (A : ℕ) (hA : 0 < A) (η : Fin (A + 1) → ℝ) (P₁ : ℝ)
    (v : Fin 2) {a : Fin (A + 1)} (ha : a.1 < A) (g : Fin (A + 1) → ℝ) (w : Fin 2) :
    (∑ b : Fin (A + 1), g b * fullStepDeriv A η P₁ v a w b) =
      g 0 * (if w = 0 then P₁ else 1 - P₁) * -η ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ +
        (if w = v then
          g ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ * η ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ else 0) := by
  rw [sum_fin_succ_eq_zero_add_Icc_add_last hA]
  have h0 : g 0 * fullStepDeriv A η P₁ v a w 0 =
      g 0 * (if w = 0 then P₁ else 1 - P₁) * -η ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ := by
    simp only [fullStepDeriv, Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, dite_eq_left ha]
    split_ifs <;> ring
  have hIcc :
      (∑ b ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
          ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
        g b * fullStepDeriv A η P₁ v a w b) =
        if w = v ∧ a.1 + 1 < A then
          g ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ * η ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ else 0 := by
    have hterm :
        ∀ b ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
            ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
          g b * fullStepDeriv A η P₁ v a w b =
          if b = ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ then
            (if w = v ∧ a.1 + 1 < A then g b * η b else 0)
          else 0 := by
      intro b hb; rw [Finset.mem_Icc] at hb
      have hb1 : (1 : ℕ) ≤ b.1 := hb.1
      have hb2 : b.1 ≤ A - 1 := hb.2
      simp only [fullStepDeriv, show b.1 ≠ 0 by omega, ↓reduceIte, show b.1 < A by omega]
      by_cases hba : b.1 = a.1 + 1
      · have hbe : b = ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ := Fin.ext hba
        have haA : a.1 + 1 < A := by omega
        by_cases hwv : w = v
        · simp [hbe, hwv, haA]
        · simp [hbe, hwv]
      · have hne1 : b ≠ ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ := fun h ↦ hba (congrArg Fin.val h)
        have hne2 : (⟨b.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ : Fin (A + 1)) ≠ a :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        simp [hne1, hne2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hw : w = v <;> by_cases ha2 : a.1 + 1 < A
    · have hmem : (⟨a.1 + 1, Nat.succ_lt_succ ha⟩ : Fin (A + 1)) ∈
          Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
            ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ := by
        rw [Finset.mem_Icc]
        exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.le_sub_one_of_lt ha2⟩
      simp [hmem, hw, ha2]
    · simp [hw, ha2]
    · simp [hw, ha2]
    · simp [hw, ha2]
  have hlast : g ⟨A, Nat.lt_succ_self A⟩ * fullStepDeriv A η P₁ v a w ⟨A, Nat.lt_succ_self A⟩ =
      if w = v ∧ ¬ a.1 + 1 < A then
        g ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ * η ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ else 0 := by
    simp only [fullStepDeriv, hA.ne', ↓reduceIte, lt_irrefl]
    have hne2 : (⟨A, Nat.lt_succ_self A⟩ : Fin (A + 1)) ≠ a :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    by_cases hw : w = v
    · subst hw; by_cases ha_succ : a.1 + 1 < A
      · have hne1 : (⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ : Fin (A + 1)) ≠ a :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        simp [hne1, hne2, ha_succ]
      · have heq1 : (⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ : Fin (A + 1)) = a :=
          Fin.ext (by dsimp; omega)
        have heqA : (⟨a.1 + 1, Nat.succ_lt_succ ha⟩ : Fin (A + 1)) = ⟨A, Nat.lt_succ_self A⟩ :=
          Fin.ext (by dsimp; omega)
        simp [heq1, hne2, ha_succ, heqA]
    · simp [hw]
  rw [h0, hIcc, hlast]; by_cases hw : w = v <;> by_cases ha2 : a.1 + 1 < A <;>
    simp [hw, ha2]

private theorem sum_fullStepDeriv_last (A : ℕ) (hA : 0 < A) (η : Fin (A + 1) → ℝ) (P₁ : ℝ)
    (v : Fin 2) (g : Fin (A + 1) → ℝ) (w : Fin 2) :
    (∑ b : Fin (A + 1), g b * fullStepDeriv A η P₁ v ⟨A, Nat.lt_succ_self A⟩ w b) =
      g 0 * (if w = 0 then P₁ else 1 - P₁) * -η ⟨A, Nat.lt_succ_self A⟩ +
        (if w = v then g ⟨A, Nat.lt_succ_self A⟩ * η ⟨A, Nat.lt_succ_self A⟩ else 0) := by
  rw [sum_fin_succ_eq_zero_add_Icc_add_last hA]
  have h0 : g 0 * fullStepDeriv A η P₁ v ⟨A, Nat.lt_succ_self A⟩ w 0 =
      g 0 * (if w = 0 then P₁ else 1 - P₁) * -η ⟨A, Nat.lt_succ_self A⟩ := by
    simp only [fullStepDeriv, Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte,
      dite_eq_right (lt_irrefl A)]
    split_ifs <;> ring
  have hIcc :
      ∑ b ∈ Finset.Icc (⟨1, Nat.succ_lt_succ hA⟩ : Fin (A + 1))
          ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩,
        g b * fullStepDeriv A η P₁ v ⟨A, Nat.lt_succ_self A⟩ w b = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb
    have hb1 : (1 : ℕ) ≤ b.1 := hb.1
    have hb2 : b.1 ≤ A - 1 := hb.2
    have hne : (⟨b.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ : Fin (A + 1)) ≠
        ⟨A, Nat.lt_succ_self A⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [fullStepDeriv, show b.1 ≠ 0 by omega, show b.1 < A by omega, hne]
  have hlast : g ⟨A, Nat.lt_succ_self A⟩ *
      fullStepDeriv A η P₁ v ⟨A, Nat.lt_succ_self A⟩ w ⟨A, Nat.lt_succ_self A⟩ =
      if w = v then g ⟨A, Nat.lt_succ_self A⟩ * η ⟨A, Nat.lt_succ_self A⟩ else 0 := by
    have hne1 : (⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩ : Fin (A + 1)) ≠
        ⟨A, Nat.lt_succ_self A⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [fullStepDeriv, hA.ne', ↓reduceIte, lt_irrefl, hne1, and_false, and_true]
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw]
  rw [h0, hIcc, hlast]; ring

private theorem hasDerivAt_fullHamiltonian_stock_common (A : ℕ) (hA : 0 < A) (G M : ℝ)
    (η ε₁ : Fin (A + 1) → ℝ) (P Q R : ℝ) (sPrev : Fin 2 → Fin (A + 1) → ℝ)
    (EPrev u : ℝ) (lam : Fin 2 → Fin (A + 1) → ℝ) (nu : ℝ)
    (v : Fin 2) (a a' : Fin (A + 1)) (c : ℝ)
    (hc : c = if h : a.1 < A then η ⟨a.1 + 1, Nat.succ_lt_succ h⟩ else η ⟨A, Nat.lt_succ_self A⟩)
    (hsum_fn : ∀ (g : Fin (A + 1) → ℝ) (w : Fin 2),
      (∑ b : Fin (A + 1), g b * fullStepDeriv A η (logitProb1 P Q R u) v a w b) =
        g 0 * (if w = 0 then logitProb1 P Q R u else 1 - logitProb1 P Q R u) * -c +
          (if w = v then g a' * c else 0)) :
    HasDerivAt
      (fun x ↦ fullHamiltonian A hA G M η ε₁ P Q R
        (Function.update sPrev v (Function.update (sPrev v) a x)) EPrev u lam nu)
      (-c * (u * (1 - logitProb1 P Q R u) + lam 0 0 * logitProb1 P Q R u +
          lam 1 0 * (1 - logitProb1 P Q R u)) +
        lam v a' * c +
        M * nu * c * ((if v = 0 then ε₁ a' else 0) - logitProb1 P Q R u * ε₁ 0))
      (sPrev v a) := by
  let P₁ := logitProb1 P Q R u
  have hdt1 := (hasDerivAt_fullSales_update A G M η sPrev v a).const_mul (u * (1 - P₁))
  have hdt2 :
      HasDerivAt
        (fun x ↦ ∑ w : Fin 2, ∑ b : Fin (A + 1),
          lam w b * fullStep A G M η P₁
            (Function.update sPrev v (Function.update (sPrev v) a x)) w b)
        (∑ w : Fin 2, ∑ b : Fin (A + 1), lam w b * fullStepDeriv A η P₁ v a w b) (sPrev v a) :=
    HasDerivAt.fun_sum fun w _ ↦ HasDerivAt.fun_sum fun b _ ↦
      (hasDerivAt_fullStep_update A G M η P₁ sPrev v a w b).const_mul (lam w b)
  have hdt3 :
      HasDerivAt
        (fun x ↦ nu * (EPrev + ∑ b : Fin (A + 1),
          M * ε₁ b * fullStep A G M η P₁
            (Function.update sPrev v (Function.update (sPrev v) a x)) 0 b))
        (nu * (0 + ∑ b : Fin (A + 1), M * ε₁ b * fullStepDeriv A η P₁ v a 0 b)) (sPrev v a) :=
    ((hasDerivAt_const _ EPrev).fun_add
      (HasDerivAt.fun_sum fun b _ ↦
        (hasDerivAt_fullStep_update A G M η P₁ sPrev v a 0 b).const_mul (M * ε₁ b))).const_mul nu
  convert (hdt1.fun_add hdt2).fun_add hdt3 using 1
  · ext x; dsimp [P₁]
    exact fullHamiltonian_eq_inner A hA G M η ε₁ P Q R _ EPrev u lam nu
  · have hlam : (∑ w : Fin 2, ∑ b : Fin (A + 1), lam w b * fullStepDeriv A η P₁ v a w b) =
        lam 0 0 * P₁ * -c + lam 1 0 * (1 - P₁) * -c + lam v a' * c := by
      dsimp only [P₁]
      simp_rw [fun w ↦ hsum_fn (lam w) w]
      rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      fin_cases v <;> simp [h10] <;> ring
    have hnu := hsum_fn (fun b ↦ M * ε₁ b) 0
    simp only [Fin.isValue, ↓reduceIte] at hnu
    dsimp only [P₁]
    rw [hlam, hnu, ← hc]
    fin_cases v <;> simp <;> ring

/-- First-order adjoint derivative of `fullHamiltonian` with respect to an interior-age or
new-vehicle stock `sPrev v a` (`a < A`). -/
theorem hasDerivAt_fullHamiltonian_stock_lt (A : ℕ) (hA : 0 < A) (G M : ℝ)
    (η ε₁ : Fin (A + 1) → ℝ) (P Q R : ℝ) (sPrev : Fin 2 → Fin (A + 1) → ℝ)
    (EPrev u : ℝ) (lam : Fin 2 → Fin (A + 1) → ℝ) (nu : ℝ)
    (v : Fin 2) (a : Fin (A + 1)) (ha : a.1 < A) :
    HasDerivAt
      (fun x ↦ fullHamiltonian A hA G M η ε₁ P Q R
        (Function.update sPrev v (Function.update (sPrev v) a x)) EPrev u lam nu)
      (-η ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ *
          (u * (1 - logitProb1 P Q R u) + lam 0 0 * logitProb1 P Q R u +
            lam 1 0 * (1 - logitProb1 P Q R u)) +
        lam v ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ * η ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ +
        M * nu * η ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ *
          ((if v = 0 then ε₁ ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ else 0) -
            logitProb1 P Q R u * ε₁ 0))
      (sPrev v a) :=
  hasDerivAt_fullHamiltonian_stock_common A hA G M η ε₁ P Q R sPrev EPrev u lam nu v a
    ⟨a.1 + 1, Nat.succ_lt_succ ha⟩ (η ⟨a.1 + 1, Nat.succ_lt_succ ha⟩)
    (by rw [dite_eq_left ha]) (sum_fullStepDeriv_lt A hA η (logitProb1 P Q R u) v ha)

/-- First-order adjoint derivative of `fullHamiltonian` with respect to the oldest-age stock
`sPrev v ⟨A, _⟩`. -/
theorem hasDerivAt_fullHamiltonian_stock_last (A : ℕ) (hA : 0 < A) (G M : ℝ)
    (η ε₁ : Fin (A + 1) → ℝ) (P Q R : ℝ) (sPrev : Fin 2 → Fin (A + 1) → ℝ)
    (EPrev u : ℝ) (lam : Fin 2 → Fin (A + 1) → ℝ) (nu : ℝ) (v : Fin 2) :
    HasDerivAt
      (fun x ↦ fullHamiltonian A hA G M η ε₁ P Q R
        (Function.update sPrev v (Function.update (sPrev v) ⟨A, Nat.lt_succ_self A⟩ x))
        EPrev u lam nu)
      (-η ⟨A, Nat.lt_succ_self A⟩ *
          (u * (1 - logitProb1 P Q R u) + lam 0 0 * logitProb1 P Q R u +
            lam 1 0 * (1 - logitProb1 P Q R u)) +
        lam v ⟨A, Nat.lt_succ_self A⟩ * η ⟨A, Nat.lt_succ_self A⟩ +
        M * nu * η ⟨A, Nat.lt_succ_self A⟩ *
          ((if v = 0 then ε₁ ⟨A, Nat.lt_succ_self A⟩ else 0) -
            logitProb1 P Q R u * ε₁ 0))
      (sPrev v ⟨A, Nat.lt_succ_self A⟩) :=
  hasDerivAt_fullHamiltonian_stock_common A hA G M η ε₁ P Q R sPrev EPrev u lam nu v
    ⟨A, Nat.lt_succ_self A⟩ ⟨A, Nat.lt_succ_self A⟩ (η ⟨A, Nat.lt_succ_self A⟩)
    (by rw [dite_eq_right (lt_irrefl A)]) (sum_fullStepDeriv_last A hA η (logitProb1 P Q R u) v)

/-- First-order adjoint derivative of `fullHamiltonian` with respect to cumulative CO2 emissions
`EPrev`. -/
theorem hasDerivAt_fullHamiltonian_cumEmission (A : ℕ) (hA : 0 < A) (G M : ℝ)
    (η ε₁ : Fin (A + 1) → ℝ) (P Q R : ℝ) (sPrev : Fin 2 → Fin (A + 1) → ℝ)
    (EPrev u : ℝ) (lam : Fin 2 → Fin (A + 1) → ℝ) (nu : ℝ) :
    HasDerivAt (fun E' ↦ fullHamiltonian A hA G M η ε₁ P Q R sPrev E' u lam nu) nu EPrev := by
  let c0 : ℝ :=
    u * (1 - logitProb1 P Q R u) * fullSales A G M η sPrev +
      ∑ v : Fin 2, ∑ a : Fin (A + 1),
        lam v a * fullStep A G M η (logitProb1 P Q R u) sPrev v a
  have hd := (hasDerivAt_id EPrev).add_const
    (∑ a : Fin (A + 1), M * ε₁ a * fullStep A G M η (logitProb1 P Q R u) sPrev 0 a)
  convert (hasDerivAt_const EPrev c0).fun_add (hd.const_mul nu) using 1
  · ext E'; dsimp [c0]
    exact fullHamiltonian_eq_inner A hA G M η ε₁ P Q R sPrev E' u lam nu
  · ring

/-! ### Reference scenarios, policy monotonicity, and Metropolitan France witness -/

/-- No-incentive reference policy (`I0`): `u(t) = 0`. -/
def policyI0 (_ : ℕ) : ℝ := 0

/-- Constant-incentive reference policy (`IC`): `u(t) = 5` (thousand euros). -/
def policyIC (_ : ℕ) : ℝ := 5

/-- Full-purchase-price EV subsidy reference policy (`IP`): `u(t) = C_2^P(t)`. -/
def policyIP (CP2 : ℕ → ℝ) (t : ℕ) : ℝ := CP2 t

/-- Unfolding lemma for `policyI0`. -/
theorem policyI0_def (t : ℕ) : policyI0 t = 0 := rfl

/-- Unfolding lemma for `policyIC`. -/
theorem policyIC_def (t : ℕ) : policyIC t = 5 := rfl

/-- Unfolding lemma for `policyIP`. -/
theorem policyIP_def (CP2 : ℕ → ℝ) (t : ℕ) : policyIP CP2 t = CP2 t := rfl

/-- Stock monotonicity with respect to thermal new-sales share: when `p₁' t ≤ p₁ t` on `(t₀, T]`,
total sales are nonnegative, and survival rates are nonnegative, the thermal stock is no larger
and the EV stock is no smaller under `p₁'` than under `p₁`. -/
theorem fullStockWithProb_mono_of_prob_le (A : ℕ) (hA : 0 < A) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (p₁' p₁ : ℕ → ℝ) (t₀ : ℕ) (s₀ : Fin 2 → Fin (A + 1) → ℝ)
    (T : ℕ) (hp : ∀ t, t₀ < t → t ≤ T → p₁' t ≤ p₁ t)
    (hN : ∀ t, t₀ < t → t ≤ T → 0 ≤ fullSalesAt A G M η p₁ t₀ s₀ t)
    (hη : ∀ a : Fin (A + 1), 0 ≤ η a) :
    ∀ t ≤ T, ∀ a : Fin (A + 1),
      fullStockWithProb A G M η p₁' t₀ s₀ t 0 a ≤
          fullStockWithProb A G M η p₁ t₀ s₀ t 0 a ∧
        fullStockWithProb A G M η p₁ t₀ s₀ t 1 a ≤
          fullStockWithProb A G M η p₁' t₀ s₀ t 1 a := by
  intro t ht
  induction t with
  | zero => intro a; exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      by_cases ht0 : t₀ ≤ t
      · have hp_t := hp (t + 1) (by omega) ht
        have hN_nonneg :
            0 ≤ fullSales A (G (t + 1)) (M (t + 1)) η
              (fullStockWithProb A G M η p₁ t₀ s₀ t) := by
          simpa [fullSalesAt_def] using hN (t + 1) (by omega) ht
        have hN_eq :
            fullSales A (G (t + 1)) (M (t + 1)) η (fullStockWithProb A G M η p₁' t₀ s₀ t) =
              fullSales A (G (t + 1)) (M (t + 1)) η (fullStockWithProb A G M η p₁ t₀ s₀ t) := by
          simpa [fullSalesAt_def] using fullSalesAt_indep A hA G M η p₁' p₁ t₀ s₀ (t + 1)
        intro a
        rw [fullStockWithProb_succ A G M η p₁' ht0 s₀,
          fullStockWithProb_succ A G M η p₁ ht0 s₀]
        by_cases ha0 : a.1 = 0
        · have ha : a = 0 := Fin.ext ha0; subst ha
          simp only [fullStep_zero_zero, fullStep_zero_one, hN_eq]
          exact ⟨mul_le_mul_of_nonneg_right hp_t hN_nonneg,
            mul_le_mul_of_nonneg_right (sub_le_sub_left hp_t 1) hN_nonneg⟩
        · by_cases haA : a.1 < A
          · simp_rw [fullStep_of_pos_of_lt A _ _ _ _ _ _ (Nat.pos_of_ne_zero ha0) haA]
            have ih_p := ih' ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩
            exact ⟨mul_le_mul_of_nonneg_left ih_p.1 (hη a),
              mul_le_mul_of_nonneg_left ih_p.2 (hη a)⟩
          · have ha_lt := a.isLt
            have ha : a = ⟨A, Nat.lt_succ_self A⟩ := Fin.ext (by dsimp; omega); subst ha
            simp_rw [fullStep_last A hA]
            have ih_p := ih' ⟨A - 1, Nat.lt_succ_of_le (Nat.sub_le A 1)⟩
            have ih_l := ih' ⟨A, Nat.lt_succ_self A⟩
            exact ⟨mul_le_mul_of_nonneg_left (add_le_add ih_p.1 ih_l.1) (hη _),
              mul_le_mul_of_nonneg_left (add_le_add ih_p.2 ih_l.2) (hη _)⟩
      · intro a; simp [fullStockWithProb, ht0]

/-- Cumulative CO2 emission monotonicity: whenever `p₁' ≤ p₁` on `(t₀, T]` and sales, mileage,
survival rates, and emission factors are nonnegative, cumulative emissions satisfy
`ℰ(T; p₁') ≤ ℰ(T; p₁)`. -/
theorem fullCumEmissionWithProb_mono_of_prob_le (A : ℕ) (hA : 0 < A) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (ε₁ : ℕ → Fin (A + 1) → ℝ) (p₁' p₁ : ℕ → ℝ) (t₀ : ℕ)
    (s₀ : Fin 2 → Fin (A + 1) → ℝ) (E₀ : ℝ) (T : ℕ)
    (hp : ∀ t, t₀ < t → t ≤ T → p₁' t ≤ p₁ t)
    (hN : ∀ t, t₀ < t → t ≤ T → 0 ≤ fullSalesAt A G M η p₁ t₀ s₀ t)
    (hη : ∀ a : Fin (A + 1), 0 ≤ η a)
    (hM : ∀ t, t₀ < t → t ≤ T → 0 ≤ M t)
    (hε : ∀ t a, t₀ < t → t ≤ T → 0 ≤ ε₁ t a) :
    fullCumEmissionWithProb A G M η ε₁ p₁' t₀ s₀ E₀ T ≤
      fullCumEmissionWithProb A G M η ε₁ p₁ t₀ s₀ E₀ T := by
  have hstock := fullStockWithProb_mono_of_prob_le A hA G M η p₁' p₁ t₀ s₀ T hp hN hη
  rw [fullCumEmissionWithProb_def, fullCumEmissionWithProb_def]
  refine add_le_add_right (Finset.sum_le_sum fun t ht ↦ ?_) E₀
  rw [Finset.mem_Icc] at ht; rw [fullEmission_def, fullEmission_def]
  exact Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (hstock t ht.2 a).1
      (mul_nonneg (hε t a (by omega) ht.2) (hM t (by omega) ht.2))

/-- Total EV stock monotonicity: whenever `p₁' ≤ p₁` on `(t₀, T]` and sales and survival rates are
nonnegative, total EV stock at horizon `T` is at least as large under `p₁'` as under `p₁`. -/
theorem fullEvStockWithProb_mono_of_prob_le (A : ℕ) (hA : 0 < A) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (p₁' p₁ : ℕ → ℝ) (t₀ : ℕ) (s₀ : Fin 2 → Fin (A + 1) → ℝ)
    (T : ℕ) (hp : ∀ t, t₀ < t → t ≤ T → p₁' t ≤ p₁ t)
    (hN : ∀ t, t₀ < t → t ≤ T → 0 ≤ fullSalesAt A G M η p₁ t₀ s₀ t)
    (hη : ∀ a : Fin (A + 1), 0 ≤ η a) :
    ∑ a : Fin (A + 1), fullStockWithProb A G M η p₁ t₀ s₀ T 1 a ≤
      ∑ a : Fin (A + 1), fullStockWithProb A G M η p₁' t₀ s₀ T 1 a :=
  Finset.sum_le_sum fun a _ ↦
    (fullStockWithProb_mono_of_prob_le A hA G M η p₁' p₁ t₀ s₀ T hp hN hη T le_rfl a).2

private theorem surv_sum_le_of_le_one {A : ℕ} {η : Fin (A + 1) → ℝ}
    (hη : ∀ a, 0 ≤ η a ∧ η a ≤ 1) {s : Fin 2 → Fin (A + 1) → ℝ} (hs : ∀ v a, 0 ≤ s v a) :
    ∑ v : Fin 2, ∑ a : Fin (A + 1),
        (if h : a.1 < A then η ⟨a.1 + 1, Nat.succ_lt_succ h⟩ * s v a
        else η ⟨A, Nat.lt_succ_self A⟩ * s v a) ≤
      ∑ v : Fin 2, ∑ a : Fin (A + 1), s v a := by
  refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
  split_ifs with h
  · simpa using mul_le_of_le_one_left (hs v a) (hη _).2
  · simpa using mul_le_of_le_one_left (hs v a) (hη _).2

/-- Sufficient nonnegativity and demand-growth conditions guaranteeing strictly positive annual
new vehicle sales `0 < fullSalesAt ... t` for all `t ∈ Icc (t₀ + 1) T` and nonnegative stocks
along `fullStockWithProb`. -/
theorem fullSalesAt_pos_of_mono (A : ℕ) (hA : 0 < A) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (p₁ : ℕ → ℝ) (t₀ : ℕ) (s₀ : Fin 2 → Fin (A + 1) → ℝ) (T : ℕ)
    (hη : ∀ a : Fin (A + 1), 0 ≤ η a ∧ η a ≤ 1)
    (hp₁ : ∀ t, t₀ < t → t ≤ T → 0 ≤ p₁ t ∧ p₁ t ≤ 1)
    (hs₀ : ∀ v a, 0 ≤ s₀ v a)
    (hsum₀ : ∑ v : Fin 2, ∑ a : Fin (A + 1), s₀ v a ≤ G t₀ / M t₀)
    (hGM : ∀ t, t₀ ≤ t → t < T → G t / M t < G (t + 1) / M (t + 1)) :
    (∀ t ≤ T, ∀ v a, 0 ≤ fullStockWithProb A G M η p₁ t₀ s₀ t v a) ∧
      (∀ t, t₀ < t → t ≤ T → 0 < fullSalesAt A G M η p₁ t₀ s₀ t) := by
  have hstep_pos : ∀ (t : ℕ), t ≤ T →
      (∀ v a, 0 ≤ fullStockWithProb A G M η p₁ t₀ s₀ t v a) ∧
      (t₀ ≤ t → ∑ v : Fin 2, ∑ a : Fin (A + 1),
        fullStockWithProb A G M η p₁ t₀ s₀ t v a ≤ G t / M t) := by
    intro t ht
    induction t with
    | zero =>
        refine ⟨hs₀, fun ht0 ↦ ?_⟩
        have ht0z : t₀ = 0 := by omega
        subst ht0z
        exact hsum₀
    | succ t ih =>
        have ih' := ih (Nat.le_of_succ_le ht)
        by_cases ht0 : t₀ ≤ t
        · have hsurv := surv_sum_le_of_le_one hη ih'.1
          have hprev_sum := ih'.2 ht0
          have hN_pos : 0 < fullSales A (G (t + 1)) (M (t + 1)) η
              (fullStockWithProb A G M η p₁ t₀ s₀ t) := by
            rw [fullSales_def]; linarith [hGM t ht0 (by omega)]
          have hp_bounds := hp₁ (t + 1) (by omega) ht
          refine ⟨?_, fun _ ↦ by rw [fullStockWithProb_sum_eq_div A hA G M η p₁ (by omega) s₀]⟩
          intro v a; rw [fullStockWithProb_succ A G M η p₁ ht0 s₀]
          by_cases ha0 : a.1 = 0
          · have ha : a = 0 := Fin.ext ha0; subst ha; rw [fullStep_zero]; split_ifs
            · exact mul_nonneg hp_bounds.1 hN_pos.le
            · exact mul_nonneg (sub_nonneg.mpr hp_bounds.2) hN_pos.le
          · by_cases haA : a.1 < A
            · rw [fullStep_of_pos_of_lt A _ _ _ _ _ _ (Nat.pos_of_ne_zero ha0) haA]
              exact mul_nonneg (hη a).1 (ih'.1 v _)
            · have ha_lt := a.isLt
              have ha : a = ⟨A, Nat.lt_succ_self A⟩ := Fin.ext (by dsimp; omega); subst ha
              rw [fullStep_last A hA]
              exact mul_nonneg (hη _).1 (add_nonneg (ih'.1 v _) (ih'.1 v _))
        · refine ⟨fun v a ↦ by simp [fullStockWithProb, ht0, hs₀ v a], fun ht0' ↦ ?_⟩
          have hteq : t₀ = t + 1 := by omega
          rw [fullStockWithProb_le A G M η p₁ (by omega) s₀, ← hteq]; exact hsum₀
  refine ⟨fun t ht ↦ (hstep_pos t ht).1, fun t ht0 htT ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [fullSalesAt_def, fullSales_def]; simp only [Nat.add_sub_cancel]
  have hsurv := surv_sum_le_of_le_one hη (hstep_pos k (Nat.le_of_succ_le htT)).1
  have hprev_sum := (hstep_pos k (Nat.le_of_succ_le htT)).2 (by omega)
  linarith [hGM k (by omega) (by omega)]

/-- Policy ordering theorem across the four reference scenarios (`BI`, `IP`, `IC`, `I0`):
monotone incentive levels `0 ≤ 5 ≤ CP2 t` induce reverse ordering on cumulative CO2 emissions
`ℰ_BI(T) ≤ ℰ_IP(T) ≤ ℰ_IC(T) ≤ ℰ_I0(T)`, forward ordering on total EV stock
`S₂_I0(T) ≤ S₂_IC(T) ≤ S₂_IP(T) ≤ S₂_BI(T)`, and forward ordering on total incentive expenditure
`0 = I(T; I0) ≤ I(T; IC) ≤ I(T; IP)`. -/
theorem policy_order_cumEmission_and_evStock (A : ℕ) (hA : 0 < A) (G M : ℕ → ℝ)
    (η : Fin (A + 1) → ℝ) (ε₁ : ℕ → Fin (A + 1) → ℝ) (P Q R CP2 : ℕ → ℝ)
    (t₀ : ℕ) (s₀ : Fin 2 → Fin (A + 1) → ℝ) (E₀ : ℝ) (T : ℕ)
    (hCP2 : ∀ t, t₀ < t → t ≤ T → (5 : ℝ) ≤ CP2 t)
    (hP : ∀ t, t₀ < t → t ≤ T → 0 < P t)
    (hQ : ∀ t, t₀ < t → t ≤ T → 0 < Q t)
    (hR : ∀ t, t₀ < t → t ≤ T → 1 < R t)
    (hη : ∀ a : Fin (A + 1), 0 ≤ η a)
    (hM : ∀ t, t₀ < t → t ≤ T → 0 ≤ M t)
    (hε : ∀ t a, t₀ < t → t ≤ T → 0 ≤ ε₁ t a)
    (hN : ∀ t, t₀ < t → t ≤ T → 0 ≤ fullSalesAt A G M η (fun _ ↦ 0) t₀ s₀ t) :
    fullCumEmissionWithProb A G M η ε₁ (fun _ ↦ 0) t₀ s₀ E₀ T ≤
        fullCumEmission A G M η ε₁ P Q R (policyIP CP2) t₀ s₀ E₀ T ∧
      fullCumEmission A G M η ε₁ P Q R (policyIP CP2) t₀ s₀ E₀ T ≤
        fullCumEmission A G M η ε₁ P Q R policyIC t₀ s₀ E₀ T ∧
      fullCumEmission A G M η ε₁ P Q R policyIC t₀ s₀ E₀ T ≤
        fullCumEmission A G M η ε₁ P Q R policyI0 t₀ s₀ E₀ T ∧
      (∑ a : Fin (A + 1), fullStock A G M η P Q R policyI0 t₀ s₀ T 1 a) ≤
        (∑ a : Fin (A + 1), fullStock A G M η P Q R policyIC t₀ s₀ T 1 a) ∧
      (∑ a : Fin (A + 1), fullStock A G M η P Q R policyIC t₀ s₀ T 1 a) ≤
        (∑ a : Fin (A + 1), fullStock A G M η P Q R (policyIP CP2) t₀ s₀ T 1 a) ∧
      (∑ a : Fin (A + 1), fullStock A G M η P Q R (policyIP CP2) t₀ s₀ T 1 a) ≤
        (∑ a : Fin (A + 1), fullStockWithProb A G M η (fun _ ↦ 0) t₀ s₀ T 1 a) ∧
      fullTotalBudget A G M η P Q R policyI0 t₀ s₀ T = 0 ∧
      0 ≤ fullTotalBudget A G M η P Q R policyIC t₀ s₀ T ∧
      fullTotalBudget A G M η P Q R policyIC t₀ s₀ T ≤
        fullTotalBudget A G M η P Q R (policyIP CP2) t₀ s₀ T := by
  let pBI : ℕ → ℝ := fun _ ↦ 0
  let pIP : ℕ → ℝ := fun t ↦ logitProb1 (P t) (Q t) (R t) (policyIP CP2 t)
  let pIC : ℕ → ℝ := fun t ↦ logitProb1 (P t) (Q t) (R t) (policyIC t)
  let pI0 : ℕ → ℝ := fun t ↦ logitProb1 (P t) (Q t) (R t) (policyI0 t)
  have h_BI_IP : ∀ t, t₀ < t → t ≤ T → pBI t ≤ pIP t := fun t ht0 htT ↦
    (logitProb1_pos (hP t ht0 htT) (hQ t ht0 htT) (R t) (policyIP CP2 t)).le
  have h_IP_IC : ∀ t, t₀ < t → t ≤ T → pIP t ≤ pIC t := fun t ht0 htT ↦
    (logitProb1_strictAnti (hP t ht0 htT) (hQ t ht0 htT) (hR t ht0 htT)).antitone
      (hCP2 t ht0 htT)
  have h_IC_I0 : ∀ t, t₀ < t → t ≤ T → pIC t ≤ pI0 t := fun t ht0 htT ↦
    (logitProb1_strictAnti (hP t ht0 htT) (hQ t ht0 htT) (hR t ht0 htT)).antitone
      (by norm_num [policyIC_def, policyI0_def])
  have hN_any : ∀ p t, t₀ < t → t ≤ T → 0 ≤ fullSalesAt A G M η p t₀ s₀ t :=
    fun p t ht0 htT ↦
      (fullSalesAt_indep A hA G M η p (fun _ ↦ 0) t₀ s₀ t).symm ▸ hN t ht0 htT
  have hI0 : fullTotalBudget A G M η P Q R policyI0 t₀ s₀ T = 0 := by
    simp [fullTotalBudget_def, fullTotalBudgetWithProb_def, policyI0_def]
  have hIC_nonneg : 0 ≤ fullTotalBudget A G M η P Q R policyIC t₀ s₀ T := by
    rw [fullTotalBudget_def, fullTotalBudgetWithProb_def]
    refine Finset.sum_nonneg fun t ht ↦ ?_; rw [Finset.mem_Icc] at ht
    have hprob2 : 0 ≤ 1 - logitProb1 (P t) (Q t) (R t) (policyIC t) := by
      rw [← logitProb2_def]
      exact (logitProb2_pos (hP t (by omega) ht.2) (hQ t (by omega) ht.2) (R t) _).le
    rw [policyIC_def]
    exact mul_nonneg (mul_nonneg (by norm_num) (hN_any pIC t (by omega) ht.2)) hprob2
  have hIC_IP :
      fullTotalBudget A G M η P Q R policyIC t₀ s₀ T ≤
        fullTotalBudget A G M η P Q R (policyIP CP2) t₀ s₀ T := by
    rw [fullTotalBudget_def, fullTotalBudgetWithProb_def,
      fullTotalBudget_def, fullTotalBudgetWithProb_def]
    refine Finset.sum_le_sum fun t ht ↦ ?_; rw [Finset.mem_Icc] at ht
    have hN_eq := fullSalesAt_indep A hA G M η pIC pIP t₀ s₀ t
    have hN_t := hN_any pIP t (by omega) ht.2
    have hmono := (mul_logitProb2_strictMonoOn
      (hP t (by omega) ht.2) (hQ t (by omega) ht.2) (hR t (by omega) ht.2)).monotoneOn
      (show (policyIC t : ℝ) ∈ Set.Ici 0 by simp [policyIC_def])
      (show policyIP CP2 t ∈ Set.Ici 0 by
        change 0 ≤ CP2 t; linarith [hCP2 t (by omega) ht.2])
      (show policyIC t ≤ policyIP CP2 t by
        rw [policyIC_def, policyIP_def]; exact hCP2 t (by omega) ht.2)
    rw [logitProb2_def, logitProb2_def] at hmono
    have hc1 : policyIC t * fullSalesAt A G M η pIC t₀ s₀ t * (1 - pIC t) =
        fullSalesAt A G M η pIP t₀ s₀ t * (policyIC t * (1 - pIC t)) := by rw [hN_eq]; ring
    have hc2 : policyIP CP2 t * fullSalesAt A G M η pIP t₀ s₀ t * (1 - pIP t) =
        fullSalesAt A G M η pIP t₀ s₀ t * (policyIP CP2 t * (1 - pIP t)) := by ring
    rw [hc1, hc2]; exact mul_le_mul_of_nonneg_left hmono hN_t
  exact ⟨
    fullCumEmissionWithProb_mono_of_prob_le A hA G M η ε₁ pBI pIP t₀ s₀ E₀ T
      h_BI_IP (hN_any pIP) hη hM hε,
    fullCumEmissionWithProb_mono_of_prob_le A hA G M η ε₁ pIP pIC t₀ s₀ E₀ T
      h_IP_IC (hN_any pIC) hη hM hε,
    fullCumEmissionWithProb_mono_of_prob_le A hA G M η ε₁ pIC pI0 t₀ s₀ E₀ T
      h_IC_I0 (hN_any pI0) hη hM hε,
    fullEvStockWithProb_mono_of_prob_le A hA G M η pIC pI0 t₀ s₀ T h_IC_I0 (hN_any pI0) hη,
    fullEvStockWithProb_mono_of_prob_le A hA G M η pIP pIC t₀ s₀ T h_IP_IC (hN_any pIC) hη,
    fullEvStockWithProb_mono_of_prob_le A hA G M η pBI pIP t₀ s₀ T h_BI_IP (hN_any pIP) hη,
    hI0, hIC_nonneg, hIC_IP⟩

/-! ### Metropolitan France case-study parameters and non-vacuity witness -/

/-- Number of non-new age classes (`A = 30`, giving 31 age classes `0..30`) in the France study. -/
def franceA : ℕ := 30

/-- Positivity of `franceA`. -/
theorem franceA_pos : 0 < franceA := by decide

/-- Initial year `t₀ = 2022` for the Metropolitan France case study. -/
def franceT0 : ℕ := 2022

/-- Terminal horizon `T = 2050` for the Metropolitan France case study. -/
def franceT : ℕ := 2050

/-- Logit purchase-price sensitivity `p^P = -0.3`. -/
def francePP : ℝ := -0.3

/-- Logit operating-cost sensitivity `p^O = -0.15`. -/
def francePO : ℝ := -0.15

/-- Logit infrastructure-development sensitivity `p^I = -0.3`. -/
def francePI : ℝ := -0.3

/-- Logit utility scale parameter `μ = 6.75`. -/
def franceMu : ℝ := 6.75

/-- Bass innovation coefficient `p = 0.02`. -/
def franceBassP : ℝ := 0.02

/-- Bass imitation coefficient `q = 0.4`. -/
def franceBassQ : ℝ := 0.4

/-- Constant annual passenger-car mileage `M = 13.5` (thousand km/year) in the France study. -/
def franceMileage (_ : ℕ) : ℝ := 13.5

/-- Calibrated vehicle purchase prices `C_v^P(t)` (in thousand euros) for France over 2022–2050. -/
def franceCP (v : Fin 2) (t : ℕ) : ℝ :=
  if v = 0 then
    if t ≤ 2030 then 27.8 + 0.15 * ((t : ℝ) - 2022)
    else 29.0 + 0.45 * ((t : ℝ) - 2030)
  else
    if t ≤ 2030 then 32.44 - 0.78 * ((t : ℝ) - 2022)
    else if t < 2050 then 26.2 - 0.11 * ((t : ℝ) - 2030)
    else 25.0

/-- Calibrated vehicle operating costs `C_v^O(t)` (in euros/year) for France over 2022–2050. -/
def franceCO (v : Fin 2) (t : ℕ) : ℝ :=
  if v = 0 then
    if t ≤ 2030 then 556 + 3 * ((t : ℝ) - 2022)
    else 580 + 9 * ((t : ℝ) - 2030)
  else
    if t ≤ 2030 then 648.8 - 15.6 * ((t : ℝ) - 2022)
    else if t < 2050 then 524 - 2.2 * ((t : ℝ) - 2030)
    else 500

/-- Average vehicle purchase price across thermal and electric models in year `t`. -/
noncomputable def franceCbarP (t : ℕ) : ℝ := (franceCP 0 t + franceCP 1 t) / 2

/-- Average vehicle operating cost across thermal and electric models in year `t`. -/
noncomputable def franceCbarO (t : ℕ) : ℝ := (franceCO 0 t + franceCO 1 t) / 2

/-- Calibrated EV charging-infrastructure availability index `c_2^I(t)` over 2022–2050. -/
def franceC2I (t : ℕ) : ℝ :=
  if t ≤ 2028 then 0.2 + 0.05 * ((t : ℝ) - 2022)
  else if t ≤ 2033 then 0.5 + 0.1 * ((t : ℝ) - 2028)
  else 1.0

/-- Discrete Bass adoption coefficient `c_2^A(t)` calibrated from 2018. -/
def franceC2A (t : ℕ) : ℝ := bassEulerCoeff franceBassP franceBassQ (t - 2018)

/-- Thermal vehicle utility `U₁(t)` in the France logit model. -/
noncomputable def franceU1 (t : ℕ) : ℝ :=
  logitUtility1 francePP francePO (franceCP 0 t) (franceCO 0 t)
    (franceCbarP t) (franceCbarO t)

/-- Thermal logit coefficient `P(t)` in the France case study. -/
noncomputable def franceP (t : ℕ) : ℝ := logitCoeffP franceMu (franceU1 t)

/-- Electric zero-incentive logit coefficient `Q(t)` in the France case study. -/
noncomputable def franceQ (t : ℕ) : ℝ :=
  logitCoeffQ franceMu francePP francePO francePI (franceC2A t) (franceC2I t)
    (franceCP 1 t) (franceCO 1 t) (franceCbarP t) (franceCbarO t)

/-- Electric incentive-sensitivity base `R(t)` in the France case study. -/
noncomputable def franceR (t : ℕ) : ℝ :=
  logitCoeffR franceMu francePP (franceC2A t) (franceCbarP t)

/-- Calibrated annual passenger-car transport demand `G(t)` (in Mvkm) over 2022–2050. -/
def franceG (t : ℕ) : ℝ :=
  483619.836858635 + 3427.92166809 * ((t : ℝ) - 2022) -
    50.273244145 * ((t : ℝ) - 2022) ^ 2

/-- Calibrated age-dependent vehicle survival rate `η_a` for age classes `a = 0..30`. -/
def franceEta (a : Fin (franceA + 1)) : ℝ :=
  if a.1 ≤ 5 then 1 else 0.99298212 - 0.01038171 * ((a.1 : ℝ) - 6)

/-- Age-shifted thermal CO2 emission factor `ε_{1,a}(t)` using `quadEmissionFactor`. -/
def franceEps1 (t : ℕ) (a : Fin (franceA + 1)) : ℝ :=
  ageEmissionFactor quadEmissionFactor (t : ℝ) (a.1 : ℝ)

/-- Initial 2022 passenger-car stock (in thousand vehicles across `31` age classes), matching the
2022 EV fleet `276.883` thousand vehicles and total fleet capacity `483619.836858635 / 13.5`. -/
noncomputable def franceS0 (v : Fin 2) (_a : Fin (franceA + 1)) : ℝ :=
  if v = 0 then 35546.808 / 31 else 276.883 / 31

private theorem france_CP_bounds {t : ℕ} (ht0 : 2022 ≤ t) (htT : t ≤ 2050) :
    27.8 ≤ franceCP 0 t ∧ 24.11 ≤ franceCP 1 t := by
  have ht_ge : (2022 : ℝ) ≤ t := by exact_mod_cast ht0
  have ht_le : (t : ℝ) ≤ 2050 := by exact_mod_cast htT
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [franceCP, ↓reduceIte, h10]
  constructor
  · split_ifs with h
    · linarith
    · have ht_gt : (2030 : ℝ) < t := by exact_mod_cast (Nat.lt_of_not_le h)
      linarith
  · split_ifs with h1 h2
    · have ht_le30 : (t : ℝ) ≤ 2030 := by exact_mod_cast h1
      linarith
    · have ht_gt30 : (2030 : ℝ) < t := by exact_mod_cast (Nat.lt_of_not_le h1)
      have ht_le49 : (t : ℝ) ≤ 2049 := by exact_mod_cast (Nat.le_pred_of_lt h2)
      linarith
    · norm_num

private theorem france_c2A_bounds (t : ℕ) : 0 ≤ franceC2A t ∧ franceC2A t < 1 := by
  rw [franceC2A]
  refine ⟨bassEulerCoeff_nonneg (by norm_num [franceBassP]) (by norm_num [franceBassQ])
    (by norm_num [franceBassP, franceBassQ]) _, ?_⟩
  have hpeak := bassEulerCoeff_le_peak franceBassP franceBassQ
    (by norm_num [franceBassQ]) (t - 2018)
  have hval : (franceBassP + franceBassQ) ^ 2 / (4 * franceBassQ) = 0.11025 := by
    rw [franceBassP, franceBassQ]; exact bassPeak_france
  linarith

private theorem france_eta_bounds (a : Fin (franceA + 1)) :
    0 < franceEta a ∧ franceEta a ≤ 1 := by
  have ha_le : (a.1 : ℝ) ≤ 30 := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  rw [franceEta]; split_ifs with h
  · norm_num
  · have ha_ge : (6 : ℝ) ≤ a.1 := by exact_mod_cast (Nat.lt_of_not_le h)
    constructor <;> linarith

private theorem france_G_strictMono {t : ℕ} (ht0 : 2022 ≤ t) (htT : t < 2050) :
    franceG t < franceG (t + 1) := by
  have ht_ge : (2022 : ℝ) ≤ t := by exact_mod_cast ht0
  have ht_le : (t : ℝ) ≤ 2049 := by exact_mod_cast (Nat.le_of_lt_succ htT)
  have hdiff : franceG (t + 1) - franceG t =
      3377.648423945 - 100.54648829 * ((t : ℝ) - 2022) := by
    simp only [franceG, Nat.cast_add, Nat.cast_one]; ring
  linarith

/-- Simultaneous non-vacuity witness for the Metropolitan France case study (`2022 ≤ t ≤ 2050`):
all logit positivity, `1 < R`, strict monotonicity of choice probabilities and incentive
expenditure, `5 ≤ C_2^P(t)`, survival-rate bounds `0 < η_a ≤ 1`, positive mileage and emission
factors, strictly positive initial stocks, and strictly positive annual vehicle sales `0 < N(t)`
hold simultaneously. -/
theorem france_params_valid :
    (∀ t ∈ Finset.Icc franceT0 franceT,
      0 < franceP t ∧ 0 < franceQ t ∧ 1 < franceR t ∧
        StrictAnti (logitProb1 (franceP t) (franceQ t) (franceR t)) ∧
        StrictMono (logitProb2 (franceP t) (franceQ t) (franceR t)) ∧
        StrictMonoOn (fun u ↦ u * logitProb2 (franceP t) (franceQ t) (franceR t) u)
          (Set.Ici 0) ∧
        (5 : ℝ) ≤ franceCP 1 t ∧ 0 < franceMileage t ∧
        ∀ a : Fin (franceA + 1), 0 < franceEps1 t a) ∧
    (∀ a : Fin (franceA + 1), 0 < franceEta a ∧ franceEta a ≤ 1) ∧
    (∀ v a, 0 < franceS0 v a) ∧
    (∀ p₁ : ℕ → ℝ, ∀ t ∈ Finset.Icc (franceT0 + 1) franceT,
      0 < fullSalesAt franceA franceG franceMileage franceEta p₁ franceT0 franceS0 t) := by
  have hs0_pos : ∀ v a, 0 < franceS0 v a := fun v a ↦ by
    rw [franceS0]; split_ifs <;> norm_num
  have hsum0 :
      ∑ v : Fin 2, ∑ a : Fin (franceA + 1), franceS0 v a ≤
        franceG franceT0 / franceMileage franceT0 := by
    have hcard : (Finset.univ : Finset (Fin (franceA + 1))).card = 31 := Finset.card_fin 31
    have h0 : ∑ a : Fin (franceA + 1), franceS0 0 a = 35546.808 := by
      simp only [franceS0, ↓reduceIte, Finset.sum_const, hcard]; norm_num
    have h1 : ∑ a : Fin (franceA + 1), franceS0 1 a = 276.883 := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [franceS0, ite_eq_right h10, Finset.sum_const, hcard]; norm_num
    rw [Fin.sum_univ_two, h0, h1, franceG, franceMileage, franceT0]; norm_num
  have hGM : ∀ t, franceT0 ≤ t → t < franceT →
      franceG t / franceMileage t < franceG (t + 1) / franceMileage (t + 1) :=
    fun t ht0 htT ↦ by
      rw [franceMileage, franceMileage]
      exact div_lt_div_of_pos_right (france_G_strictMono ht0 htT) (by norm_num)
  have hsales_zero := (fullSalesAt_pos_of_mono franceA franceA_pos franceG franceMileage franceEta
    (fun _ ↦ 0) franceT0 franceS0 franceT
    (fun a ↦ ⟨(france_eta_bounds a).1.le, (france_eta_bounds a).2⟩)
    (fun _ _ _ ↦ ⟨le_rfl, by norm_num⟩) (fun v a ↦ (hs0_pos v a).le) hsum0 hGM).2
  refine ⟨?_, france_eta_bounds, hs0_pos, ?_⟩
  · intro t ht; rw [Finset.mem_Icc] at ht
    have hCP := france_CP_bounds ht.1 ht.2
    have hCbarP : 0 < franceCbarP t := by rw [franceCbarP]; linarith
    have hc2A := france_c2A_bounds t
    have hP : 0 < franceP t := logitCoeffP_pos _ _
    have hQ : 0 < franceQ t := logitCoeffQ_pos _ _ _ _ _ _ _ _ _ _
    have hR : 1 < franceR t :=
      one_lt_logitCoeffR (by norm_num [franceMu]) hc2A.2 (by norm_num [francePP]) hCbarP
    refine ⟨hP, hQ, hR, logitProb1_strictAnti hP hQ hR, logitProb2_strictMono hP hQ hR,
      mul_logitProb2_strictMonoOn hP hQ hR, by linarith, by norm_num [franceMileage], fun a ↦ ?_⟩
    rw [franceEps1, ageEmissionFactor_def]; exact quadEmissionFactor_pos _
  · intro p₁ t ht; rw [Finset.mem_Icc] at ht
    rw [fullSalesAt_indep franceA franceA_pos franceG franceMileage franceEta p₁ (fun _ ↦ 0)
      franceT0 franceS0 t]
    exact hsales_zero t ht.1 ht.2

/-- Reference policy ordering instantiated unconditionally on the Metropolitan France case study at
horizon `T = 2050`. -/
theorem france_policy_ordering (E₀ : ℝ) :
    fullCumEmissionWithProb franceA franceG franceMileage franceEta franceEps1
        (fun _ ↦ 0) franceT0 franceS0 E₀ franceT ≤
      fullCumEmission franceA franceG franceMileage franceEta franceEps1
        franceP franceQ franceR (policyIP (franceCP 1)) franceT0 franceS0 E₀ franceT ∧
    fullCumEmission franceA franceG franceMileage franceEta franceEps1
        franceP franceQ franceR (policyIP (franceCP 1)) franceT0 franceS0 E₀ franceT ≤
      fullCumEmission franceA franceG franceMileage franceEta franceEps1
        franceP franceQ franceR policyIC franceT0 franceS0 E₀ franceT ∧
    fullCumEmission franceA franceG franceMileage franceEta franceEps1
        franceP franceQ franceR policyIC franceT0 franceS0 E₀ franceT ≤
      fullCumEmission franceA franceG franceMileage franceEta franceEps1
        franceP franceQ franceR policyI0 franceT0 franceS0 E₀ franceT ∧
    (∑ a : Fin (franceA + 1), fullStock franceA franceG franceMileage franceEta
        franceP franceQ franceR policyI0 franceT0 franceS0 franceT 1 a) ≤
      (∑ a : Fin (franceA + 1), fullStock franceA franceG franceMileage franceEta
        franceP franceQ franceR policyIC franceT0 franceS0 franceT 1 a) ∧
    (∑ a : Fin (franceA + 1), fullStock franceA franceG franceMileage franceEta
        franceP franceQ franceR policyIC franceT0 franceS0 franceT 1 a) ≤
      (∑ a : Fin (franceA + 1), fullStock franceA franceG franceMileage franceEta
        franceP franceQ franceR (policyIP (franceCP 1)) franceT0 franceS0 franceT 1 a) ∧
    (∑ a : Fin (franceA + 1), fullStock franceA franceG franceMileage franceEta
        franceP franceQ franceR (policyIP (franceCP 1)) franceT0 franceS0 franceT 1 a) ≤
      (∑ a : Fin (franceA + 1),
        fullStockWithProb franceA franceG franceMileage franceEta
          (fun _ ↦ 0) franceT0 franceS0 franceT 1 a) ∧
    fullTotalBudget franceA franceG franceMileage franceEta
        franceP franceQ franceR policyI0 franceT0 franceS0 franceT = 0 ∧
    0 ≤ fullTotalBudget franceA franceG franceMileage franceEta
        franceP franceQ franceR policyIC franceT0 franceS0 franceT ∧
    fullTotalBudget franceA franceG franceMileage franceEta
        franceP franceQ franceR policyIC franceT0 franceS0 franceT ≤
      fullTotalBudget franceA franceG franceMileage franceEta
        franceP franceQ franceR (policyIP (franceCP 1)) franceT0 franceS0 franceT := by
  have hv := france_params_valid
  refine policy_order_cumEmission_and_evStock franceA franceA_pos franceG franceMileage
    franceEta franceEps1 franceP franceQ franceR (franceCP 1)
    franceT0 franceS0 E₀ franceT
    (fun t _ htT ↦ (hv.1 t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)).2.2.2.2.2.2.1)
    (fun t _ htT ↦ (hv.1 t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)).1)
    (fun t _ htT ↦ (hv.1 t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)).2.1)
    (fun t _ htT ↦ (hv.1 t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)).2.2.1)
    (fun a ↦ (hv.2.1 a).1.le)
    (fun t _ htT ↦ (hv.1 t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)).2.2.2.2.2.2.2.1.le)
    (fun t a _ htT ↦ ((hv.1 t (Finset.mem_Icc.mpr ⟨by omega, htT⟩)).2.2.2.2.2.2.2.2 a).le)
    (fun t ht0 htT ↦ (hv.2.2.2 (fun _ ↦ 0) t (Finset.mem_Icc.mpr ⟨ht0, htT⟩)).le)

end Papers.arxiv_2502_02622
