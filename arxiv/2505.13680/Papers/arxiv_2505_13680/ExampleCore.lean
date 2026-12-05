module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Prasad, Maria-Florina Balcan,
   Tuomas Sandholm, "Weakest Bidder Types and New Core-Selecting Combinatorial Auctions",
   arXiv:2505.13680 (v1), https://arxiv.org/abs/2505.13680v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13680.OptimalIncentives

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three-Item, Ten-Bidder Geometric Core Example (Example 4.5 & Figure 1)

This module formalizes Example 4.5 (`\label{example:core}`, line 213) and Figure 1
(`\label{fig:core}`, line 217) of Siddharth Prasad, Maria-Florina Balcan, and Tuomas Sandholm,
*"Weakest Bidder Types and New Core-Selecting Combinatorial Auctions"* (`arXiv:2505.13680v1`),
and instantiates the paper's main impossibility and Pareto-optimality theorems on this concrete
auction:

In a 3-item (`Fin 3`), 10-bidder (`Fin 10`) single-minded combinatorial auction where bidders
$0, 1, 2$ win $\{0\}, \{1\}, \{2\}$ at valuation $20$ each, VCG prices are $(10, 10, 10)$,
while side information $\Theta_1 = \{v_1(\{1\}) \ge 17\}$ and $\Theta_2 = \{v_2(\{2\}) \ge 15\}$
raises the weakest-type prices to $(10, 17, 15)$. The vanilla VCG-nearest minimum-revenue core
point is $(14, 14, 13)$ with revenue $41$, whereas the WT-nearest minimum-revenue core point
is $(11, 17, 15)$ with revenue $43 > 41$. Because $\vec{p}^{\mathrm{WT}} = (10, 17, 15)$ violates
$p_0 + p_1 \ge 28$, no efficient, incentive-compatible, individually rational auction on
`ex45Theta` selects a core vector (`ex45_no_ic_core_selecting_auction`), while the WT-nearest
point `ex45WTNear` is strictly Pareto optimal for winner deviation gains among all core-selecting
payment rules (`ex45_wtNear_paretoOptimal`).

## Main declarations

- `Papers.arxiv_2505_13680.ex45B`,
  `Papers.arxiv_2505_13680.ex45Valuation`,
  `Papers.arxiv_2505_13680.ex45Theta`,
  `Papers.arxiv_2505_13680.ex45SStar`,
  `Papers.arxiv_2505_13680.ex45VCGNear`,
  `Papers.arxiv_2505_13680.ex45WTNear`,
  `Papers.arxiv_2505_13680.ex45AllocationRule`.
- `Papers.arxiv_2505_13680.exampleCore_4_5`.
- `Papers.arxiv_2505_13680.ex45_no_ic_core_selecting_auction`,
  `Papers.arxiv_2505_13680.ex45_wtNear_paretoOptimal`,
  `Papers.arxiv_2505_13680.ex45_wtNear_paretoOptimal_globalRules`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 4,
lines 213–222):
- Example 4.5 (`\label{example:core}`, lines 213–215) and Figure 1 (`\label{fig:core}`,
  lines 217–222): `ex45Bundle`, `ex45Val`, `ex45B`, `ex45Valuation`, `ex45Theta`, `ex45SStar`,
  `ex45VCGNear`, `ex45WTNear`, `exampleCore_4_5`.
- Concrete instantiation of Theorem 3.1 (Part 1) and Corollary 4.4 / Pareto optimality on the
  Example 4.5 auction: `ex45_no_ic_core_selecting_auction`, `ex45AllocationRule`,
  `ex45_wtNear_paretoOptimal`, `ex45_wtNear_paretoOptimal_globalRules`.

## Formalization Notes

None in Example 4.5 or Figure 1.
-/

public section

namespace Papers.arxiv_2505_13680

open Function

/-- Desired bundle of bidder $j \in \mathrm{Fin}\, 10$ in the 3-item, 10-bidder auction. -/
def ex45Bundle (j : Fin 10) : Finset (Fin 3) :=
  match j.val with
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}
  | 3 => {0, 1}
  | 4 => {0, 2}
  | 5 => {1, 2}
  | 6 => {0}
  | 7 => {1}
  | 8 => {2}
  | _ => {0, 1, 2}

/-- Single-minded valuation value of bidder $j \in \mathrm{Fin}\, 10$ in the 3-item, 10-bidder
auction. -/
def ex45Val (j : Fin 10) : ℝ :=
  match j.val with
  | 0 => 20
  | 1 => 20
  | 2 => 20
  | 3 => 28
  | 4 => 26
  | 5 => 23
  | 6 => 10
  | 7 => 10
  | 8 => 10
  | _ => 41

/-- Bidding language $B_j = \{\emptyset, \mathrm{ex45Bundle}\, j\}$ of bidder $j$. -/
def ex45B (j : Fin 10) : Finset (Finset (Fin 3)) :=
  {∅, ex45Bundle j}

/-- Single-minded valuation profile $\vec{v}$ of the 3-item, 10-bidder auction. -/
def ex45Valuation (j : Fin 10) (S : Finset (Fin 3)) : ℝ :=
  if S = ex45Bundle j then ex45Val j else 0

/-- Joint type space $\Theta$ encoding $v_1(\{1\}) \ge 17$ and $v_2(\{2\}) \ge 15$. -/
def ex45Theta : Set (Fin 10 → Finset (Fin 3) → ℝ) :=
  {w | IsNonnegValuationMap w ∧
    (∀ S, S ≠ {1} → w 1 S = 0) ∧ 17 ≤ w 1 {1} ∧
    (∀ S, S ≠ {2} → w 2 S = 0) ∧ 15 ≤ w 2 {2}}

/-- Efficient allocation $\vec{S}^* = (\{0\}, \{1\}, \{2\}, \emptyset, \dots, \emptyset)$. -/
def ex45SStar (j : Fin 10) : Finset (Fin 3) :=
  match j.val with
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}
  | _ => ∅

/-- Vanilla VCG-nearest minimum-revenue core point $(14, 14, 13, 0, \dots, 0)$. -/
def ex45VCGNear (j : Fin 10) : ℝ :=
  match j.val with
  | 0 => 14
  | 1 => 14
  | 2 => 13
  | _ => 0

/-- WT-nearest minimum-revenue core point $(11, 17, 15, 0, \dots, 0)$. -/
def ex45WTNear (j : Fin 10) : ℝ :=
  match j.val with
  | 0 => 11
  | 1 => 17
  | 2 => 15
  | _ => 0

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    ∑ j : Fin 10, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have huniv : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma ex45Bundle_ne_empty (k : Fin 10) : ex45Bundle k ≠ ∅ := by
  fin_cases k <;> decide

private lemma ex45Valuation_empty (j : Fin 10) : ex45Valuation j ∅ = 0 := by
  dsimp [ex45Valuation]
  rw [ite_eq_right]
  intro h
  exact absurd h.symm (ex45Bundle_ne_empty j)

private lemma ex45Valuation_bundle (j : Fin 10) : ex45Valuation j (ex45Bundle j) = ex45Val j := by
  simp [ex45Valuation]

private lemma ex45Valuation_ex45SStar (j : Fin 10) :
    ex45Valuation j (ex45SStar j) = if j.val < 3 then 20 else 0 := by
  by_cases hj : j.val < 3
  · have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by
      fin_cases j <;> simp at hj ⊢
    rcases hj' with rfl | rfl | rfl <;>
      simp [ex45SStar, ex45Valuation, ex45Bundle, ex45Val]
  · have hsb : ex45SStar j = ∅ := by
      fin_cases j <;> simp at hj <;> rfl
    rw [hsb, ex45Valuation_empty, ite_eq_right]
    exact fun h ↦ absurd h hj

private lemma ex45_h0B (j : Fin 10) : ∅ ∈ ex45B j := by
  fin_cases j <;> decide

private lemma ex45_hvNonneg : IsNonnegValuationMap ex45Valuation := by
  rw [isNonnegValuationMap_iff]
  intro j
  rw [isNonnegValuation_iff]
  refine ⟨ex45Valuation_empty j, fun S ↦ ?_⟩
  dsimp [ex45Valuation]
  split_ifs
  · fin_cases j <;> dsimp [ex45Val] <;> norm_num
  · exact le_rfl

private lemma ex45_hvTheta : ex45Valuation ∈ ex45Theta :=
  ⟨ex45_hvNonneg, fun S hS ↦ by simp [ex45Valuation, ex45Bundle, hS],
   by norm_num [ex45Valuation, ex45Bundle, ex45Val],
   fun S hS ↦ by simp [ex45Valuation, ex45Bundle, hS],
   by norm_num [ex45Valuation, ex45Bundle, ex45Val]⟩

private lemma ex45_welfareWithout_eq_sub (i : Fin 10) (v : Fin 10 → Finset (Fin 3) → ℝ)
    (S_star : Fin 10 → Finset (Fin 3)) :
    allocationWelfareWithout i v S_star = allocationWelfare v S_star - v i (S_star i) := by
  rw [allocationWelfareWithout_def, allocationWelfare_def,
    Finset.sum_erase_eq_sub (Finset.mem_univ i)]

private lemma ex45_welfare_le_of_itemWeights
    (w : Fin 10 → Finset (Fin 3) → ℝ) (α0 α1 α2 : ℝ)
    (h0 : 0 ≤ α0) (h1 : 0 ≤ α1) (h2 : 0 ≤ α2)
    (hw : ∀ j : Fin 10, ∀ S ∈ ex45B j,
      w j S ≤ (if 0 ∈ S then α0 else 0) + (if 1 ∈ S then α1 else 0) +
        (if 2 ∈ S then α2 else 0))
    {S : Fin 10 → Finset (Fin 3)} (hS : S ∈ feasibleAllocations ex45B) :
    allocationWelfare w S ≤ α0 + α1 + α2 := by
  rw [mem_feasibleAllocations_iff] at hS
  let α : Fin 3 → ℝ := fun m ↦ if m = 0 then α0 else if m = 1 then α1 else α2
  have hα : ∀ m : Fin 3, 0 ≤ α m := fun m ↦ by fin_cases m <;> assumption
  have hsum3 : ∀ T : Finset (Fin 3),
      ∑ m ∈ T, α m = (if 0 ∈ T then α0 else 0) + (if 1 ∈ T then α1 else 0) +
        (if 2 ∈ T then α2 else 0) := by
    intro T
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have hfilt : ∑ m ∈ T, α m = ∑ m ∈ (Finset.univ : Finset (Fin 3)).filter (· ∈ T), α m := by
      congr 1; ext m; simp
    rw [hfilt, Finset.sum_filter, huniv,
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_singleton]
    simp only [α, ↓reduceIte, Fin.reduceEq, add_assoc]
  rw [allocationWelfare_def]
  calc ∑ j : Fin 10, w j (S j)
      ≤ ∑ j : Fin 10, ∑ m ∈ S j, α m := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hsum3]; exact hw j (S j) (hS.mem_bids j)
    _ = ∑ m ∈ Finset.univ.biUnion S, α m := by
        rw [Finset.sum_biUnion]; exact fun i _ j _ hij ↦ hS.disjoint hij
    _ ≤ ∑ m : Fin 3, α m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ hα m
    _ = α0 + α1 + α2 := by
        rw [hsum3]; simp only [Finset.mem_univ, ↓reduceIte]

private lemma ex45_restrict_welfare_le (C : Finset (Fin 10)) (α0 α1 α2 : ℝ)
    (h0 : 0 ≤ α0) (h1 : 0 ≤ α1) (h2 : 0 ≤ α2)
    (hw : ∀ j ∈ C, ex45Val j ≤
      (if (0 : Fin 3) ∈ ex45Bundle j then α0 else 0) +
      (if (1 : Fin 3) ∈ ex45Bundle j then α1 else 0) +
      (if (2 : Fin 3) ∈ ex45Bundle j then α2 else 0)) :
    efficientWelfare ex45B (restrictValuations C ex45Valuation) ≤ α0 + α1 + α2 := by
  obtain ⟨S_c, hS_c⟩ := exists_isEfficientAllocation ex45_h0B (restrictValuations C ex45Valuation)
  rw [← hS_c.allocationWelfare_eq]
  refine ex45_welfare_le_of_itemWeights (restrictValuations C ex45Valuation) α0 α1 α2
    h0 h1 h2 (fun j T hT ↦ ?_) hS_c.mem_feasibleAllocations
  by_cases hjC : j ∈ C
  · rw [restrictValuations_of_mem hjC]
    simp only [ex45B, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · rw [ex45Valuation_empty]; simp only [Finset.notMem_empty, ↓reduceIte, add_zero, le_refl]
    · rw [ex45Valuation_bundle]; exact hw j hjC
  · rw [restrictValuations_of_notMem hjC]
    positivity

private lemma ex45_wel_star : allocationWelfare ex45Valuation ex45SStar = 60 := by
  rw [allocationWelfare_def, sum_fin10]
  simp only [ex45Valuation_ex45SStar]
  norm_num

private lemma ex45_winningBidders : winningBidders ex45SStar = {0, 1, 2} := by
  ext j
  simp only [mem_winningBidders_iff, Finset.mem_insert, Finset.mem_singleton]
  fin_cases j <;> decide

private lemma ex45_winnerRevenue (p : Fin 10 → ℝ) :
    winnerRevenue ex45SStar p = p 0 + p 1 + p 2 := by
  rw [winnerRevenue_def, ex45_winningBidders,
    Finset.sum_insert (by decide : (0 : Fin 10) ∉ ({1, 2} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (1 : Fin 10) ∉ ({2} : Finset (Fin 10))),
    Finset.sum_singleton]
  ring

private lemma ex45_efficient : IsEfficientAllocation ex45B ex45Valuation ex45SStar := by
  have hS_feas : ex45SStar ∈ feasibleAllocations ex45B := by
    rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
    refine ⟨fun j ↦ by fin_cases j <;> decide, fun {i j} hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | decide
  rw [isEfficientAllocation_iff]
  refine ⟨hS_feas, fun S hS ↦ ?_⟩
  rw [ex45_wel_star]
  refine (ex45_welfare_le_of_itemWeights ex45Valuation 20 20 20
    (by norm_num) (by norm_num) (by norm_num) (fun j T hT ↦ ?_) hS).trans (by norm_num)
  simp only [ex45B, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl
  · rw [ex45Valuation_empty]; simp only [Finset.notMem_empty, ↓reduceIte, add_zero, le_refl]
  · rw [ex45Valuation_bundle]; fin_cases j <;> norm_num [ex45Bundle, ex45Val]

private lemma ex45_zero_welfare_eq (k : Fin 10) (T : Fin 10 → Finset (Fin 3))
    (hT : T ∈ feasibleAllocations ex45B) (α0 α1 α2 : ℝ)
    (h0 : 0 ≤ α0) (h1 : 0 ≤ α1) (h2 : 0 ≤ α2)
    (hval : allocationWelfare (zeroBidderValuations k ex45Valuation) T = α0 + α1 + α2)
    (hbd : ∀ j : Fin 10, j ≠ k → ex45Val j ≤
      (if (0 : Fin 3) ∈ ex45Bundle j then α0 else 0) +
      (if (1 : Fin 3) ∈ ex45Bundle j then α1 else 0) +
      (if (2 : Fin 3) ∈ ex45Bundle j then α2 else 0)) :
    efficientWelfare ex45B (zeroBidderValuations k ex45Valuation) = α0 + α1 + α2 := by
  have hTeff : IsEfficientAllocation ex45B (zeroBidderValuations k ex45Valuation) T := by
    rw [isEfficientAllocation_iff]
    refine ⟨hT, fun S hS ↦ ?_⟩
    rw [hval]
    refine ex45_welfare_le_of_itemWeights (zeroBidderValuations k ex45Valuation) α0 α1 α2
      h0 h1 h2 (fun j B_j hBj ↦ ?_) hS
    simp only [ex45B, Finset.mem_insert, Finset.mem_singleton] at hBj
    by_cases hjk : j = k
    · subst hjk; rw [zeroBidderValuations_self]; simp only [Pi.zero_apply]; positivity
    · rcases hBj with rfl | rfl
      · rw [zeroBidderValuations_of_ne hjk, ex45Valuation_empty]; positivity
      · rw [zeroBidderValuations_of_ne hjk, ex45Valuation_bundle]; exact hbd j hjk
  rw [← hTeff.allocationWelfare_eq, hval]

private lemma ex45_hbd_of_bounds (k : Fin 10) (α0 α1 α2 : ℝ)
    (h0 : k = 0 ∨ 20 ≤ α0) (h1 : k = 1 ∨ 20 ≤ α1) (h2 : k = 2 ∨ 20 ≤ α2)
    (h01 : 28 ≤ α0 + α1) (h02 : 26 ≤ α0 + α2) (h12 : 23 ≤ α1 + α2)
    (h012 : 41 ≤ α0 + α1 + α2) (h6 : 10 ≤ α0) (h7 : 10 ≤ α1) (h8 : 10 ≤ α2) :
    ∀ j : Fin 10, j ≠ k → ex45Val j ≤
      (if (0 : Fin 3) ∈ ex45Bundle j then α0 else 0) +
      (if (1 : Fin 3) ∈ ex45Bundle j then α1 else 0) +
      (if (2 : Fin 3) ∈ ex45Bundle j then α2 else 0) := by
  intro j hjk
  fin_cases j <;>
    simp only [ex45Bundle, ex45Val, Fin.isValue, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_false, or_true, ↓reduceIte, add_zero, zero_add]
  · rcases h0 with rfl | h
    · exact absurd rfl hjk
    · exact h
  · rcases h1 with rfl | h
    · exact absurd rfl hjk
    · exact h
  · rcases h2 with rfl | h
    · exact absurd rfl hjk
    · exact h
  · exact h01
  · exact h02
  · exact h12
  · exact h6
  · exact h7
  · exact h8
  · exact h012

private lemma ex45_vcg :
    vcgPayment ex45B ex45Valuation ex45SStar 0 = 10 ∧
    vcgPayment ex45B ex45Valuation ex45SStar 1 = 10 ∧
    vcgPayment ex45B ex45Valuation ex45SStar 2 = 10 := by
  have hwel0 : efficientWelfare ex45B (zeroBidderValuations 0 ex45Valuation) = 50 := by
    let T0 : Fin 10 → Finset (Fin 3) := fun j ↦
      match j.val with | 1 => {1} | 2 => {2} | 6 => {0} | _ => ∅
    have hT0 : T0 ∈ feasibleAllocations ex45B := by
      rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
      refine ⟨fun j ↦ by fin_cases j <;> decide, fun {a b} hab ↦ ?_⟩
      fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide
    have hval0 : allocationWelfare (zeroBidderValuations 0 ex45Valuation) T0 = 10 + 20 + 20 := by
      rw [allocationWelfare_def, sum_fin10]
      simp only [zeroBidderValuations_def, Function.update_apply]
      dsimp [T0]
      simp only [ex45Valuation_empty]
      dsimp [ex45Valuation, ex45Bundle, ex45Val]; norm_num
    rw [ex45_zero_welfare_eq 0 T0 hT0 10 20 20 (by norm_num) (by norm_num) (by norm_num) hval0
      (ex45_hbd_of_bounds 0 10 20 20 (.inl rfl) (.inr (by norm_num)) (.inr (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))]
    norm_num
  have hwel1 : efficientWelfare ex45B (zeroBidderValuations 1 ex45Valuation) = 50 := by
    let T1 : Fin 10 → Finset (Fin 3) := fun j ↦
      match j.val with | 0 => {0} | 2 => {2} | 7 => {1} | _ => ∅
    have hT1 : T1 ∈ feasibleAllocations ex45B := by
      rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
      refine ⟨fun j ↦ by fin_cases j <;> decide, fun {a b} hab ↦ ?_⟩
      fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide
    have hval1 : allocationWelfare (zeroBidderValuations 1 ex45Valuation) T1 = 20 + 10 + 20 := by
      rw [allocationWelfare_def, sum_fin10]
      simp only [zeroBidderValuations_def, Function.update_apply]
      dsimp [T1]
      simp only [ex45Valuation_empty]
      dsimp [ex45Valuation, ex45Bundle, ex45Val]; norm_num
    rw [ex45_zero_welfare_eq 1 T1 hT1 20 10 20 (by norm_num) (by norm_num) (by norm_num) hval1
      (ex45_hbd_of_bounds 1 20 10 20 (.inr (by norm_num)) (.inl rfl) (.inr (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))]
    norm_num
  have hwel2 : efficientWelfare ex45B (zeroBidderValuations 2 ex45Valuation) = 50 := by
    let T2 : Fin 10 → Finset (Fin 3) := fun j ↦
      match j.val with | 0 => {0} | 1 => {1} | 8 => {2} | _ => ∅
    have hT2 : T2 ∈ feasibleAllocations ex45B := by
      rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
      refine ⟨fun j ↦ by fin_cases j <;> decide, fun {a b} hab ↦ ?_⟩
      fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide
    have hval2 : allocationWelfare (zeroBidderValuations 2 ex45Valuation) T2 = 20 + 20 + 10 := by
      rw [allocationWelfare_def, sum_fin10]
      simp only [zeroBidderValuations_def, Function.update_apply]
      dsimp [T2]
      simp only [ex45Valuation_empty]
      dsimp [ex45Valuation, ex45Bundle, ex45Val]; norm_num
    rw [ex45_zero_welfare_eq 2 T2 hT2 20 20 10 (by norm_num) (by norm_num) (by norm_num) hval2
      (ex45_hbd_of_bounds 2 20 20 10 (.inr (by norm_num)) (.inr (by norm_num)) (.inl rfl)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [vcgPayment_def, hwel0, ex45_welfareWithout_eq_sub, ex45_wel_star, ex45Valuation_ex45SStar]
    norm_num
  · rw [vcgPayment_def, hwel1, ex45_welfareWithout_eq_sub, ex45_wel_star, ex45Valuation_ex45SStar]
    norm_num
  · rw [vcgPayment_def, hwel2, ex45_welfareWithout_eq_sub, ex45_wel_star, ex45Valuation_ex45SStar]
    norm_num

private lemma ex45_wt_lb_pivot (k : Fin 10) (c α0 α1 α2 : ℝ)
    (h0 : 0 ≤ α0) (h1 : 0 ≤ α1) (h2 : 0 ≤ α2)
    (hSk : ex45SStar k = ex45Bundle k)
    (hv_min_mem : (fun S ↦ if S = ex45Bundle k then c else 0) ∈
      projectedTypeSpace ex45Theta ex45Valuation k)
    (hlb : ∀ w_k ∈ projectedTypeSpace ex45Theta ex45Valuation k, c ≤ w_k (ex45SStar k))
    (hsum_c : allocationWelfare
      (Function.update ex45Valuation k (fun S ↦ if S = ex45Bundle k then c else 0))
      ex45SStar = α0 + α1 + α2)
    (hbd_k : c ≤ (if (0 : Fin 3) ∈ ex45Bundle k then α0 else 0) +
      (if (1 : Fin 3) ∈ ex45Bundle k then α1 else 0) +
      (if (2 : Fin 3) ∈ ex45Bundle k then α2 else 0))
    (hbd_other : ∀ j : Fin 10, j ≠ k → ex45Val j ≤
      (if (0 : Fin 3) ∈ ex45Bundle j then α0 else 0) +
      (if (1 : Fin 3) ∈ ex45Bundle j then α1 else 0) +
      (if (2 : Fin 3) ∈ ex45Bundle j then α2 else 0)) :
    wtPivot ex45B ex45Theta ex45Valuation k = α0 + α1 + α2 := by
  let v_min : Finset (Fin 3) → ℝ := fun S ↦ if S = ex45Bundle k then c else 0
  have hwel_min :
      efficientWelfare ex45B (Function.update ex45Valuation k v_min) = α0 + α1 + α2 := by
    have hSmin : IsEfficientAllocation ex45B (Function.update ex45Valuation k v_min) ex45SStar := by
      rw [isEfficientAllocation_iff]
      refine ⟨ex45_efficient.mem_feasibleAllocations, fun S hS ↦ ?_⟩
      rw [hsum_c]
      refine ex45_welfare_le_of_itemWeights (Function.update ex45Valuation k v_min) α0 α1 α2
        h0 h1 h2 (fun j T hT ↦ ?_) hS
      simp only [ex45B, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl
      · by_cases hjk : j = k
        · subst hjk; rw [update_self]
          simp only [v_min, (ex45Bundle_ne_empty j).symm, ↓reduceIte]; positivity
        · rw [update_of_ne hjk, ex45Valuation_empty]; positivity
      · by_cases hjk : j = k
        · subst hjk; rw [update_self]; simp only [v_min, ↓reduceIte]; exact hbd_k
        · rw [update_of_ne hjk, ex45Valuation_bundle]; exact hbd_other j hjk
    rw [← hSmin.allocationWelfare_eq, hsum_c]
  rw [wtPivot_def]
  refine le_antisymm ?_ ?_
  · rw [← hwel_min]
    refine csInf_le ⟨0, ?_⟩ ⟨v_min, hv_min_mem, rfl⟩
    rintro _ ⟨w_k, hw_k, rfl⟩
    exact efficientWelfare_nonneg ex45_h0B (mem_projectedTypeSpace_iff.mp hw_k).1
  · refine le_csInf ⟨α0 + α1 + α2, v_min, hv_min_mem, hwel_min⟩ ?_
    rintro _ ⟨w_k, hw_k, rfl⟩
    have hge :
        α0 + α1 + α2 ≤ allocationWelfare (Function.update ex45Valuation k w_k) ex45SStar := by
      rw [allocationWelfare_def] at hsum_c ⊢
      have hterm : ∀ j : Fin 10,
          Function.update ex45Valuation k v_min j (ex45SStar j) ≤
            Function.update ex45Valuation k w_k j (ex45SStar j) := by
        intro j
        by_cases hjk : j = k
        · subst hjk; rw [update_self, update_self]
          have hv_eq : v_min (ex45SStar j) = c := by
            simp only [v_min, hSk, ↓reduceIte]
          rw [hv_eq]
          exact hlb w_k hw_k
        · rw [update_of_ne hjk, update_of_ne hjk]
      exact hsum_c.symm.le.trans (Finset.sum_le_sum fun j _ ↦ hterm j)
    exact hge.trans (allocationWelfare_le_efficientWelfare _ ex45_efficient.mem_feasibleAllocations)

private lemma ex45_wt :
    wtPayment ex45B ex45Theta ex45Valuation ex45SStar 0 = 10 ∧
    wtPayment ex45B ex45Theta ex45Valuation ex45SStar 1 = 17 ∧
    wtPayment ex45B ex45Theta ex45Valuation ex45SStar 2 = 15 := by
  have hwt0 : wtPayment ex45B ex45Theta ex45Valuation ex45SStar 0 = 10 := by
    have hproj : projectedTypeSpace ex45Theta ex45Valuation 0 =
        {w0 : Finset (Fin 3) → ℝ | IsNonnegValuation w0} := by
      ext w0
      simp only [mem_projectedTypeSpace_iff, ex45Theta, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ by simpa only [update_self] using isNonnegValuationMap_iff.mp h.1 0,
        fun hw0 ↦ ⟨isNonnegValuationMap_iff.mpr fun j ↦ ?_, ?_, ?_, ?_, ?_⟩⟩
      · by_cases hj : j = 0
        · subst hj; rw [update_self]; exact hw0
        · rw [update_of_ne hj]; exact isNonnegValuationMap_iff.mp ex45_hvNonneg j
      · intro S hS; rw [update_of_ne (by decide)]; exact ex45_hvTheta.2.1 S hS
      · rw [update_of_ne (by decide)]; exact ex45_hvTheta.2.2.1
      · intro S hS; rw [update_of_ne (by decide)]; exact ex45_hvTheta.2.2.2.1 S hS
      · rw [update_of_ne (by decide)]; exact ex45_hvTheta.2.2.2.2
    have hne0 : (projectedTypeSpace ex45Theta ex45Valuation 0).Nonempty :=
      ⟨ex45Valuation 0, self_mem_projectedTypeSpace ex45_hvTheta 0⟩
    have hnonneg0 : ∀ w0 ∈ projectedTypeSpace ex45Theta ex45Valuation 0,
        ∀ S ∈ ex45B 0, 0 ≤ w0 S := by
      intro w0 hw0 S _
      have hw0' : IsNonnegValuation w0 := by simpa [hproj] using hw0
      exact hw0'.nonneg S
    have hzero0 : (0 : Finset (Fin 3) → ℝ) ∈ projectedTypeSpace ex45Theta ex45Valuation 0 := by
      rw [hproj]; exact isNonnegValuation_zero
    have hle0 : wtPayment ex45B ex45Theta ex45Valuation ex45SStar 0 ≤
        vcgPayment ex45B ex45Valuation ex45SStar 0 := by
      rw [wtPayment_def, vcgPayment_def]
      refine sub_le_sub_right ?_ _
      simpa only [zeroBidderValuations_def] using
        wtPivot_le_of_mem_projectedTypeSpace (bddBelow_wtPivot_image_of_nonneg ex45_h0B hnonneg0)
          hzero0
    rw [← ex45_vcg.1]
    exact le_antisymm hle0 (vcgPayment_le_wtPayment ex45_h0B ex45SStar hne0 hnonneg0)
  have hwt1 : wtPayment ex45B ex45Theta ex45Valuation ex45SStar 1 = 17 := by
    have hv1_min : (fun S ↦ if S = ex45Bundle 1 then (17 : ℝ) else 0) ∈
        projectedTypeSpace ex45Theta ex45Valuation 1 := by
      rw [mem_projectedTypeSpace_iff]
      refine ⟨isNonnegValuationMap_iff.mpr fun j ↦ ?_, fun S hS ↦ ?_, ?_, fun S hS ↦ ?_, ?_⟩
      · by_cases hj : j = 1
        · subst hj; rw [update_self, isNonnegValuation_iff]
          exact ⟨by simp [ex45Bundle], fun S ↦ by split_ifs <;> norm_num⟩
        · rw [update_of_ne hj]; exact isNonnegValuationMap_iff.mp ex45_hvNonneg j
      · rw [update_self, ite_eq_right]; exact fun h ↦ absurd h hS
      · rw [update_self]; simp [ex45Bundle]
      · rw [update_of_ne (by decide)]; exact ex45_hvTheta.2.2.2.1 S hS
      · rw [update_of_ne (by decide)]; exact ex45_hvTheta.2.2.2.2
    have hsum1 : allocationWelfare
        (Function.update ex45Valuation 1 fun S ↦ if S = ex45Bundle 1 then (17 : ℝ) else 0)
        ex45SStar = 20 + 17 + 20 := by
      rw [allocationWelfare_def, sum_fin10]
      simp only [Function.update_apply]
      dsimp [ex45SStar]
      simp only [ex45Valuation_empty]
      dsimp [ex45Valuation, ex45Bundle, ex45Val]; norm_num
    have hpiv1 : wtPivot ex45B ex45Theta ex45Valuation 1 = 20 + 17 + 20 :=
      ex45_wt_lb_pivot 1 17 20 17 20 (by norm_num) (by norm_num) (by norm_num) rfl hv1_min
        (fun _ hw ↦ by
          dsimp [ex45SStar]
          simpa only [update_self] using (mem_projectedTypeSpace_iff.mp hw).2.2.1)
        hsum1 (by simp [ex45Bundle])
        (ex45_hbd_of_bounds 1 20 17 20 (.inr (by norm_num)) (.inl rfl) (.inr (by norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num))
    rw [wtPayment_def, hpiv1, ex45_welfareWithout_eq_sub, ex45_wel_star, ex45Valuation_ex45SStar]
    norm_num
  have hwt2 : wtPayment ex45B ex45Theta ex45Valuation ex45SStar 2 = 15 := by
    have hv2_min : (fun S ↦ if S = ex45Bundle 2 then (15 : ℝ) else 0) ∈
        projectedTypeSpace ex45Theta ex45Valuation 2 := by
      rw [mem_projectedTypeSpace_iff]
      refine ⟨isNonnegValuationMap_iff.mpr fun j ↦ ?_, fun S hS ↦ ?_, ?_, fun S hS ↦ ?_, ?_⟩
      · by_cases hj : j = 2
        · subst hj; rw [update_self, isNonnegValuation_iff]
          exact ⟨by simp [ex45Bundle], fun S ↦ by split_ifs <;> norm_num⟩
        · rw [update_of_ne hj]; exact isNonnegValuationMap_iff.mp ex45_hvNonneg j
      · rw [update_of_ne (by decide)]; exact ex45_hvTheta.2.1 S hS
      · rw [update_of_ne (by decide)]; exact ex45_hvTheta.2.2.1
      · rw [update_self, ite_eq_right]; exact fun h ↦ absurd h hS
      · rw [update_self]; simp [ex45Bundle]
    have hsum2 : allocationWelfare
        (Function.update ex45Valuation 2 fun S ↦ if S = ex45Bundle 2 then (15 : ℝ) else 0)
        ex45SStar = 20 + 20 + 15 := by
      rw [allocationWelfare_def, sum_fin10]
      simp only [Function.update_apply]
      dsimp [ex45SStar]
      simp only [ex45Valuation_empty]
      dsimp [ex45Valuation, ex45Bundle, ex45Val]; norm_num
    have hpiv2 : wtPivot ex45B ex45Theta ex45Valuation 2 = 20 + 20 + 15 :=
      ex45_wt_lb_pivot 2 15 20 20 15 (by norm_num) (by norm_num) (by norm_num) rfl hv2_min
        (fun _ hw ↦ by
          dsimp [ex45SStar]
          simpa only [update_self] using (mem_projectedTypeSpace_iff.mp hw).2.2.2.2)
        hsum2 (by simp [ex45Bundle])
        (ex45_hbd_of_bounds 2 20 20 15 (.inr (by norm_num)) (.inr (by norm_num)) (.inl rfl)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num))
    rw [wtPayment_def, hpiv2, ex45_welfareWithout_eq_sub, ex45_wel_star, ex45Valuation_ex45SStar]
    norm_num
  exact ⟨hwt0, hwt1, hwt2⟩

private lemma ex45_coalition_lb (C : Finset (Fin 10)) (T : Fin 10 → Finset (Fin 3))
    {p : Fin 10 → ℝ} (hp : p ∈ corePolytope ex45B ex45Valuation ex45SStar)
    (hT : T ∈ feasibleAllocations ex45B) :
    allocationWelfare (restrictValuations C ex45Valuation) T -
        coalitionWelfare C ex45Valuation ex45SStar ≤
      ∑ i ∈ winningBidders ex45SStar \ C, p i := by
  have hc := (mem_corePolytope_iff.mp hp).1 C
  have hle := allocationWelfare_le_efficientWelfare (restrictValuations C ex45Valuation) hT
  linarith

private lemma ex45_core_iff (p : Fin 10 → ℝ) :
    p ∈ corePolytope ex45B ex45Valuation ex45SStar ↔
      10 ≤ p 0 ∧ p 0 ≤ 20 ∧ 10 ≤ p 1 ∧ p 1 ≤ 20 ∧ 10 ≤ p 2 ∧ p 2 ≤ 20 ∧
      28 ≤ p 0 + p 1 ∧ 26 ≤ p 0 + p 2 ∧ 23 ≤ p 1 + p 2 ∧ 41 ≤ p 0 + p 1 + p 2 := by
  refine ⟨fun hp ↦ ?_, fun ⟨hp0l, hp0u, hp1l, hp1u, hp2l, hp2u, h01, h02, h12, h012⟩ ↦ ?_⟩
  · have h0l := vcgPayment_le_of_mem_corePolytope hp (i := 0) (by rw [ex45_winningBidders]; decide)
    have h1l := vcgPayment_le_of_mem_corePolytope hp (i := 1) (by rw [ex45_winningBidders]; decide)
    have h2l := vcgPayment_le_of_mem_corePolytope hp (i := 2) (by rw [ex45_winningBidders]; decide)
    have h0u := le_valuation_of_mem_corePolytope hp (i := 0) (by rw [ex45_winningBidders]; decide)
    have h1u := le_valuation_of_mem_corePolytope hp (i := 1) (by rw [ex45_winningBidders]; decide)
    have h2u := le_valuation_of_mem_corePolytope hp (i := 2) (by rw [ex45_winningBidders]; decide)
    rw [ex45_vcg.1] at h0l; rw [ex45_vcg.2.1] at h1l; rw [ex45_vcg.2.2] at h2l
    norm_num [ex45Valuation, ex45SStar, ex45Bundle, ex45Val] at h0u h1u h2u
    have hc01 := ex45_coalition_lb {2, 3}
        (fun j ↦ match j.val with | 2 => {2} | 3 => {0, 1} | _ => ∅)
      hp (by rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
             refine ⟨fun j ↦ by fin_cases j <;> decide, fun {a b} hab ↦ ?_⟩
             fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide)
    have hc02 := ex45_coalition_lb {1, 4}
        (fun j ↦ match j.val with | 1 => {1} | 4 => {0, 2} | _ => ∅)
      hp (by rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
             refine ⟨fun j ↦ by fin_cases j <;> decide, fun {a b} hab ↦ ?_⟩
             fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide)
    have hc12 := ex45_coalition_lb {0, 5}
        (fun j ↦ match j.val with | 0 => {0} | 5 => {1, 2} | _ => ∅)
      hp (by rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
             refine ⟨fun j ↦ by fin_cases j <;> decide, fun {a b} hab ↦ ?_⟩
             fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide)
    have hc012 := ex45_coalition_lb {9} (fun j ↦ match j.val with | 9 => {0, 1, 2} | _ => ∅)
      hp (by rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
             refine ⟨fun j ↦ by fin_cases j <;> decide, fun {a b} hab ↦ ?_⟩
             fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide)
    simp only [allocationWelfare_def, coalitionWelfare_def, sum_fin10, restrictValuations_apply,
      ex45_winningBidders] at hc01 hc02 hc12 hc012
    have hdiff01 : ({0, 1, 2} : Finset (Fin 10)) \ {2, 3} = {0, 1} := by decide
    have hdiff02 : ({0, 1, 2} : Finset (Fin 10)) \ {1, 4} = {0, 2} := by decide
    have hdiff12 : ({0, 1, 2} : Finset (Fin 10)) \ {0, 5} = {1, 2} := by decide
    have hdiff012 : ({0, 1, 2} : Finset (Fin 10)) \ {9} = {0, 1, 2} := by decide
    rw [hdiff01, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at hc01
    rw [hdiff02, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at hc02
    rw [hdiff12, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at hc12
    rw [hdiff012, Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hc012
    dsimp [ex45SStar] at hc01 hc02 hc12 hc012
    simp only [ex45Valuation_empty] at hc01 hc02 hc12 hc012
    simp only [ex45Valuation, ex45Bundle, ex45Val] at hc01 hc02 hc12 hc012
    norm_num at hc01 hc02 hc12 hc012
    refine ⟨h0l, h0u, h1l, h1u, h2l, h2u, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [mem_corePolytope_iff]
    refine ⟨fun C ↦ ?_, fun i hi ↦ ?_⟩
    · have hcw_ge : (if (0 : Fin 10) ∈ C then (20 : ℝ) else 0) +
          (if (1 : Fin 10) ∈ C then 20 else 0) + (if (2 : Fin 10) ∈ C then 20 else 0) ≤
          coalitionWelfare C ex45Valuation ex45SStar := by
        rw [coalitionWelfare_def]
        have hsub : ({0, 1, 2} : Finset (Fin 10)).filter (· ∈ C) ⊆ C :=
          fun x hx ↦ (Finset.mem_filter.mp hx).2
        calc (if (0 : Fin 10) ∈ C then (20 : ℝ) else 0) +
              (if (1 : Fin 10) ∈ C then 20 else 0) + (if (2 : Fin 10) ∈ C then 20 else 0)
            = ∑ j ∈ ({0, 1, 2} : Finset (Fin 10)).filter (· ∈ C),
                ex45Valuation j (ex45SStar j) := by
              rw [Finset.sum_filter,
                Finset.sum_insert (by decide : (0 : Fin 10) ∉ ({1, 2} : Finset (Fin 10))),
                Finset.sum_insert (by decide : (1 : Fin 10) ∉ ({2} : Finset (Fin 10))),
                Finset.sum_singleton,
                ex45Valuation_ex45SStar, ex45Valuation_ex45SStar, ex45Valuation_ex45SStar]
              norm_num; ring
          _ ≤ ∑ j ∈ C, ex45Valuation j (ex45SStar j) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
                (isNonnegValuationMap_iff.mp ex45_hvNonneg j).nonneg (ex45SStar j)
      have hsum_rhs : ∑ i ∈ winningBidders ex45SStar \ C, p i =
          (if (0 : Fin 10) ∉ C then p 0 else 0) + (if (1 : Fin 10) ∉ C then p 1 else 0) +
          (if (2 : Fin 10) ∉ C then p 2 else 0) := by
        have hdiff : ({0, 1, 2} : Finset (Fin 10)) \ C =
            ({0, 1, 2} : Finset (Fin 10)).filter (· ∉ C) := by ext x; simp
        rw [ex45_winningBidders, hdiff, Finset.sum_filter,
          Finset.sum_insert (by decide : (0 : Fin 10) ∉ ({1, 2} : Finset (Fin 10))),
          Finset.sum_insert (by decide : (1 : Fin 10) ∉ ({2} : Finset (Fin 10))),
          Finset.sum_singleton]
        ring
      rw [hsum_rhs]
      by_cases h0C : (0 : Fin 10) ∈ C <;> by_cases h1C : (1 : Fin 10) ∈ C <;>
        by_cases h2C : (2 : Fin 10) ∈ C
      · simp only [h0C, h1C, h2C, ↓reduceIte, not_true_eq_false] at hcw_ge ⊢
        have hw := ex45_restrict_welfare_le C 20 20 20 (by norm_num) (by norm_num) (by norm_num)
          (fun j _ ↦ by fin_cases j <;> norm_num [ex45Bundle, ex45Val])
        linarith
      · simp only [h0C, h1C, h2C, ↓reduceIte, not_true_eq_false, not_false_eq_true] at hcw_ge ⊢
        have hw := ex45_restrict_welfare_le C 20 20 10 (by norm_num) (by norm_num) (by norm_num)
          (fun j hjC ↦ by
            fin_cases j <;> first | exact False.elim (h2C hjC) | norm_num [ex45Bundle, ex45Val])
        linarith
      · simp only [h0C, h1C, h2C, ↓reduceIte, not_true_eq_false, not_false_eq_true] at hcw_ge ⊢
        have hw := ex45_restrict_welfare_le C 20 10 20 (by norm_num) (by norm_num) (by norm_num)
          (fun j hjC ↦ by
            fin_cases j <;> first | exact False.elim (h1C hjC) | norm_num [ex45Bundle, ex45Val])
        linarith
      · simp only [h0C, h1C, h2C, ↓reduceIte, not_true_eq_false, not_false_eq_true] at hcw_ge ⊢
        have hw := ex45_restrict_welfare_le C 20 11.5 11.5 (by norm_num) (by norm_num) (by norm_num)
          (fun j hjC ↦ by fin_cases j <;> first
            | exact False.elim (h1C hjC) | exact False.elim (h2C hjC)
            | norm_num [ex45Bundle, ex45Val])
        linarith
      · simp only [h0C, h1C, h2C, ↓reduceIte, not_true_eq_false, not_false_eq_true] at hcw_ge ⊢
        have hw := ex45_restrict_welfare_le C 10 20 20 (by norm_num) (by norm_num) (by norm_num)
          (fun j hjC ↦ by
            fin_cases j <;> first | exact False.elim (h0C hjC) | norm_num [ex45Bundle, ex45Val])
        linarith
      · simp only [h0C, h1C, h2C, ↓reduceIte, not_true_eq_false, not_false_eq_true] at hcw_ge ⊢
        have hw := ex45_restrict_welfare_le C 13 20 13 (by norm_num) (by norm_num) (by norm_num)
          (fun j hjC ↦ by fin_cases j <;> first
            | exact False.elim (h0C hjC) | exact False.elim (h2C hjC)
            | norm_num [ex45Bundle, ex45Val])
        linarith
      · simp only [h0C, h1C, h2C, ↓reduceIte, not_true_eq_false, not_false_eq_true] at hcw_ge ⊢
        have hw := ex45_restrict_welfare_le C 14 14 20 (by norm_num) (by norm_num) (by norm_num)
          (fun j hjC ↦ by fin_cases j <;> first
            | exact False.elim (h0C hjC) | exact False.elim (h1C hjC)
            | norm_num [ex45Bundle, ex45Val])
        linarith
      · simp only [h0C, h1C, h2C, ↓reduceIte, not_false_eq_true] at hcw_ge ⊢
        have hw := ex45_restrict_welfare_le C 14 14 13 (by norm_num) (by norm_num) (by norm_num)
          (fun j hjC ↦ by fin_cases j <;> first
            | exact False.elim (h0C hjC) | exact False.elim (h1C hjC)
            | exact False.elim (h2C hjC) | norm_num [ex45Bundle, ex45Val])
        linarith
    · rw [ex45_winningBidders] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;>
        norm_num [ex45Valuation, ex45SStar, ex45Bundle, ex45Val] <;> linarith

private lemma ex45_vcg_near :
    ex45VCGNear ∈ minRevenueCore ex45B ex45Valuation ex45SStar ∧
    ∀ p ∈ minRevenueCore ex45B ex45Valuation ex45SStar,
      ∑ i ∈ winningBidders ex45SStar,
          (ex45VCGNear i - vcgPayment ex45B ex45Valuation ex45SStar i) ^ 2 ≤
        ∑ i ∈ winningBidders ex45SStar,
          (p i - vcgPayment ex45B ex45Valuation ex45SStar i) ^ 2 := by
  have hmem : ex45VCGNear ∈ minRevenueCore ex45B ex45Valuation ex45SStar := by
    rw [mem_minRevenueCore_iff]
    refine ⟨(ex45_core_iff ex45VCGNear).mpr (by norm_num [ex45VCGNear]), fun q hq ↦ ?_⟩
    have hq_ineq := (ex45_core_iff q).mp hq
    rw [ex45_winnerRevenue, ex45_winnerRevenue]
    norm_num [ex45VCGNear]
    linarith
  refine ⟨hmem, fun p hp ↦ ?_⟩
  rw [mem_minRevenueCore_iff] at hp
  have hp_ineq := (ex45_core_iff p).mp hp.1
  have hp_rev : winnerRevenue ex45SStar p ≤ winnerRevenue ex45SStar ex45VCGNear :=
    hp.2 ex45VCGNear (mem_minRevenueCore_iff.mp hmem).1
  rw [ex45_winnerRevenue, ex45_winnerRevenue] at hp_rev
  simp_rw [ex45_winningBidders,
    Finset.sum_insert (by decide : (0 : Fin 10) ∉ ({1, 2} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (1 : Fin 10) ∉ ({2} : Finset (Fin 10))),
    Finset.sum_singleton, ex45_vcg.1, ex45_vcg.2.1, ex45_vcg.2.2]
  norm_num [ex45VCGNear] at hp_rev ⊢
  have h28 : 28 ≤ p 0 + p 1 := hp_ineq.2.2.2.2.2.2.1
  have h41 : 41 ≤ p 0 + p 1 + p 2 := hp_ineq.2.2.2.2.2.2.2.2.2
  nlinarith [sq_nonneg (p 0 - 14), sq_nonneg (p 1 - 14), sq_nonneg (p 2 - 13), h28, h41]

private lemma ex45_wt_near :
    ex45WTNear ∈ minRevenueCoreAbove ex45B ex45Valuation ex45SStar
      (wtPayment ex45B ex45Theta ex45Valuation ex45SStar) ∧
    ∀ p ∈ minRevenueCoreAbove ex45B ex45Valuation ex45SStar
      (wtPayment ex45B ex45Theta ex45Valuation ex45SStar),
      ∑ i ∈ winningBidders ex45SStar,
          (ex45WTNear i - wtPayment ex45B ex45Theta ex45Valuation ex45SStar i) ^ 2 ≤
        ∑ i ∈ winningBidders ex45SStar,
          (p i - wtPayment ex45B ex45Theta ex45Valuation ex45SStar i) ^ 2 := by
  have hmem : ex45WTNear ∈ minRevenueCoreAbove ex45B ex45Valuation ex45SStar
      (wtPayment ex45B ex45Theta ex45Valuation ex45SStar) := by
    rw [minRevenueCoreAbove_def, mem_minRevenueAbove_iff, mem_irRegionAbove_iff]
    refine ⟨⟨(ex45_core_iff ex45WTNear).mpr (by norm_num [ex45WTNear]), fun i hi ↦ ?_⟩,
      fun q hq ↦ ?_⟩
    · rw [ex45_winningBidders] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · rw [ex45_wt.1]; norm_num [ex45WTNear, ex45Valuation, ex45SStar, ex45Bundle, ex45Val]
      · rw [ex45_wt.2.1]; norm_num [ex45WTNear, ex45Valuation, ex45SStar, ex45Bundle, ex45Val]
      · rw [ex45_wt.2.2]; norm_num [ex45WTNear, ex45Valuation, ex45SStar, ex45Bundle, ex45Val]
    · have hq_ir := mem_irRegionAbove_iff.mp hq
      have hq_ineq := (ex45_core_iff q).mp hq_ir.1
      have hq1 := (hq_ir.2 1 (by rw [ex45_winningBidders]; decide)).1
      have hq2 := (hq_ir.2 2 (by rw [ex45_winningBidders]; decide)).1
      rw [ex45_wt.2.1] at hq1; rw [ex45_wt.2.2] at hq2
      rw [ex45_winnerRevenue, ex45_winnerRevenue]
      norm_num [ex45WTNear]; linarith
  refine ⟨hmem, fun p hp ↦ ?_⟩
  rw [minRevenueCoreAbove_def, mem_minRevenueAbove_iff] at hp
  have hp_ir := mem_irRegionAbove_iff.mp hp.1
  have hp_ineq := (ex45_core_iff p).mp hp_ir.1
  have hp1 := (hp_ir.2 1 (by rw [ex45_winningBidders]; decide)).1
  have hp2 := (hp_ir.2 2 (by rw [ex45_winningBidders]; decide)).1
  have hmem' := hmem
  rw [minRevenueCoreAbove_def, mem_minRevenueAbove_iff] at hmem'
  have hp_rev : winnerRevenue ex45SStar p ≤ winnerRevenue ex45SStar ex45WTNear :=
    hp.2 ex45WTNear hmem'.1
  rw [ex45_winnerRevenue, ex45_winnerRevenue] at hp_rev
  simp_rw [ex45_winningBidders,
    Finset.sum_insert (by decide : (0 : Fin 10) ∉ ({1, 2} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (1 : Fin 10) ∉ ({2} : Finset (Fin 10))),
    Finset.sum_singleton]
  rw [ex45_wt.2.1] at hp1; rw [ex45_wt.2.2] at hp2
  simp_rw [ex45_wt.1, ex45_wt.2.1, ex45_wt.2.2]
  norm_num [ex45WTNear] at hp_rev ⊢
  have h28 : 28 ≤ p 0 + p 1 := hp_ineq.2.2.2.2.2.2.1
  have h26 : 26 ≤ p 0 + p 2 := hp_ineq.2.2.2.2.2.2.2.1
  have hp2_eq : p 2 = 15 := by linarith
  have hp0_eq : p 0 = 11 := by linarith
  have hp1_eq : p 1 = 17 := by linarith
  rw [hp0_eq, hp1_eq, hp2_eq]
  norm_num

/-- Complete core, VCG, WT, VCG-nearest, and WT-nearest characterization for the 3-item (`Fin 3`),
10-bidder (`Fin 10`) single-minded combinatorial auction (`arxiv.tex`, Example 4.5 & Figure 1):
1. Bidders $0, 1, 2$ win $\{0\}, \{1\}, \{2\}$ with efficient welfare $60$, VCG prices
   $\vec{p}^{\mathrm{VCG}} = (10, 10, 10)$, and WT prices $\vec{p}^{\mathrm{WT}} = (10, 17, 15)$;
2. The core polytope on $(p_0, p_1, p_2)$ is $\{p_0, p_1, p_2 \in [10, 20],\; p_0 + p_1 \ge 28,\;
   p_0 + p_2 \ge 26,\; p_1 + p_2 \ge 23,\; p_0 + p_1 + p_2 \ge 41\}$;
3. The vanilla VCG-nearest point $(14, 14, 13)$ lies in $\mathsf{MRC}(\vec{p}^{\mathrm{VCG}})$
   with revenue $41$ and uniquely minimizes $\sum_{i < 3} (p_i - 10)^2$ on
   $\mathsf{MRC}(\vec{p}^{\mathrm{VCG}})$;
4. The WT-nearest point $(11, 17, 15)$ lies in $\mathsf{MRC}(\vec{p}^{\mathrm{WT}})$
   with revenue $43 > 41$ and uniquely minimizes $\sum_{i < 3} (p_i - p_i^{\mathrm{WT}})^2$ on
   $\mathsf{MRC}(\vec{p}^{\mathrm{WT}})$. -/
theorem exampleCore_4_5 :
    IsEfficientAllocation ex45B ex45Valuation ex45SStar ∧
    (vcgPayment ex45B ex45Valuation ex45SStar 0 = 10 ∧
      vcgPayment ex45B ex45Valuation ex45SStar 1 = 10 ∧
      vcgPayment ex45B ex45Valuation ex45SStar 2 = 10) ∧
    (wtPayment ex45B ex45Theta ex45Valuation ex45SStar 0 = 10 ∧
      wtPayment ex45B ex45Theta ex45Valuation ex45SStar 1 = 17 ∧
      wtPayment ex45B ex45Theta ex45Valuation ex45SStar 2 = 15) ∧
    (∀ p : Fin 10 → ℝ, p ∈ corePolytope ex45B ex45Valuation ex45SStar ↔
      10 ≤ p 0 ∧ p 0 ≤ 20 ∧ 10 ≤ p 1 ∧ p 1 ≤ 20 ∧ 10 ≤ p 2 ∧ p 2 ≤ 20 ∧
      28 ≤ p 0 + p 1 ∧ 26 ≤ p 0 + p 2 ∧ 23 ≤ p 1 + p 2 ∧ 41 ≤ p 0 + p 1 + p 2) ∧
    ex45VCGNear ∈ minRevenueCore ex45B ex45Valuation ex45SStar ∧
    (∀ p ∈ minRevenueCore ex45B ex45Valuation ex45SStar,
      ∑ i ∈ winningBidders ex45SStar,
          (ex45VCGNear i - vcgPayment ex45B ex45Valuation ex45SStar i) ^ 2 ≤
        ∑ i ∈ winningBidders ex45SStar,
          (p i - vcgPayment ex45B ex45Valuation ex45SStar i) ^ 2) ∧
    ex45WTNear ∈ minRevenueCoreAbove ex45B ex45Valuation ex45SStar
        (wtPayment ex45B ex45Theta ex45Valuation ex45SStar) ∧
    (∀ p ∈ minRevenueCoreAbove ex45B ex45Valuation ex45SStar
        (wtPayment ex45B ex45Theta ex45Valuation ex45SStar),
      ∑ i ∈ winningBidders ex45SStar,
          (ex45WTNear i - wtPayment ex45B ex45Theta ex45Valuation ex45SStar i) ^ 2 ≤
        ∑ i ∈ winningBidders ex45SStar,
          (p i - wtPayment ex45B ex45Theta ex45Valuation ex45SStar i) ^ 2) ∧
    winnerRevenue ex45SStar ex45VCGNear = 41 ∧
    winnerRevenue ex45SStar ex45WTNear = 43 :=
  ⟨ex45_efficient, ex45_vcg, ex45_wt, ex45_core_iff,
    ex45_vcg_near.1, ex45_vcg_near.2, ex45_wt_near.1, ex45_wt_near.2,
    by rw [ex45_winnerRevenue]; norm_num [ex45VCGNear],
    by rw [ex45_winnerRevenue]; norm_num [ex45WTNear]⟩

/-- Unconditional impossibility of incentive-compatible core selection on the 3-item, 10-bidder
auction (`ex45Theta` is convex and $\vec{p}^{\mathrm{WT}} = (10, 17, 15) \notin
\mathsf{Core}(\vec{v})$ since $10 + 17 < 28$). -/
theorem ex45_no_ic_core_selecting_auction :
    ¬ ∃ (S_rule : (Fin 10 → Finset (Fin 3) → ℝ) → Fin 10 → Finset (Fin 3))
        (p_rule : (Fin 10 → Finset (Fin 3) → ℝ) → Fin 10 → ℝ),
      (∀ w ∈ ex45Theta, IsEfficientAllocation ex45B w (S_rule w)) ∧
      S_rule ex45Valuation = ex45SStar ∧
      IsIncentiveCompatibleOn ex45Theta S_rule p_rule ∧
      IsIndividuallyRationalOn ex45Theta S_rule p_rule ∧
      p_rule ex45Valuation ∈ corePolytope ex45B ex45Valuation ex45SStar := by
  have hConvex : Convex ℝ ex45Theta := by
    rintro x ⟨hx1, hx2, hx3, hx4, hx5⟩ y ⟨hy1, hy2, hy3, hy4, hy5⟩ a b ha hb hab
    refine ⟨isNonnegValuationMap_iff.mpr fun j ↦ isNonnegValuation_iff.mpr ⟨?_, fun S ↦ ?_⟩,
      fun S hS ↦ ?_, ?_, fun S hS ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        (isNonnegValuationMap_iff.mp hx1 j).empty,
        (isNonnegValuationMap_iff.mp hy1 j).empty, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha ((isNonnegValuationMap_iff.mp hx1 j).nonneg S))
        (mul_nonneg hb ((isNonnegValuationMap_iff.mp hy1 j).nonneg S))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx2 S hS, hy2 S hS, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb,
        show (a + b) * 17 = 17 by rw [hab, one_mul]]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx4 S hS, hy4 S hS, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hx5 ha, mul_le_mul_of_nonneg_left hy5 hb,
        show (a + b) * 15 = 15 by rw [hab, one_mul]]
  have hbdd : ∀ i ∈ winningBidders ex45SStar,
      BddBelow ((fun v_tilde ↦ efficientWelfare ex45B (Function.update ex45Valuation i v_tilde)) ''
        projectedTypeSpace ex45Theta ex45Valuation i) := fun i _ ↦
    bddBelow_wtPivot_image_of_nonneg ex45_h0B fun v_tilde hv_tilde S _ ↦ by
      simpa only [update_self] using
        (isNonnegValuationMap_iff.mp (mem_projectedTypeSpace_iff.mp hv_tilde).1 i).nonneg S
  have hnot_core : wtPayment ex45B ex45Theta ex45Valuation ex45SStar ∉
      corePolytope ex45B ex45Valuation ex45SStar := by
    rw [ex45_core_iff, ex45_wt.1, ex45_wt.2.1, ex45_wt.2.2]
    norm_num
  exact not_exists_isIncentiveCompatibleOn_mem_corePolytope hConvex ex45_hvTheta ex45_efficient
    hbdd hnot_core

/-- Efficient allocation rule on `ex45B` selecting `ex45SStar` at `ex45Valuation`. -/
noncomputable def ex45AllocationRule (w : Fin 10 → Finset (Fin 3) → ℝ) :
    Fin 10 → Finset (Fin 3) :=
  let _ := Classical.propDecidable (w = ex45Valuation)
  if w = ex45Valuation then ex45SStar
  else (exists_isEfficientAllocation ex45_h0B w).choose

private lemma ex45AllocationRule_isEfficient (w : Fin 10 → Finset (Fin 3) → ℝ) :
    IsEfficientAllocation ex45B w (ex45AllocationRule w) := by
  dsimp [ex45AllocationRule]
  split_ifs with hw
  · subst hw; exact ex45_efficient
  · exact (exists_isEfficientAllocation ex45_h0B w).choose_spec

private lemma ex45AllocationRule_self : ex45AllocationRule ex45Valuation = ex45SStar := by
  dsimp [ex45AllocationRule]; simp only [↓reduceIte]

private lemma ex45AllocationRule_vcg_le_wt :
    ∀ i ∈ winningBidders (ex45AllocationRule ex45Valuation),
      vcgPayment ex45B ex45Valuation (ex45AllocationRule ex45Valuation) i ≤
        wtPayment ex45B ex45Theta ex45Valuation (ex45AllocationRule ex45Valuation) i := by
  rw [ex45AllocationRule_self, ex45_winningBidders]
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · rw [ex45_vcg.1, ex45_wt.1]
  · rw [ex45_vcg.2.1, ex45_wt.2.1]; norm_num
  · rw [ex45_vcg.2.2, ex45_wt.2.2]; norm_num

/-- Unconditional Pareto efficiency (`Multiobjective.IsEfficient`) of the WT-nearest core point
`ex45WTNear` for winner deviation gains over all `coreSelectingPaymentRules` on the 3-item,
10-bidder auction. -/
theorem ex45_wtNear_paretoOptimal :
    let W := winningBidders (ex45AllocationRule ex45Valuation)
    Multiobjective.IsEfficient
      (coreSelectingPaymentRules ex45B ex45Theta ex45AllocationRule ex45Valuation)
      (fun p_rule (i : W) ↦
        deviationGainOn (nonnegValuationSet (Fin 3)) ex45AllocationRule p_rule ex45Valuation i.1)
      (wtBackedPaymentRule ex45B ex45Theta ex45AllocationRule ex45Valuation ex45WTNear) :=
  minRevenueCoreAbove_paretoOptimal ex45_h0B ex45AllocationRule_isEfficient ex45_hvNonneg
    ex45AllocationRule_vcg_le_wt (ex45AllocationRule_self.symm ▸ ex45_wt_near.1)

/-- Direct non-domination instantiation of Corollary 4.4 against every global non-negative
core-selecting payment rule (`IsGlobalCoreSelectingRule`) on Example 4.5. -/
theorem ex45_wtNear_paretoOptimal_globalRules
    {p_rule : (Fin 10 → Finset (Fin 3) → ℝ) → Fin 10 → ℝ}
    (hp_global : IsGlobalCoreSelectingRule ex45B ex45AllocationRule p_rule) :
    ¬ (fun (i : winningBidders (ex45AllocationRule ex45Valuation)) ↦
          deviationGainOn (nonnegValuationSet (Fin 3)) ex45AllocationRule p_rule
            ex45Valuation i.1) <
      (fun (i : winningBidders (ex45AllocationRule ex45Valuation)) ↦
          deviationGainOn (nonnegValuationSet (Fin 3)) ex45AllocationRule
            (wtBackedPaymentRule ex45B ex45Theta ex45AllocationRule ex45Valuation ex45WTNear)
            ex45Valuation i.1) :=
  minRevenueCoreAbove_paretoOptimal_globalRules ex45_h0B ex45AllocationRule_isEfficient
    ex45_hvNonneg ex45AllocationRule_vcg_le_wt (ex45AllocationRule_self.symm ▸ ex45_wt_near.1)
    hp_global

end Papers.arxiv_2505_13680
