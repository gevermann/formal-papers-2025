module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Armbruster, Lars Rohwedder,
   Stefan Weltge, Andreas Wiese, Ruilong Zhang, "Multiplicative assignment with upgrades",
   arXiv:2504.07663 (v1), https://arxiv.org/abs/2504.07663v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07663.Defs
public import PaperLib.Optimization.Combinatorial.PseudoBoolean.Submodular
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multiplicative Assignment with Upgrades: Greedy Suboptimality and Supermodularity

Formalizes the greedy supplier-upgrade heuristic and its `3 × 3` suboptimality counterexample
together with the auxiliary marginal-decrease comparison lemma and lattice supermodularity of the
optimal assignment cost function from Appendices A and B of Alexander Armbruster, Lars Rohwedder,
Stefan Weltge, Andreas Wiese, and Ruilong Zhang, *Multiplicative assignment with upgrades*
(`arXiv:2504.07663v1`).

## Main declarations

* `Papers.arxiv_2504_07663.IsGreedyStep`,
  `Papers.arxiv_2504_07663.IsGreedyUpgradeSet`,
  `Papers.arxiv_2504_07663.exists_isGreedyUpgradeSet`: single-round greedy supplier selection and
  multi-round greedy upgrade trajectories starting from `∅`.
* `Papers.arxiv_2504_07663.greedyCounterexampleInst`,
  `Papers.arxiv_2504_07663.greedyCounterexample_singleton_costs`,
  `Papers.arxiv_2504_07663.greedyCounterexample_pair_costs`,
  `Papers.arxiv_2504_07663.greedy_step_suboptimal`,
  `Papers.arxiv_2504_07663.isGreedyUpgradeSet_greedyCounterexample_suboptimal`: concrete `3 × 3`
  instance in which the unique optimal `1`-upgrade `{0}` is disjoint from the unique optimal
  `2`-upgrade `{1, 2}`, causing every `2`-step greedy run to be strictly suboptimal.
* `Papers.arxiv_2504_07663.cost_empty_sub_singleton_le`: auxiliary marginal-decrease inequality
  comparing `cost ∅ - cost {s}` across two sorted instances with `c ≤ c'` agreeing at `s`.
* `Papers.arxiv_2504_07663.cost_insert_add_cost_insert_le`,
  `Papers.arxiv_2504_07663.isSupermodular_cost`,
  `Papers.arxiv_2504_07663.isSubmodular_neg_cost`,
  `Papers.arxiv_2504_07663.isSupermodular_rectCost`,
  `Papers.arxiv_2504_07663.isSubmodular_neg_rectCost`: two-element diminishing-returns inequality,
  lattice supermodularity of `cost` and `rectCost`, and submodularity of `-cost` and `-rectCost`.

## Source correspondence

* `main.tex`, Appendix A (`\label{apx:greedy}`, lines 1519–1547) and
  `\Cref{fig:counter_example_greedy}`: `IsGreedyStep`, `IsGreedyUpgradeSet`,
  `IsGreedyUpgradeSet.card_eq`, `exists_isGreedyUpgradeSet`, `greedyCounterexampleInst`,
  `greedyCounterexample_cost_empty`, `greedyCounterexample_singleton_costs`,
  `greedyCounterexample_unique_min_card_one`, `isGreedyStep_greedyCounterexample_empty_iff`,
  `greedyCounterexample_pair_costs`, `greedyCounterexample_unique_min_card_two`,
  `greedyCounterexample_unique_min_le_k`, `greedy_step_suboptimal`,
  `isGreedyUpgradeSet_greedyCounterexample_suboptimal`.
* `main.tex`, Appendix B (`\label{sec:supermodularity}`,
  lines 1549–1625):
  * `\label{lem:submodular-aux}` (lines 1552–1591): `cost_empty_sub_singleton_le`.
  * Supermodularity lemma and `\eqref{eqSubmodularity}` (lines 1592–1624):
    `cost_insert_add_cost_insert_le`, `isSupermodular_cost`, `isSubmodular_neg_cost`,
    `isSupermodular_rectCost`, `isSubmodular_neg_rectCost`,
    `not_isSubmodular_greedyCounterexample_cost`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_07663

open Finset Function

/-! ### Greedy supplier-upgrade heuristic and suboptimality counterexample -/

section GreedyAlgorithm

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- `IsGreedyStep inst A i` holds when `i ∉ A` maximizes the single-step objective decrease
`inst.cost A - inst.cost (insert i A)` among all unupgraded suppliers `i' ∈ I \ A`. -/
def IsGreedyStep (inst : AssignmentInstance I J) (A : Finset I) (i : I) : Prop :=
  i ∉ A ∧ ∀ i' : I, i' ∉ A →
    inst.cost A - inst.cost (insert i' A) ≤ inst.cost A - inst.cost (insert i A)

lemma isGreedyStep_def (inst : AssignmentInstance I J) (A : Finset I) (i : I) :
    IsGreedyStep inst A i ↔
      i ∉ A ∧ ∀ i' : I, i' ∉ A →
        inst.cost A - inst.cost (insert i' A) ≤ inst.cost A - inst.cost (insert i A) := by
  rfl

/-- Equivalent characterization of a greedy step as minimizing `inst.cost (insert i A)` over
`i ∉ A`. -/
@[simp]
lemma isGreedyStep_iff_cost_le (inst : AssignmentInstance I J) (A : Finset I) (i : I) :
    IsGreedyStep inst A i ↔
      i ∉ A ∧ ∀ i' : I, i' ∉ A → inst.cost (insert i A) ≤ inst.cost (insert i' A) := by
  rw [isGreedyStep_def]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ sub_le_sub_iff_left (inst.cost A)

/-- `IsGreedyUpgradeSet inst r A` holds when `A` is produced by `r` rounds of the greedy upgrade
algorithm starting from `∅`, adjoining in each round a supplier satisfying `IsGreedyStep`. -/
def IsGreedyUpgradeSet (inst : AssignmentInstance I J) : ℕ → Finset I → Prop
  | 0, A => A = ∅
  | r + 1, A =>
      ∃ (A₀ : Finset I) (i : I),
        IsGreedyUpgradeSet inst r A₀ ∧ IsGreedyStep inst A₀ i ∧ A = insert i A₀

@[simp]
lemma isGreedyUpgradeSet_zero (inst : AssignmentInstance I J) (A : Finset I) :
    IsGreedyUpgradeSet inst 0 A ↔ A = ∅ := by
  rfl

@[simp]
lemma isGreedyUpgradeSet_succ (inst : AssignmentInstance I J) (r : ℕ) (A : Finset I) :
    IsGreedyUpgradeSet inst (r + 1) A ↔
      ∃ (A₀ : Finset I) (i : I),
        IsGreedyUpgradeSet inst r A₀ ∧ IsGreedyStep inst A₀ i ∧ A = insert i A₀ := by
  rfl

/-- Every `r`-round greedy upgrade set has cardinality `r`. -/
theorem IsGreedyUpgradeSet.card_eq {inst : AssignmentInstance I J} {r : ℕ} {A : Finset I}
    (h : IsGreedyUpgradeSet inst r A) : A.card = r := by
  induction r generalizing A with
  | zero =>
    rw [isGreedyUpgradeSet_zero] at h
    subst A
    simp
  | succ r ih =>
    rcases (isGreedyUpgradeSet_succ inst r A).mp h with ⟨A₀, i, hA₀, hstep, rfl⟩
    rw [Finset.card_insert_of_notMem hstep.1, ih hA₀]

/-- For every target size `r ≤ Fintype.card I`, at least one `r`-round greedy upgrade set exists. -/
theorem exists_isGreedyUpgradeSet (inst : AssignmentInstance I J) {r : ℕ}
    (hr : r ≤ Fintype.card I) :
    ∃ A : Finset I, IsGreedyUpgradeSet inst r A := by
  induction r with
  | zero => exact ⟨∅, (isGreedyUpgradeSet_zero inst ∅).mpr rfl⟩
  | succ r ih =>
    obtain ⟨A, hA⟩ := ih (Nat.le_of_succ_le hr)
    have hcard : A.card < Fintype.card I := by
      rw [hA.card_eq]
      exact hr
    have hne : (Finset.univ \ A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset I) ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle : Fintype.card I ≤ A.card := by
        simpa using Finset.card_le_card hsub
      exact hcard.not_ge hle
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ \ A)
      (fun i' ↦ inst.cost (insert i' A)) hne
    have hiA : i ∉ A := (Finset.mem_sdiff.mp hi).2
    have hstep : IsGreedyStep inst A i := by
      rw [isGreedyStep_iff_cost_le]
      exact ⟨hiA, fun i' hi' ↦ hmin i' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i', hi'⟩)⟩
    exact ⟨insert i A, (isGreedyUpgradeSet_succ inst r _).mpr ⟨A, i, hA, hstep, rfl⟩⟩

end GreedyAlgorithm

section GreedyCounterexample

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- Concrete `3 × 3` assignment instance with `b = (1, 0, 3)`, `c = (5, 3, 10)`, `d = (1, 2, 3)`,
and upgrade budget `k = 2`, on which the greedy upgrade heuristic fails to find an optimal upgrade
set. -/
def greedyCounterexampleInst : AssignmentInstance (Fin 3) (Fin 3) where
  b := ![1, 0, 3]
  c := ![5, 3, 10]
  d := ![1, 2, 3]
  k := 2
  b_nonneg i := by rcases fin_three_cases i with rfl | rfl | rfl <;> norm_num
  b_le_c i := by rcases fin_three_cases i with rfl | rfl | rfl <;> norm_num
  d_nonneg j := by rcases fin_three_cases j with rfl | rfl | rfl <;> norm_num
  k_le_card := by decide

@[simp]
lemma greedyCounterexampleInst_b : greedyCounterexampleInst.b = ![1, 0, 3] := by
  rfl

@[simp]
lemma greedyCounterexampleInst_c : greedyCounterexampleInst.c = ![5, 3, 10] := by
  rfl

@[simp]
lemma greedyCounterexampleInst_d : greedyCounterexampleInst.d = ![1, 2, 3] := by
  rfl

@[simp]
lemma greedyCounterexampleInst_k : greedyCounterexampleInst.k = 2 := by
  rfl

private lemma greedyCounterexample_cost_of_sorted (A : Finset (Fin 3)) (σ : Fin 3 ≃ Fin 3)
    (h01 : greedyCounterexampleInst.effCost A (σ 0) ≤ greedyCounterexampleInst.effCost A (σ 1))
    (h12 : greedyCounterexampleInst.effCost A (σ 1) ≤ greedyCounterexampleInst.effCost A (σ 2)) :
    greedyCounterexampleInst.cost A =
      greedyCounterexampleInst.effCost A (σ 0) * 3 +
      greedyCounterexampleInst.effCost A (σ 1) * 2 +
      greedyCounterexampleInst.effCost A (σ 2) * 1 := by
  have hσ : Monotone (greedyCounterexampleInst.effCost A ∘ σ) := by
    intro i j hij
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j with rfl | rfl | rfl
    · exact le_rfl
    · exact h01
    · exact h01.trans h12
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact h12
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  let τ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  have hτ0 : τ 0 = 2 := by decide
  have hτ1 : τ 1 = 1 := by decide
  have hτ2 : τ 2 = 0 := by decide
  have hτ : Antitone (greedyCounterexampleInst.d ∘ τ) := by
    intro i j hij
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j with rfl | rfl | rfl <;>
      simp only [Function.comp_apply, hτ0, hτ1, hτ2, greedyCounterexampleInst_d] at hij ⊢ <;>
      first | exact absurd hij (by decide) | norm_num
  let eCard : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  have hσ' : Monotone (greedyCounterexampleInst.effCost A ∘ (eCard.trans σ)) :=
    fun _ _ hij ↦ hσ (Fin.le_iff_val_le_val.mpr hij)
  have hτ' : Antitone (greedyCounterexampleInst.d ∘ (eCard.trans τ)) :=
    fun _ _ hij ↦ hτ (Fin.le_iff_val_le_val.mpr hij)
  have hopt := optMatching_of_sorted greedyCounterexampleInst rfl A
    (eCard.trans σ) (eCard.trans τ) hσ' hτ'
  rw [← hopt, AssignmentInstance.matchingObj_def, ← Equiv.sum_comp σ, Fin.sum_univ_three]
  have hM : ∀ r : Fin 3,
      ((eCard.trans σ).symm.trans ((finCongr rfl).trans (eCard.trans τ))) (σ r) = τ r := by
    intro r
    simp
  rw [hM 0, hM 1, hM 2, hτ0, hτ1, hτ2]
  simp only [greedyCounterexampleInst_d]
  norm_num

/-- With no upgraded suppliers, the optimal assignment cost of `greedyCounterexampleInst` is
`29`. -/
theorem greedyCounterexample_cost_empty :
    greedyCounterexampleInst.cost ∅ = 29 := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  have hs0 : σ 0 = 1 := by decide
  have hs1 : σ 1 = 0 := by decide
  have hs2 : σ 2 = 2 := by decide
  rw [greedyCounterexample_cost_of_sorted ∅ σ]
  · rw [hs0, hs1, hs2]
    simp only [AssignmentInstance.effCost_def, Finset.notMem_empty, ↓reduceIte,
      greedyCounterexampleInst_c]
    norm_num
  · rw [hs0, hs1]
    simp only [AssignmentInstance.effCost_def, Finset.notMem_empty, ↓reduceIte,
      greedyCounterexampleInst_c]
    norm_num
  · rw [hs1, hs2]
    simp only [AssignmentInstance.effCost_def, Finset.notMem_empty, ↓reduceIte,
      greedyCounterexampleInst_c]
    norm_num

/-- Optimal assignment costs of all singleton supplier upgrades in `greedyCounterexampleInst`:
`cost {0} = 19` and `cost {1} = cost {2} = 20`. -/
theorem greedyCounterexample_singleton_costs :
    greedyCounterexampleInst.cost {0} = 19 ∧
    greedyCounterexampleInst.cost {1} = 20 ∧
    greedyCounterexampleInst.cost {2} = 20 := by
  have heff : ∀ (A : Finset (Fin 3)) (i : Fin 3),
      greedyCounterexampleInst.effCost A i =
        if i ∈ A then (![1, 0, 3] : Fin 3 → ℝ) i else (![5, 3, 10] : Fin 3 → ℝ) i := by
    intro A i
    rw [AssignmentInstance.effCost_def, greedyCounterexampleInst_b, greedyCounterexampleInst_c]
  refine ⟨?_, ?_, ?_⟩
  · rw [greedyCounterexample_cost_of_sorted {0} (Equiv.refl (Fin 3))] <;>
      simp only [Equiv.refl_apply, heff] <;> norm_num
  · let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    have hs0 : σ 0 = 1 := by decide
    have hs1 : σ 1 = 0 := by decide
    have hs2 : σ 2 = 2 := by decide
    rw [greedyCounterexample_cost_of_sorted {1} σ] <;>
      simp only [hs0, hs1, hs2, heff] <;> norm_num
  · let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
    have hs0 : σ 0 = 2 := by decide
    have hs1 : σ 1 = 1 := by decide
    have hs2 : σ 2 = 0 := by decide
    rw [greedyCounterexample_cost_of_sorted {2} σ] <;>
      simp only [hs0, hs1, hs2, heff] <;> norm_num

/-- Upgrading supplier `0` is the unique optimal singleton upgrade (`|S| = 1`) in
`greedyCounterexampleInst`. -/
theorem greedyCounterexample_unique_min_card_one {S : Finset (Fin 3)}
    (hcard : S.card = 1) (hne : S ≠ {0}) :
    greedyCounterexampleInst.cost {0} < greedyCounterexampleInst.cost S := by
  obtain ⟨h0, h1, h2⟩ := greedyCounterexample_singleton_costs
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
  rcases fin_three_cases i with rfl | rfl | rfl
  · exact absurd rfl hne
  · linarith
  · linarith

/-- In the first round (starting from `∅`), supplier `0` is the unique greedy choice for
`greedyCounterexampleInst`. -/
theorem isGreedyStep_greedyCounterexample_empty_iff (i : Fin 3) :
    IsGreedyStep greedyCounterexampleInst ∅ i ↔ i = 0 := by
  obtain ⟨h0, h1, h2⟩ := greedyCounterexample_singleton_costs
  have hins : ∀ j : Fin 3, (insert j ∅ : Finset (Fin 3)) = {j} := fun j ↦ by simp
  rw [isGreedyStep_iff_cost_le]
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun hi ↦ ?_⟩
  · have hle := hmin 0 (Finset.notMem_empty 0)
    rw [hins, hins] at hle
    rcases fin_three_cases i with rfl | rfl | rfl
    · rfl
    · linarith
    · linarith
  · subst i
    refine ⟨Finset.notMem_empty 0, fun i' _ ↦ ?_⟩
    rw [hins, hins]
    rcases fin_three_cases i' with rfl | rfl | rfl <;> linarith

/-- Optimal assignment costs of all two-element supplier upgrades in `greedyCounterexampleInst`:
`cost {1, 2} = 11` and `cost {0, 1} = cost {0, 2} = 12`. -/
theorem greedyCounterexample_pair_costs :
    greedyCounterexampleInst.cost {1, 2} = 11 ∧
    greedyCounterexampleInst.cost {0, 1} = 12 ∧
    greedyCounterexampleInst.cost {0, 2} = 12 := by
  have heff : ∀ (A : Finset (Fin 3)) (i : Fin 3),
      greedyCounterexampleInst.effCost A i =
        if i ∈ A then (![1, 0, 3] : Fin 3 → ℝ) i else (![5, 3, 10] : Fin 3 → ℝ) i := by
    intro A i
    rw [AssignmentInstance.effCost_def, greedyCounterexampleInst_b, greedyCounterexampleInst_c]
  refine ⟨?_, ?_, ?_⟩
  · let σ : Fin 3 ≃ Fin 3 := Equiv.addRight 1
    have hs0 : σ 0 = 1 := by decide
    have hs1 : σ 1 = 2 := by decide
    have hs2 : σ 2 = 0 := by decide
    rw [greedyCounterexample_cost_of_sorted {1, 2} σ] <;>
      simp only [hs0, hs1, hs2, heff] <;> norm_num
  · let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    have hs0 : σ 0 = 1 := by decide
    have hs1 : σ 1 = 0 := by decide
    have hs2 : σ 2 = 2 := by decide
    rw [greedyCounterexample_cost_of_sorted {0, 1} σ] <;>
      simp only [hs0, hs1, hs2, heff] <;> norm_num
  · rw [greedyCounterexample_cost_of_sorted {0, 2} (Equiv.refl (Fin 3))] <;>
      simp only [Equiv.refl_apply, heff] <;> norm_num

private lemma eq_pair_of_card_two_fin_three {S : Finset (Fin 3)} (hcard : S.card = 2) :
    S = {1, 2} ∨ S = {0, 2} ∨ S = {0, 1} := by
  have hcompl : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hcard]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcompl
  have hS : S = Finset.univ \ {x} := by
    ext y
    have hmem : y ∈ Finset.univ \ S ↔ y = x := by
      rw [hx, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hmem ⊢
    tauto
  rw [hS]
  rcases fin_three_cases x with rfl | rfl | rfl
  · left; decide
  · right; left; decide
  · right; right; decide

/-- Upgrading `{1, 2}` is the unique optimal two-supplier upgrade (`|S| = 2`) in
`greedyCounterexampleInst`, and it does not contain the optimal singleton choice `0`. -/
theorem greedyCounterexample_unique_min_card_two :
    (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) ∧
    ∀ S : Finset (Fin 3), S.card = 2 → S ≠ {1, 2} →
      greedyCounterexampleInst.cost {1, 2} < greedyCounterexampleInst.cost S := by
  refine ⟨by decide, fun S hcard hne ↦ ?_⟩
  obtain ⟨h12, h01, h02⟩ := greedyCounterexample_pair_costs
  rcases eq_pair_of_card_two_fin_three hcard with rfl | rfl | rfl
  · exact absurd rfl hne
  · linarith
  · linarith

/-- Upgrading `{1, 2}` is the unique optimal solution among all feasible subsets of cardinality at
most `k = 2` in `greedyCounterexampleInst`. -/
theorem greedyCounterexample_unique_min_le_k {S : Finset (Fin 3)}
    (hcard : S.card ≤ greedyCounterexampleInst.k) (hne : S ≠ {1, 2}) :
    greedyCounterexampleInst.cost {1, 2} < greedyCounterexampleInst.cost S := by
  rw [greedyCounterexampleInst_k] at hcard
  have h12 := greedyCounterexample_pair_costs.1
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, greedyCounterexample_cost_empty, h12]
    norm_num
  · obtain ⟨hs0, hs1, hs2⟩ := greedyCounterexample_singleton_costs
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    rcases fin_three_cases i with rfl | rfl | rfl <;> linarith
  · exact greedyCounterexample_unique_min_card_two.2 S h2 hne

/-- Every second-round extension `insert i {0}` (`i ≠ 0`) of the unique first-round greedy choice
`{0}` has cost `12`, strictly exceeding the optimal `2`-upgrade cost `cost {1, 2} = 11`. -/
theorem greedy_step_suboptimal {i : Fin 3} (hi : i ≠ 0) :
    greedyCounterexampleInst.cost {1, 2} < greedyCounterexampleInst.cost (insert i {0}) ∧
    greedyCounterexampleInst.cost (insert i {0}) = 12 := by
  obtain ⟨h12, h01, h02⟩ := greedyCounterexample_pair_costs
  rcases fin_three_cases i with rfl | rfl | rfl
  · exact absurd rfl hi
  · have heq : (insert (1 : Fin 3) {0} : Finset (Fin 3)) = {0, 1} := by decide
    rw [heq, h12, h01]
    norm_num
  · have heq : (insert (2 : Fin 3) {0} : Finset (Fin 3)) = {0, 2} := by decide
    rw [heq, h12, h02]
    norm_num

/-- Every `2`-round greedy upgrade set produced by `IsGreedyUpgradeSet` on
`greedyCounterexampleInst` achieves cost `12` and is strictly suboptimal compared to `{1, 2}`. -/
theorem isGreedyUpgradeSet_greedyCounterexample_suboptimal {A : Finset (Fin 3)}
    (hA : IsGreedyUpgradeSet greedyCounterexampleInst greedyCounterexampleInst.k A) :
    (A = {0, 1} ∨ A = {0, 2}) ∧
    greedyCounterexampleInst.cost A = 12 ∧
    greedyCounterexampleInst.cost {1, 2} < greedyCounterexampleInst.cost A := by
  rw [greedyCounterexampleInst_k] at hA
  rcases (isGreedyUpgradeSet_succ _ 1 A).mp hA with ⟨A₁, i₂, hA1, hstep2, rfl⟩
  rcases (isGreedyUpgradeSet_succ _ 0 A₁).mp hA1 with ⟨A₀, i₁, hA0, hstep1, rfl⟩
  rw [isGreedyUpgradeSet_zero] at hA0
  subst A₀
  have hi1 : i₁ = 0 := (isGreedyStep_greedyCounterexample_empty_iff i₁).mp hstep1
  subst i₁
  have h0eq : (insert (0 : Fin 3) ∅ : Finset (Fin 3)) = {0} := by decide
  rw [h0eq] at hstep2 ⊢
  have hi2 : i₂ ≠ 0 := fun h ↦ hstep2.1 (by simp [h])
  obtain ⟨hlt, heq12⟩ := greedy_step_suboptimal hi2
  refine ⟨?_, heq12, hlt⟩
  rcases fin_three_cases i₂ with rfl | rfl | rfl
  · exact absurd rfl hi2
  · left; decide
  · right; decide

end GreedyCounterexample

/-! ### Auxiliary marginal-decrease comparison and supermodularity -/

section Supermodularity

open PaperLib

/-- Reindexing customers along an equivalence preserves `cost`. -/
private def reindexCustomers {I J J' : Type*} [Fintype I] [Fintype J] [Fintype J']
    (inst : AssignmentInstance I J) (τ : J' ≃ J) : AssignmentInstance I J' where
  b := inst.b
  c := inst.c
  d := inst.d ∘ τ
  k := inst.k
  b_nonneg := inst.b_nonneg
  b_le_c := inst.b_le_c
  d_nonneg j := inst.d_nonneg (τ j)
  k_le_card := inst.k_le_card

private lemma reindexCustomers_cost {I J J' : Type*} [Fintype I] [Fintype J] [Fintype J']
    [DecidableEq I] (inst : AssignmentInstance I J) (τ : J' ≃ J) (A : Finset I) :
    (reindexCustomers inst τ).cost A = inst.cost A := by
  rw [AssignmentInstance.cost_def, AssignmentInstance.cost_def]
  congr 1
  ext x
  simp only [Set.mem_range]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M.trans τ, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M.trans τ.symm, ?_⟩⟩
  · rw [← hM, AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [reindexCustomers, AssignmentInstance.effCost_def]
  · rw [← hM, AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [reindexCustomers, AssignmentInstance.effCost_def]

/-- Cyclic shift permutation `ρ : Fin n ≃ Fin n` moving supplier `s` left to customer `t ≤ s` and
shifting `[t, s - 1]` right by `1`. -/
private def cyclicUpgradeEquiv {n : ℕ} (t s : Fin n) (hts : t ≤ s) : Fin n ≃ Fin n where
  toFun i :=
    if i = s then t
    else if t ≤ i ∧ i < s then ⟨min (i.1 + 1) s.1, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) s.2⟩
    else i
  invFun j :=
    if j = t then s
    else if t < j ∧ j ≤ s then ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩
    else j
  left_inv i := by
    have hts_val : t.1 ≤ s.1 := hts
    by_cases his : i = s
    · subst i
      simp
    · by_cases hmid : t ≤ i ∧ i < s
      · let j : Fin n := ⟨min (i.1 + 1) s.1, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) s.2⟩
        have hj_val : j.1 = i.1 + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hmid.2)
        have hjt : j ≠ t := by
          intro heq
          have hval : j.1 = t.1 := congrArg Fin.val heq
          have hle : t.1 ≤ i.1 := hmid.1
          omega
        have hjmid : t < j ∧ j ≤ s := by
          have hle : t.1 ≤ i.1 := hmid.1
          have hlt : i.1 < s.1 := hmid.2
          exact ⟨Fin.lt_def.mpr (by omega), Fin.le_iff_val_le_val.mpr (by omega)⟩
        change (if (if i = s then t else if t ≤ i ∧ i < s then j else i) = t then s
          else if t < (if i = s then t else if t ≤ i ∧ i < s then j else i) ∧
            (if i = s then t else if t ≤ i ∧ i < s then j else i) ≤ s
          then ⟨(if i = s then t else if t ≤ i ∧ i < s then j else i).1 - 1, _⟩
          else (if i = s then t else if t ≤ i ∧ i < s then j else i)) = i
        simp only [his, ↓reduceIte, hmid, and_self, hjt, hjmid]
        exact Fin.ext (by dsimp; omega)
      · have hout : i < t ∨ s < i := by
          by_cases hit : t ≤ i
          · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun hlt ↦ hmid ⟨hit, hlt⟩) (Ne.symm his))
          · exact Or.inl (not_le.mp hit)
        rcases hout with hlt | hgt
        · have hne_t : i ≠ t := hlt.ne
          have hnot : ¬ (t < i ∧ i ≤ s) := fun h ↦ hlt.not_gt h.1
          simp [his, hmid, hne_t, hnot]
        · have hne_t : i ≠ t := (lt_of_le_of_lt hts hgt).ne'
          have hnot : ¬ (t < i ∧ i ≤ s) := fun h ↦ hgt.not_ge h.2
          simp [his, hmid, hne_t, hnot]
  right_inv j := by
    have hts_val : t.1 ≤ s.1 := hts
    by_cases hjt : j = t
    · subst j
      simp
    · by_cases hmid : t < j ∧ j ≤ s
      · let i : Fin n := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩
        have hi_val : i.1 = j.1 - 1 := rfl
        have his : i ≠ s := by
          intro heq
          have hval : i.1 = s.1 := congrArg Fin.val heq
          have hlt : t.1 < j.1 := hmid.1
          have hle : j.1 ≤ s.1 := hmid.2
          omega
        have himid : t ≤ i ∧ i < s := by
          have hlt : t.1 < j.1 := hmid.1
          have hle : j.1 ≤ s.1 := hmid.2
          exact ⟨Fin.le_iff_val_le_val.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
        change (if (if j = t then s else if t < j ∧ j ≤ s then i else j) = s then t
          else if t ≤ (if j = t then s else if t < j ∧ j ≤ s then i else j) ∧
            (if j = t then s else if t < j ∧ j ≤ s then i else j) < s
          then ⟨min ((if j = t then s else if t < j ∧ j ≤ s then i else j).1 + 1) s.1, _⟩
          else (if j = t then s else if t < j ∧ j ≤ s then i else j)) = j
        simp only [hjt, ↓reduceIte, hmid, and_self, his, himid]
        have hlt : t.1 < j.1 := hmid.1
        have hle : j.1 ≤ s.1 := hmid.2
        exact Fin.ext (by dsimp; omega)
      · have hout : j < t ∨ s < j := by
          by_cases htj : t < j
          · exact Or.inr (not_le.mp fun hjs ↦ hmid ⟨htj, hjs⟩)
          · exact Or.inl (lt_of_le_of_ne (not_lt.mp htj) hjt)
        rcases hout with hlt | hgt
        · have hne_s : j ≠ s := (lt_of_lt_of_le hlt hts).ne
          have hnot : ¬ (t ≤ j ∧ j < s) := fun h ↦ hlt.not_ge h.1
          simp [hjt, hmid, hne_s, hnot]
        · have hne_s : j ≠ s := hgt.ne'
          have hnot : ¬ (t ≤ j ∧ j < s) := fun h ↦ hgt.not_gt h.2
          simp [hjt, hmid, hne_s, hnot]

/-- Lowering a single entry `s` of a monotone tuple `u : Fin n → ℝ` to `val ≤ u s` and applying
`(cyclicUpgradeEquiv t s hts).symm` (where `t` is minimal with `val ≤ u t`) yields a monotone tuple
pointwise bounded above by `u`. -/
private lemma monotone_and_le_cyclicUpgradeEquiv {n : ℕ} {u : Fin n → ℝ} (hu : Monotone u)
    {t s : Fin n} (hts : t ≤ s) {val : ℝ} (hval_t : val ≤ u t)
    (hlt_t : ∀ i : Fin n, i < t → u i < val) :
    let u' : Fin n → ℝ := fun i ↦ if i = s then val else u i
    let ρ := cyclicUpgradeEquiv t s hts
    Monotone (u' ∘ ρ.symm) ∧ (∀ j : Fin n, u' (ρ.symm j) ≤ u j) ∧
      (∀ j : Fin n, s < j → ρ.symm j = j) := by
  intro u' ρ
  have hsymm_lt : ∀ j : Fin n, j < t → ρ.symm j = j := by
    intro j hj
    have hne : j ≠ t := hj.ne
    have hnot : ¬ (t < j ∧ j ≤ s) := fun h ↦ hj.not_gt h.1
    change (if j = t then s else if t < j ∧ j ≤ s then _ else j) = j
    simp [hne, hnot]
  have hsymm_eq : ρ.symm t = s := by
    change (if t = t then s else _) = s
    simp
  have hsymm_mid : ∀ j : Fin n, t < j ∧ j ≤ s →
      ρ.symm j = ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩ := by
    intro j h
    have hne : j ≠ t := h.1.ne'
    change (if j = t then s else if t < j ∧ j ≤ s then _ else j) = _
    simp [hne, h]
  have hsymm_gt : ∀ j : Fin n, s < j → ρ.symm j = j := by
    intro j hj
    have hne : j ≠ t := (lt_of_le_of_lt hts hj).ne'
    have hnot : ¬ (t < j ∧ j ≤ s) := fun h ↦ hj.not_ge h.2
    change (if j = t then s else if t < j ∧ j ≤ s then _ else j) = j
    simp [hne, hnot]
  have heval_lt : ∀ j : Fin n, j < t → u' (ρ.symm j) = u j := by
    intro j hj
    rw [hsymm_lt j hj]
    exact ite_eq_right ((lt_of_lt_of_le hj hts).ne)
  have heval_eq : u' (ρ.symm t) = val := by
    rw [hsymm_eq]
    exact ite_eq_left rfl
  have heval_mid : ∀ j : Fin n, t < j ∧ j ≤ s →
      u' (ρ.symm j) = u ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩ := by
    intro j h
    rw [hsymm_mid j h]
    have hne : (⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 1) j.2⟩ : Fin n) ≠ s := by
      intro heq
      have hval : j.1 - 1 = s.1 := congrArg Fin.val heq
      have hlt : t.1 < j.1 := h.1
      have hle : j.1 ≤ s.1 := h.2
      omega
    exact ite_eq_right hne
  have heval_gt : ∀ j : Fin n, s < j → u' (ρ.symm j) = u j := by
    intro j hj
    rw [hsymm_gt j hj]
    exact ite_eq_right hj.ne'
  refine ⟨?_, ?_, hsymm_gt⟩
  · intro j₁ j₂ hj₁₂
    dsimp only [Function.comp_apply]
    rcases eq_or_lt_of_le hj₁₂ with rfl | hlt12
    · exact le_rfl
    · by_cases h1lt : j₁ < t
      · rw [heval_lt j₁ h1lt]
        have hu1 : u j₁ ≤ val := (hlt_t j₁ h1lt).le
        by_cases h2lt : j₂ < t
        · rw [heval_lt j₂ h2lt]
          exact hu hj₁₂
        · rcases eq_or_lt_of_le (not_lt.mp h2lt) with rfl | h2gt_t
          · rw [heval_eq]
            exact hu1
          · by_cases h2le_s : j₂ ≤ s
            · rw [heval_mid j₂ ⟨h2gt_t, h2le_s⟩]
              have ht_le : t ≤ ⟨j₂.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j₂.1 1) j₂.2⟩ :=
                Fin.le_iff_val_le_val.mpr (by dsimp; have : t.1 < j₂.1 := h2gt_t; omega)
              exact hu1.trans (hval_t.trans (hu ht_le))
            · rw [heval_gt j₂ (not_le.mp h2le_s)]
              exact hu hj₁₂
      · rcases eq_or_lt_of_le (not_lt.mp h1lt) with rfl | h1gt_t
        · rw [heval_eq]
          have h2gt_t : t < j₂ := hlt12
          by_cases h2le_s : j₂ ≤ s
          · rw [heval_mid j₂ ⟨h2gt_t, h2le_s⟩]
            have ht_le : t ≤ ⟨j₂.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le j₂.1 1) j₂.2⟩ :=
              Fin.le_iff_val_le_val.mpr (by dsimp; have : t.1 < j₂.1 := h2gt_t; omega)
            exact hval_t.trans (hu ht_le)
          · rw [heval_gt j₂ (not_le.mp h2le_s)]
            exact hval_t.trans (hu h2gt_t.le)
        · by_cases h1le_s : j₁ ≤ s
          · rw [heval_mid j₁ ⟨h1gt_t, h1le_s⟩]
            have h2gt_t : t < j₂ := lt_trans h1gt_t hlt12
            by_cases h2le_s : j₂ ≤ s
            · rw [heval_mid j₂ ⟨h2gt_t, h2le_s⟩]
              exact hu (Fin.le_iff_val_le_val.mpr (by dsimp; have : j₁.1 ≤ j₂.1 := hj₁₂; omega))
            · rw [heval_gt j₂ (not_le.mp h2le_s)]
              exact hu (Fin.le_iff_val_le_val.mpr (by dsimp; have : j₁.1 < j₂.1 := hlt12; omega))
          · have h1gt_s : s < j₁ := not_le.mp h1le_s
            have h2gt_s : s < j₂ := lt_trans h1gt_s hlt12
            rw [heval_gt j₁ h1gt_s, heval_gt j₂ h2gt_s]
            exact hu hj₁₂
  · intro j
    by_cases hjlt : j < t
    · rw [heval_lt j hjlt]
    · rcases eq_or_lt_of_le (not_lt.mp hjlt) with rfl | hjgt_t
      · rw [heval_eq]
        exact hval_t
      · by_cases hjle_s : j ≤ s
        · rw [heval_mid j ⟨hjgt_t, hjle_s⟩]
          exact hu (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        · rw [heval_gt j (not_le.mp hjle_s)]

private lemma cost_empty_sub_singleton_le_of_antitone {n : ℕ}
    (inst inst' : AssignmentInstance (Fin n) (Fin n))
    (hd : inst'.d = inst.d) (hd_anti : Antitone inst.d)
    (hc_mono : Monotone inst.c) (hc'_mono : Monotone inst'.c)
    (hc_le : ∀ i : Fin n, inst.c i ≤ inst'.c i)
    {s : Fin n} (hcs : inst'.c s = inst.c s) (hbs : inst'.b s = inst.b s) :
    inst.cost ∅ - inst.cost {s} ≤ inst'.cost ∅ - inst'.cost {s} := by
  let eCard : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have hcost_empty : ∀ (I₀ : AssignmentInstance (Fin n) (Fin n)),
      Monotone I₀.c → Antitone I₀.d →
      I₀.cost ∅ = ∑ i : Fin n, I₀.c i * I₀.d i := by
    intro I₀ hImono hIdanti
    have hσ0 : Monotone (I₀.effCost ∅ ∘ eCard) := by
      intro r₁ r₂ hr
      simp only [Function.comp_apply, I₀.effCost_of_notMem (Finset.notMem_empty _)]
      exact hImono (Fin.le_iff_val_le_val.mpr hr)
    have hτ0 : Antitone (I₀.d ∘ eCard) :=
      fun _ _ hr ↦ hIdanti (Fin.le_iff_val_le_val.mpr hr)
    have hopt := optMatching_of_sorted I₀ rfl ∅ eCard eCard hσ0 hτ0
    rw [← hopt, AssignmentInstance.matchingObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hid : (eCard.symm.trans ((finCongr rfl).trans eCard)) i = i := by
      simp
    rw [hid, I₀.effCost_of_notMem (Finset.notMem_empty i)]
  have h0_inst := hcost_empty inst hc_mono hd_anti
  have h0_inst' := hcost_empty inst' hc'_mono (hd ▸ hd_anti)
  let cand : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ inst.b s ≤ inst.c i)
  have hs_cand : s ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ s, inst.b_le_c s⟩
  let t : Fin n := cand.min' ⟨s, hs_cand⟩
  have hts : t ≤ s := cand.min'_le s hs_cand
  have hval_t : inst.b s ≤ inst.c t := (Finset.mem_filter.mp (cand.min'_mem ⟨s, hs_cand⟩)).2
  have hlt_t : ∀ i : Fin n, i < t → inst.c i < inst.b s := by
    intro i hi
    by_contra hnot
    have himem : i ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hnot⟩
    exact (cand.min'_le i himem).not_gt hi
  let ρ := cyclicUpgradeEquiv t s hts
  have hmono_s : Monotone (inst.effCost {s} ∘ ρ.symm) := by
    have haux := (monotone_and_le_cyclicUpgradeEquiv hc_mono hts hval_t hlt_t).1
    have heq_eff : inst.effCost {s} = fun i : Fin n ↦ if i = s then inst.b s else inst.c i := by
      ext i
      by_cases his : i = s
      · subst i; simp
      · simp [his]
    rw [heq_eff]
    exact haux
  have hcost_s : inst.cost {s} = inst.matchingObj {s} ρ := by
    have hσs : Monotone (inst.effCost {s} ∘ (eCard.trans ρ.symm)) :=
      fun _ _ hr ↦ hmono_s (Fin.le_iff_val_le_val.mpr hr)
    have hτs : Antitone (inst.d ∘ eCard) :=
      fun _ _ hr ↦ hd_anti (Fin.le_iff_val_le_val.mpr hr)
    have hopt := optMatching_of_sorted inst rfl {s} (eCard.trans ρ.symm) eCard hσs hτs
    rw [← hopt, AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hid : ((eCard.trans ρ.symm).symm.trans ((finCongr rfl).trans eCard)) i = ρ i := by
      simp
    rw [hid]
  have hcost_s' : inst'.cost {s} ≤ inst'.matchingObj {s} ρ := inst'.cost_le {s} ρ
  have hdiff_le : (∑ i : Fin n, inst.c i * inst.d i) - inst.matchingObj {s} ρ ≤
      (∑ i : Fin n, inst'.c i * inst'.d i) - inst'.matchingObj {s} ρ := by
    rw [AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hd]
    by_cases his : i = s
    · subst i
      have hρs : ρ s = t := by
        change (if s = s then t else _) = t
        simp
      rw [hρs, inst.effCost_of_mem (Finset.mem_singleton_self s),
        inst'.effCost_of_mem (Finset.mem_singleton_self s), hcs, hbs]
    · rw [inst.effCost_of_notMem (Finset.notMem_singleton.mpr his),
        inst'.effCost_of_notMem (Finset.notMem_singleton.mpr his)]
      by_cases hmid : t ≤ i ∧ i < s
      · let next_i : Fin n :=
          ⟨min (i.1 + 1) s.1, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) s.2⟩
        have hρi : ρ i = next_i := by
          change (if i = s then t else if t ≤ i ∧ i < s then next_i else i) = next_i
          simp [his, hmid]
        rw [hρi, ← mul_sub, ← mul_sub]
        have hi_le_next : i ≤ next_i := by
          have hval : next_i.1 = i.1 + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hmid.2)
          exact Fin.le_iff_val_le_val.mpr (by omega)
        exact mul_le_mul_of_nonneg_right (hc_le i) (sub_nonneg.mpr (hd_anti hi_le_next))
      · have hρi : ρ i = i := by
          change (if i = s then t else if t ≤ i ∧ i < s then _ else i) = i
          simp [his, hmid]
        rw [hρi, sub_self, sub_self]
  linarith

/-- Given two assignment instances on `Fin n` sharing the same customer demands `d`, with both `c`
and `c'` non-decreasing, `c ≤ c'` pointwise, and `c' s = c s` and `b' s = b s` at a supplier `s`,
upgrading `s` decreases the optimal assignment cost at least as much under `inst'` as under
`inst`. -/
theorem cost_empty_sub_singleton_le {n : ℕ}
    (inst inst' : AssignmentInstance (Fin n) (Fin n))
    (hd : inst'.d = inst.d)
    (hc_mono : Monotone inst.c) (hc'_mono : Monotone inst'.c)
    (hc_le : ∀ i : Fin n, inst.c i ≤ inst'.c i)
    {s : Fin n} (hcs : inst'.c s = inst.c s) (hbs : inst'.b s = inst.b s) :
    inst.cost ∅ - inst.cost {s} ≤ inst'.cost ∅ - inst'.cost {s} := by
  obtain ⟨τ₀, hτ₀⟩ := exists_antitone_equiv inst.d
  let τ : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans τ₀
  have hτ_anti : Antitone (inst.d ∘ τ) := fun _ _ hij ↦ hτ₀ (Fin.le_iff_val_le_val.mpr hij)
  have hd_re : (reindexCustomers inst' τ).d = (reindexCustomers inst τ).d := by
    ext j
    simp [reindexCustomers, hd]
  rw [← reindexCustomers_cost inst τ ∅, ← reindexCustomers_cost inst τ {s},
    ← reindexCustomers_cost inst' τ ∅, ← reindexCustomers_cost inst' τ {s}]
  exact cost_empty_sub_singleton_le_of_antitone
    (reindexCustomers inst τ) (reindexCustomers inst' τ)
    hd_re hτ_anti hc_mono hc'_mono hc_le hcs hbs

/-- Pre-upgraded instance replacing regular costs `c` by `inst.effCost U`. -/
private def withUpgraded {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (U : Finset I) : AssignmentInstance I J where
  b := inst.b
  c := inst.effCost U
  d := inst.d
  k := inst.k
  b_nonneg := inst.b_nonneg
  b_le_c := inst.b_le_effCost U
  d_nonneg := inst.d_nonneg
  k_le_card := inst.k_le_card

private lemma withUpgraded_cost_empty {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (U : Finset I) :
    (withUpgraded inst U).cost ∅ = inst.cost U := by
  rw [AssignmentInstance.cost_def, AssignmentInstance.cost_def]
  congr 1
  ext x
  simp only [Set.mem_range]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩⟩
  · rw [← hM, AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [withUpgraded]
  · rw [← hM, AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [withUpgraded]

private lemma withUpgraded_cost_singleton {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (U : Finset I) (s : I) :
    (withUpgraded inst U).cost {s} = inst.cost (insert s U) := by
  rw [AssignmentInstance.cost_def, AssignmentInstance.cost_def]
  congr 1
  ext x
  simp only [Set.mem_range]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩⟩ <;>
  · rw [← hM, AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases his : i = s
    · subst i; simp [withUpgraded]
    · simp [withUpgraded, his, AssignmentInstance.effCost_def]

/-- Reindexes suppliers and customers of an instance along `σ : Fin n ≃ I` and `τ : Fin n ≃ J`. -/
private def reindexFin {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (inst : AssignmentInstance I J) (σ : Fin n ≃ I) (τ : Fin n ≃ J) :
    AssignmentInstance (Fin n) (Fin n) where
  b := inst.b ∘ σ
  c := inst.c ∘ σ
  d := inst.d ∘ τ
  k := 0
  b_nonneg r := inst.b_nonneg (σ r)
  b_le_c r := inst.b_le_c (σ r)
  d_nonneg r := inst.d_nonneg (τ r)
  k_le_card := Nat.zero_le _

private lemma reindexFin_cost_empty {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] {n : ℕ}
    (inst : AssignmentInstance I J) (σ : Fin n ≃ I) (τ : Fin n ≃ J) :
    (reindexFin inst σ τ).cost ∅ = inst.cost ∅ := by
  rw [AssignmentInstance.cost_def, AssignmentInstance.cost_def]
  congr 1
  ext x
  simp only [Set.mem_range]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨σ.symm.trans (M.trans τ), ?_⟩,
    fun ⟨M, hM⟩ ↦ ⟨σ.trans (M.trans τ.symm), ?_⟩⟩
  · rw [← hM, AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def,
      ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [reindexFin]
  · rw [← hM, AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def,
      ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [reindexFin]

private lemma reindexFin_cost_singleton {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {n : ℕ} (inst : AssignmentInstance I J) (σ : Fin n ≃ I) (τ : Fin n ≃ J) (s' : Fin n) :
    (reindexFin inst σ τ).cost {s'} = inst.cost {σ s'} := by
  rw [AssignmentInstance.cost_def, AssignmentInstance.cost_def]
  congr 1
  ext x
  simp only [Set.mem_range]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨σ.symm.trans (M.trans τ), ?_⟩,
    fun ⟨M, hM⟩ ↦ ⟨σ.trans (M.trans τ.symm), ?_⟩⟩
  · rw [← hM, AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def,
      ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hrs : r = s'
    · subst r; simp [reindexFin]
    · have hne : σ r ≠ σ s' := fun h ↦ hrs (σ.injective h)
      simp [reindexFin, hrs, hne]
  · rw [← hM, AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def,
      ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hrs : r = s'
    · subst r; simp [reindexFin]
    · have hne : σ r ≠ σ s' := fun h ↦ hrs (σ.injective h)
      simp [reindexFin, hrs, hne]

private lemma cost_insert_add_cost_insert_le_of_le {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    (A : Finset I) {s t : I} (hs : s ∉ A) (ht : t ∉ A) (hst : s ≠ t)
    (hcts : inst.c t ≤ inst.c s) :
    inst.cost (insert s A) + inst.cost (insert t A) ≤
      inst.cost A + inst.cost (insert s (insert t A)) := by
  classical
  let c₂ : I → ℝ := inst.effCost A
  let c₁ : I → ℝ := inst.effCost (insert t A)
  have hc₂_ts : c₂ t ≤ c₂ s := by
    simp only [c₂, inst.effCost_of_notMem ht, inst.effCost_of_notMem hs]
    exact hcts
  obtain ⟨σ₀, hσ₀⟩ := exists_monotone_equiv c₂
  have hex_σ₂ : ∃ σ₂ : Fin (Fintype.card I) ≃ I,
      Monotone (c₂ ∘ σ₂) ∧ σ₂.symm t < σ₂.symm s := by
    by_cases hlt : σ₀.symm t < σ₀.symm s
    · exact ⟨σ₀, hσ₀, hlt⟩
    · have hne_idx : σ₀.symm s ≠ σ₀.symm t := fun h ↦ hst (σ₀.symm.injective h)
      have hst_lt : σ₀.symm s < σ₀.symm t := lt_of_le_of_ne (not_lt.mp hlt) hne_idx
      have hc₂_st : c₂ s ≤ c₂ t := by
        simpa [Function.comp_apply] using hσ₀ hst_lt.le
      have hc₂_eq : c₂ s = c₂ t := le_antisymm hc₂_st hc₂_ts
      let σ₂ : Fin (Fintype.card I) ≃ I := σ₀.trans (Equiv.swap s t)
      have hcomp_eq : c₂ ∘ σ₂ = c₂ ∘ σ₀ := by
        ext r
        simp only [Function.comp_apply, σ₂, Equiv.trans_apply]
        by_cases hrs : σ₀ r = s
        · rw [hrs, Equiv.swap_apply_left, hc₂_eq]
        · by_cases hrt : σ₀ r = t
          · rw [hrt, Equiv.swap_apply_right, hc₂_eq]
          · rw [Equiv.swap_apply_of_ne_of_ne hrs hrt]
      have hsymm_t : σ₂.symm t = σ₀.symm s := by
        simp [σ₂]
      have hsymm_s : σ₂.symm s = σ₀.symm t := by
        simp [σ₂]
      refine ⟨σ₂, hcomp_eq ▸ hσ₀, ?_⟩
      rw [hsymm_t, hsymm_s]
      exact hst_lt
  obtain ⟨σ₂, hσ₂_mono, ht's'⟩ := hex_σ₂
  let t' : Fin (Fintype.card I) := σ₂.symm t
  let s' : Fin (Fintype.card I) := σ₂.symm s
  let u : Fin (Fintype.card I) → ℝ := c₂ ∘ σ₂
  have hbt_le_ut' : inst.b t ≤ u t' := by
    simp only [u, Function.comp_apply, t', σ₂.apply_symm_apply, c₂, inst.effCost_of_notMem ht]
    exact inst.b_le_c t
  let cand : Finset (Fin (Fintype.card I)) :=
    Finset.univ.filter (fun r : Fin (Fintype.card I) ↦ inst.b t ≤ u r)
  have ht'_cand : t' ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ t', hbt_le_ut'⟩
  let p : Fin (Fintype.card I) := cand.min' ⟨t', ht'_cand⟩
  have hpt' : p ≤ t' := cand.min'_le t' ht'_cand
  have hval_p : inst.b t ≤ u p := (Finset.mem_filter.mp (cand.min'_mem ⟨t', ht'_cand⟩)).2
  have hlt_p : ∀ r : Fin (Fintype.card I), r < p → u r < inst.b t := by
    intro r hr
    by_contra hnot
    have hrmem : r ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ r, not_lt.mp hnot⟩
    exact (cand.min'_le r hrmem).not_gt hr
  let ρ := cyclicUpgradeEquiv p t' hpt'
  obtain ⟨hu'_mono, hu'_le, hρ_gt⟩ :=
    monotone_and_le_cyclicUpgradeEquiv hσ₂_mono hpt' hval_p hlt_p
  let σ₁ : Fin (Fintype.card I) ≃ I := ρ.symm.trans σ₂
  have hc₁_eq : c₁ ∘ σ₂ = fun r : Fin (Fintype.card I) ↦ if r = t' then inst.b t else u r := by
    ext r
    by_cases hrt : r = t'
    · subst r
      simp [c₁, t']
    · have hne_t : σ₂ r ≠ t := fun h ↦ hrt (by simp [t', ← h])
      simp [c₁, c₂, u, hrt, hne_t, AssignmentInstance.effCost_def]
  have hc₁_mono : Monotone (c₁ ∘ σ₁) := by
    have hcomp : c₁ ∘ σ₁ = (c₁ ∘ σ₂) ∘ ρ.symm := rfl
    rw [hcomp, hc₁_eq]
    exact hu'_mono
  have hc₁_le_c₂ : ∀ r : Fin (Fintype.card I), (c₁ ∘ σ₁) r ≤ (c₂ ∘ σ₂) r := by
    intro r
    have hcomp : (c₁ ∘ σ₁) r = (c₁ ∘ σ₂) (ρ.symm r) := rfl
    rw [hcomp, hc₁_eq]
    exact hu'_le r
  have hσ₁_s' : σ₁ s' = s := by
    change σ₂ (ρ.symm s') = s
    rw [hρ_gt s' ht's']
    exact σ₂.apply_symm_apply s
  have hσ₂_s' : σ₂ s' = s := σ₂.apply_symm_apply s
  let τ : Fin (Fintype.card I) ≃ J := (finCongr hcard).trans (Fintype.equivFin J).symm
  let inst₁ := reindexFin (withUpgraded inst (insert t A)) σ₁ τ
  let inst₂ := reindexFin (withUpgraded inst A) σ₂ τ
  have hcs' : inst₂.c s' = inst₁.c s' := by
    have hs_not_ins : s ∉ insert t A := by simp [hs, hst]
    simp [inst₁, inst₂, reindexFin, withUpgraded, hσ₁_s', hσ₂_s', hs, hs_not_ins]
  have hbs' : inst₂.b s' = inst₁.b s' := by
    simp [inst₁, inst₂, reindexFin, withUpgraded, hσ₁_s', hσ₂_s']
  have haux := cost_empty_sub_singleton_le inst₁ inst₂ rfl hc₁_mono hσ₂_mono hc₁_le_c₂ hcs' hbs'
  have h10 : inst₁.cost ∅ = inst.cost (insert t A) := by
    rw [reindexFin_cost_empty, withUpgraded_cost_empty]
  have h1s : inst₁.cost {s'} = inst.cost (insert s (insert t A)) := by
    rw [reindexFin_cost_singleton, hσ₁_s', withUpgraded_cost_singleton]
  have h20 : inst₂.cost ∅ = inst.cost A := by
    rw [reindexFin_cost_empty, withUpgraded_cost_empty]
  have h2s : inst₂.cost {s'} = inst.cost (insert s A) := by
    rw [reindexFin_cost_singleton, hσ₂_s', withUpgraded_cost_singleton]
  linarith

/-- Two-element diminishing-returns inequality for `AssignmentInstance.cost`: in any balanced
instance, for every subset `A ⊆ I` and any two distinct suppliers `s, t ∉ A`,
`cost (insert s A) + cost (insert t A) ≤ cost A + cost (insert s (insert t A))`. -/
theorem cost_insert_add_cost_insert_le {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    (A : Finset I) {s t : I} (hs : s ∉ A) (ht : t ∉ A) (hst : s ≠ t) :
    inst.cost (insert s A) + inst.cost (insert t A) ≤
      inst.cost A + inst.cost (insert s (insert t A)) := by
  rcases le_total (inst.c t) (inst.c s) with hts | hst_c
  · exact cost_insert_add_cost_insert_le_of_le inst hcard A hs ht hst hts
  · have hswap := cost_insert_add_cost_insert_le_of_le inst hcard A ht hs hst.symm hst_c
    rw [Finset.insert_comm t s A] at hswap
    linarith

/-- Local characterization of supermodularity on `Finset I` by two-element augmentations. -/
private lemma isSupermodular_finset_iff {I : Type*} [DecidableEq I] {f : Finset I → ℝ} :
    Optimization.PseudoBoolean.IsSupermodular f ↔
      ∀ (A : Finset I) {s t : I}, s ∉ A → t ∉ A → s ≠ t →
        f (insert s A) + f (insert t A) ≤ f A + f (insert s (insert t A)) := by
  refine ⟨fun hf A s t hs _ hst ↦ ?_, fun h2 ↦ ?_⟩
  · have h := hf (insert s A) (insert t A)
    have hunion : (insert s A ⊔ insert t A) = insert s (insert t A) := by
      ext x
      simp [or_left_comm]
    have hinter : (insert s A ⊓ insert t A) = A := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx, hs, hst]
    rw [hunion, hinter] at h
    linarith
  · rw [← Optimization.PseudoBoolean.isSubmodular_neg_iff, isSubmodular_iff_marginalReturn_antitone]
    intro S T hST s hsT
    have hstep : ∀ D : Finset I, Disjoint S D → s ∉ S ∪ D →
        marginalReturn (-f) s (S ∪ D) ≤ marginalReturn (-f) s S := by
      intro D
      induction D using Finset.induction_on with
      | empty => simp
      | @insert t D' htD ih =>
        intro hdisj hsSD
        rw [Finset.disjoint_insert_right] at hdisj
        rw [Finset.union_insert] at hsSD ⊢
        have htA : t ∉ S ∪ D' := by simp [hdisj.1, htD]
        have hsA : s ∉ S ∪ D' := fun h ↦ hsSD (Finset.mem_insert_of_mem h)
        have hst : s ≠ t := fun h ↦ hsSD (by simp [h])
        have hpair := h2 (S ∪ D') hsA htA hst
        have hle_step : marginalReturn (-f) s (insert t (S ∪ D')) ≤
            marginalReturn (-f) s (S ∪ D') := by
          simp only [Pi.neg_apply, marginalReturn_def]
          linarith
        exact hle_step.trans (ih hdisj.2 hsA)
    simpa only [Finset.union_sdiff_of_subset hST] using
      hstep (T \ S) Finset.disjoint_sdiff (by simpa [Finset.union_sdiff_of_subset hST] using hsT)

/-- In any balanced instance (`Fintype.card I = Fintype.card J`), the optimal assignment cost
function `inst.cost : Finset I → ℝ` is supermodular. -/
theorem isSupermodular_cost {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J) :
    Optimization.PseudoBoolean.IsSupermodular inst.cost := by
  exact isSupermodular_finset_iff.mpr fun A _ _ hs ht hst ↦
    cost_insert_add_cost_insert_le inst hcard A hs ht hst

/-- In any balanced instance (`Fintype.card I = Fintype.card J`), the negated optimal assignment
cost `X ↦ -inst.cost X` is submodular on `Finset I`. -/
theorem isSubmodular_neg_cost {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J) :
    TauCeti.IsSubmodular (fun X : Finset I ↦ -inst.cost X) := by
  exact Optimization.PseudoBoolean.isSubmodular_neg_iff.mpr (isSupermodular_cost inst hcard)

/-- In any rectangular instance (`Fintype.card J ≤ Fintype.card I`), the optimal injective
assignment cost function `inst.rectCost : Finset I → ℝ` is supermodular. -/
theorem isSupermodular_rectCost {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hcard_le : Fintype.card J ≤ Fintype.card I) :
    Optimization.PseudoBoolean.IsSupermodular inst.rectCost := by
  have heq : inst.rectCost = (inst.padCustomers hcard_le).cost :=
    funext fun A ↦ (inst.padCustomers_cost_eq hcard_le A).symm
  rw [heq]
  exact isSupermodular_cost (inst.padCustomers hcard_le) (inst.padCustomers_card_eq hcard_le)

/-- In any rectangular instance (`Fintype.card J ≤ Fintype.card I`), the negated optimal injective
assignment cost `X ↦ -inst.rectCost X` is submodular on `Finset I`. -/
theorem isSubmodular_neg_rectCost {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hcard_le : Fintype.card J ≤ Fintype.card I) :
    TauCeti.IsSubmodular (fun X : Finset I ↦ -inst.rectCost X) := by
  exact Optimization.PseudoBoolean.isSubmodular_neg_iff.mpr
    (isSupermodular_rectCost inst hcard_le)

/-- On `greedyCounterexampleInst`, `cost` is strictly supermodular (not submodular). -/
theorem not_isSubmodular_greedyCounterexample_cost :
    ¬ TauCeti.IsSubmodular greedyCounterexampleInst.cost := by
  intro hsub
  have h0 := greedyCounterexample_cost_empty
  obtain ⟨hs0, hs1, -⟩ := greedyCounterexample_singleton_costs
  have hp01 := greedyCounterexample_pair_costs.2.1
  have happ := hsub.apply ({0} : Finset (Fin 3)) {1}
  have hunion : (({0} : Finset (Fin 3)) ⊔ {1}) = {0, 1} := by decide
  have hinter : (({0} : Finset (Fin 3)) ⊓ {1}) = ∅ := by decide
  rw [hunion, hinter, hp01, h0, hs0, hs1] at happ
  norm_num at happ

end Supermodularity

end Papers.arxiv_2504_07663
