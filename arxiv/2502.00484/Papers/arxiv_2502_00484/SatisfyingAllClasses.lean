module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Gourvès, Michael Lampis, Nikolaos
   Melissinos, Aris Pagourtzis, "Satisfactory Budget Division", arXiv:2502.00484,
   https://arxiv.org/abs/2502.00484. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00484.Defs
public import Papers.arxiv_2502_00484.GuaranteedFraction
public import Papers.arxiv_2502_00484.ThreeAgents
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3: Classes of Instances Where All Agents Can Be Satisfied

This module formalizes the characterization results of Section 3 (`\label{sec:sat_all_agents}`,
`techreport.tex:646-817`, Tables 2 and 3) of Gourvès, Lampis, Melissinos, and Pagourtzis
(`arXiv:2502.00484`), building on the constructive 3-agent theorem in `ThreeAgents.lean`:

* **Section 3.1 (Table 2, `τ = m / 2`)** (`techreport.tex:650-738`):
  `allAgentsSat_half_le_three_agents`, `allAgentsSat_half_le_two_projects`,
  `exists_not_allAgentsSat_half_ge_four_three`, and the `3 × 5` illustrative matrix example
  (`techreport.tex:718-737`).
* **Instance 2** (`\label{nocover_four}`, `techreport.tex:773-782`): `noCoverFourInstance`,
  `noCoverFourInstance_isTight`, and `not_allAgentsSat_noCoverFourInstance`.
* **Proposition 2** (`\label{counter_2_4}`, `techreport.tex:785-800`):
  `allAgentsSat_allButOne_two_four` — when `τ = m - 1 = 3`, every 2-agent, 4-project instance
  admits a budget-feasible solution satisfying both agents.
* **Instance 3** (`\label{nocover_five}`, `techreport.tex:804-809`): `noCoverFiveInstance`,
  `noCoverFiveInstance_isTight`, `not_allAgentsSat_noCoverFiveInstance`, and the complete Table 3
  `iff` characterization `forall_allAgentsSat_allButOne_iff`.
* **Section 3.3 Extreme Values** (`\label{sec:extreme:classes}`, `techreport.tex:812-816`):
  `forall_allAgentsSat_all_iff` (paired with Proposition 1 `allAgentsSat_one` for `τ = 1`).
-/

public section

namespace Papers.arxiv_2502_00484

/-! ### Section 3.1: Table 2 Summary (`τ = m / 2`) and the `3 × 5` Reshuffling Example -/

/-- Table 2 complete positive summary for `n ≤ 3` (`techreport.tex:660, 670-672`): when
`τ = m / 2`, every instance with `n ≤ 3` agents and `m ≥ 1` projects admits a budget-feasible
solution satisfying all agents. -/
theorem allAgentsSat_half_le_three_agents {n m : ℕ} (hn : n ≤ 3) (hm : 0 < m)
    (I : BudgetDivisionInstance n m) :
    I.AllAgentsSat ((m : ℝ) / 2) := by
  by_cases hm2 : m ≤ 2
  · obtain ⟨x, hx, hsat⟩ := allAgentsSat_one hm I
    exact ⟨x, hx, fun i => (hsat i).of_le_threshold (by
      have : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
      linarith)⟩
  · -- Pad `I` to `3` agents with zero-demand dummy rows and apply Theorem 3.
    let I₃ : BudgetDivisionInstance 3 m :=
      { demand := fun i j => if hi : i.val < n then I.demand ⟨i.val, hi⟩ j else 0
        demand_nonneg := fun i j => by
          split_ifs with hi
          · exact I.demand_nonneg ⟨i.val, hi⟩ j
          · exact le_rfl
        sum_demand_le_one := fun i => by
          split_ifs with hi
          · exact I.sum_demand_le_one ⟨i.val, hi⟩
          · simp }
    obtain ⟨x, hx, hsat⟩ := allAgentsSat_half_three_agents (by omega) I₃
    refine ⟨x, hx, fun i => ?_⟩
    simpa [I₃, BudgetDivisionInstance.satisfies_iff_covers, i.isLt] using hsat ⟨i.val, by omega⟩

/-- Table 2 complete positive summary for `m ≤ 2` (`techreport.tex:660-661, 684`): when
`τ = m / 2` and `1 ≤ m ≤ 2`, every instance with any number `n` of agents admits a budget-feasible
solution satisfying all agents. -/
theorem allAgentsSat_half_le_two_projects {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (I : BudgetDivisionInstance n m) :
    I.AllAgentsSat ((m : ℝ) / 2) := by
  obtain ⟨x, hx, hsat⟩ := allAgentsSat_one hm1 I
  refine ⟨x, hx, fun i => (hsat i).of_le_threshold ?_⟩
  have : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
  linarith

/-- Table 2 negative extension for `n ≥ 4, m = 3` (`techreport.tex:661, 672, 772`): for every
`n ≥ 4`, there exists a tight `n`-agent, `3`-project instance admitting no budget-feasible solution
satisfying all agents when `τ = 3 / 2` (equivalently `τ = 2`). -/
theorem exists_not_allAgentsSat_half_ge_four_three {n : ℕ} (hn : 4 ≤ n) :
    ∃ I : BudgetDivisionInstance n 3, I.IsTight ∧ ¬ I.AllAgentsSat ((3 : ℝ) / 2) := by
  let I : BudgetDivisionInstance n 3 :=
    { demand := fun i => libraryInstance.demand ⟨min i.val 3, by omega⟩
      demand_nonneg := fun _ j => libraryInstance.demand_nonneg _ j
      sum_demand_le_one := fun _ => libraryInstance.sum_demand_le_one _ }
  refine ⟨I, fun _ => libraryInstance_isTight _, ?_⟩
  rintro ⟨x, hx, hsat⟩
  refine not_allAgentsSat_libraryInstance_half ⟨x, hx, fun i => ?_⟩
  have h := hsat ⟨i.val, by omega⟩
  have hmin : (⟨min i.val 3, by omega⟩ : Fin 4) = i := Fin.ext (Nat.min_eq_left (by omega))
  simpa [I, BudgetDivisionInstance.satisfies_iff_covers, hmin] using h

/-- The tight `3 × 5` illustrative instance `(1)` of Theorem 3 (`\label{mat1}`,
`techreport.tex:718-722`), in which no dictator covers both other agents and the reshuffled row
`(0.2, 0.19, 0.04, 0.16, 0.29)` of `(2)` (`\label{mat2}`, `techreport.tex:728-737`) has total sum
`0.88 ≤ 1` and satisfies all `3` agents at `τ = 5 / 2`. -/
noncomputable def threeByFiveExampleInstance : BudgetDivisionInstance 3 5 where
  demand
    | 0 => ![30 / 100, 33 / 100, 4 / 100, 16 / 100, 17 / 100]
    | 1 => ![20 / 100, 18 / 100, 28 / 100, 32 / 100, 2 / 100]
    | 2 => ![0, 19 / 100, 21 / 100, 31 / 100, 29 / 100]
  demand_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  sum_demand_le_one i := by
    have h5 : ∀ f : Fin 5 → ℝ, ∑ j : Fin 5, f j = f 0 + f 1 + f 2 + f 3 + f 4 :=
      fun f => by simp [Fin.sum_univ_succ, add_assoc]
    fin_cases i <;> rw [h5] <;> norm_num

/-- The feasible reshuffled third row `(0.2, 0.19, 0.04, 0.16, 0.29)` of matrix `(2)`
(`\label{mat2}`, `techreport.tex:728-737`). -/
noncomputable def threeByFiveExampleAlloc : Fin 5 → ℝ :=
  ![20 / 100, 19 / 100, 4 / 100, 16 / 100, 29 / 100]

/-- Verification of the `3 × 5` reshuffled solution `(0.2, 0.19, 0.04, 0.16, 0.29)` from
`techreport.tex:728-737`: it is budget-feasible with total budget `22 / 25` and satisfies all three
agents of `threeByFiveExampleInstance` at `τ = 5 / 2`. -/
theorem threeByFiveExampleInstance_reshuffled_spec :
    threeByFiveExampleInstance.IsTight ∧
      IsBudgetFeasible threeByFiveExampleAlloc ∧
      totalBudget threeByFiveExampleAlloc = 22 / 25 ∧
      threeByFiveExampleInstance.SatisfiesAll ((5 : ℝ) / 2) threeByFiveExampleAlloc := by
  classical
  have h5 : ∀ f : Fin 5 → ℝ, ∑ j : Fin 5, f j = f 0 + f 1 + f 2 + f 3 + f 4 :=
    fun f => by simp [Fin.sum_univ_succ, add_assoc]
  have hsum : totalBudget threeByFiveExampleAlloc = 22 / 25 := by
    rw [totalBudget_eq_sum, h5]
    norm_num [threeByFiveExampleAlloc]
  refine ⟨fun i => by fin_cases i <;> rw [h5] <;> norm_num [threeByFiveExampleInstance],
    ⟨fun j => by fin_cases j <;> norm_num [threeByFiveExampleAlloc], by linarith⟩,
    hsum, fun i => ?_⟩
  change Covers (((5 : ℕ) : ℝ) / 2) threeByFiveExampleAlloc (threeByFiveExampleInstance.demand i)
  rw [covers_half_iff, coverCount_eq_card_filter, Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases i <;> norm_num [threeByFiveExampleInstance, threeByFiveExampleAlloc]

/-! ### Section 3.2: All-But-One Scenario (Instance 2, Proposition 2, Instance 3, Table 3) -/

/-- Raw `3 × 4` demand matrix of **Instance 2** (`\label{nocover_four}`,
`techreport.tex:773-780`). -/
noncomputable def noCoverFourDemand : Fin 3 → Fin 4 → ℝ
  | 0 => ![1 / 10, 3 / 10, 4 / 10, 2 / 10]
  | 1 => ![2 / 10, 4 / 10, 1 / 10, 3 / 10]
  | 2 => ![4 / 10, 2 / 10, 3 / 10, 1 / 10]

/-- **Instance 2** (`\label{nocover_four}`, `techreport.tex:773-780`): a tight `3`-agent,
`4`-project instance admitting no budget-feasible solution satisfying all agents at
`τ = m - 1 = 3`. -/
noncomputable def noCoverFourInstance : BudgetDivisionInstance 3 4 where
  demand := noCoverFourDemand
  demand_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [noCoverFourDemand]
  sum_demand_le_one i := by
    fin_cases i <;> norm_num [noCoverFourDemand, Fin.sum_univ_four]

/-- Instance 2 has tight total demand `1` for every agent. -/
theorem noCoverFourInstance_isTight : noCoverFourInstance.IsTight := by
  intro i
  fin_cases i <;> norm_num [noCoverFourInstance, noCoverFourDemand, Fin.sum_univ_four]

/-- Every `(m - 1)`-covered agent skips at most one project `s : Fin m`. -/
private lemma exists_skip_of_covers_allButOne {m : ℕ} (hm : 0 < m) {x y : Fin m → ℝ}
    (h : Covers ((m : ℝ) - 1) x y) :
    ∃ s : Fin m, ∀ j : Fin m, j ≠ s → y j ≤ x j := by
  classical
  rw [covers_allButOne_iff] at h
  by_cases hemp : (Finset.univ.filter fun j : Fin m => x j < y j) = ∅
  · refine ⟨⟨0, hm⟩, fun j _ => not_lt.mp fun hlt => ?_⟩
    have : j ∈ (∅ : Finset (Fin m)) := hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
    exact Finset.notMem_empty j this
  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (le_antisymm h (Finset.one_le_card.mpr ⟨s, hs⟩))
    have hst : s = t := Finset.mem_singleton.mp (ht ▸ hs)
    have heq : (Finset.univ.filter fun j : Fin m => x j < y j) = {s} := hst ▸ ht
    refine ⟨s, fun j hne => not_lt.mp fun hlt => hne ?_⟩
    exact Finset.mem_singleton.mp (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)

/-- **Instance 2 impossibility** (`\label{nocover_four}`, `techreport.tex:772-780`, Table 3): no
budget-feasible solution satisfies all `3` agents of `noCoverFourInstance` when `τ = 4 - 1 = 3`. -/
theorem not_allAgentsSat_noCoverFourInstance :
    ¬ noCoverFourInstance.AllAgentsSat ((4 : ℝ) - 1) := by
  rintro ⟨x, ⟨hx0, hxsum⟩, hsat⟩
  have hsum : x 0 + x 1 + x 2 + x 3 ≤ 1 := by
    rw [totalBudget_eq_sum, Fin.sum_univ_four] at hxsum
    linarith
  obtain ⟨s0, hs0⟩ := exists_skip_of_covers_allButOne (by decide) (hsat 0)
  obtain ⟨s1, hs1⟩ := exists_skip_of_covers_allButOne (by decide) (hsat 1)
  obtain ⟨s2, hs2⟩ := exists_skip_of_covers_allButOne (by decide) (hsat 2)
  have n0 := hx0 0; have n1 := hx0 1; have n2 := hx0 2; have n3 := hx0 3
  fin_cases s0 <;> fin_cases s1 <;> fin_cases s2 <;>
    (have a0 := hs0 0; have a1 := hs0 1; have a2 := hs0 2; have a3 := hs0 3
     have b0 := hs1 0; have b1 := hs1 1; have b2 := hs1 2; have b3 := hs1 3
     have c0 := hs2 0; have c1 := hs2 1; have c2 := hs2 2; have c3 := hs2 3
     simp [noCoverFourInstance, noCoverFourDemand] at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
     linarith)

/-- **Proposition 2** (`\label{counter_2_4}`, `techreport.tex:785-800`, Table 3): when `τ = m - 1`
(`= 3`), every instance with `2` agents and `4` projects admits a budget-feasible solution
satisfying both agents. -/
theorem allAgentsSat_allButOne_two_four (I : BudgetDivisionInstance 2 4) :
    I.AllAgentsSat ((4 : ℝ) - 1) := by
  classical
  let a := I.demand 0
  let b := I.demand 1
  by_cases hab : Covers ((4 : ℝ) - 1) a b
  · refine ⟨a, I.demand_isBudgetFeasible 0, fun i => ?_⟩
    fin_cases i
    · exact I.satisfies_self (by norm_num) 0
    · exact hab
  · by_cases hba : Covers ((4 : ℝ) - 1) b a
    · refine ⟨b, I.demand_isBudgetFeasible 1, fun i => ?_⟩
      fin_cases i
      · exact hba
      · exact I.satisfies_self (by norm_num) 1
    · -- Neither `a` nor `b` covers the other at `τ = 3`, so `|{a > b}| = |{b > a}| = 2`.
      let A : Finset (Fin 4) := Finset.univ.filter fun j : Fin 4 => b j < a j
      let B : Finset (Fin 4) := Finset.univ.filter fun j : Fin 4 => a j < b j
      have hab' : ¬ (Finset.univ.filter fun j : Fin 4 => a j < b j).card ≤ 1 := by
        change ¬ Covers (((4 : ℕ) : ℝ) - 1) a b at hab
        rwa [covers_allButOne_iff] at hab
      have hba' : ¬ (Finset.univ.filter fun j : Fin 4 => b j < a j).card ≤ 1 := by
        change ¬ Covers (((4 : ℕ) : ℝ) - 1) b a at hba
        rwa [covers_allButOne_iff] at hba
      have hA_ge : 2 ≤ A.card := by dsimp [A]; omega
      have hB_ge : 2 ≤ B.card := by dsimp [B]; omega
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hsum_card : A.card + B.card ≤ 4 := by
        calc
          A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
          _ = 4 := by simp
      have hA_eq : A.card = 2 := by omega
      have hB_eq : B.card = 2 := by omega
      have hunion : A ∪ B = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_union_of_disjoint hdisj, hA_eq, hB_eq]; simp)
      obtain ⟨j₁, j₂, hj₁₂, hA_pair⟩ := Finset.card_eq_two.mp hA_eq
      obtain ⟨j₃, j₄, hj₃₄, hB_pair⟩ := Finset.card_eq_two.mp hB_eq
      have ha1 : b j₁ < a j₁ := (Finset.mem_filter.mp (hA_pair ▸ by simp : j₁ ∈ A)).2
      have ha2 : b j₂ < a j₂ := (Finset.mem_filter.mp (hA_pair ▸ by simp : j₂ ∈ A)).2
      have hb3 : a j₃ < b j₃ := (Finset.mem_filter.mp (hB_pair ▸ by simp : j₃ ∈ B)).2
      have hb4 : a j₄ < b j₄ := (Finset.mem_filter.mp (hB_pair ▸ by simp : j₄ ∈ B)).2
      -- Construct `(a₁, b₂, b₃, a₄)` and `(b₁, a₂, a₃, b₄)` (`techreport.tex:795-799`).
      let x : Fin 4 → ℝ := fun j => if j = j₁ ∨ j = j₄ then a j else b j
      let y : Fin 4 → ℝ := fun j => if j = j₁ ∨ j = j₄ then b j else a j
      have hpoint_sum : ∀ j : Fin 4, x j + y j = a j + b j := by
        intro j; dsimp [x, y]; split_ifs <;> ring
      have htot : totalBudget x + totalBudget y ≤ 2 := by
        rw [totalBudget_eq_sum, totalBudget_eq_sum, ← Finset.sum_add_distrib]
        simp_rw [hpoint_sum]
        rw [Finset.sum_add_distrib]
        linarith [I.sum_demand_le_one 0, I.sum_demand_le_one 1]
      have hx_alloc : IsAllocation x := fun j => by
        dsimp [x]; split_ifs; exacts [I.demand_nonneg 0 j, I.demand_nonneg 1 j]
      have hy_alloc : IsAllocation y := fun j => by
        dsimp [y]; split_ifs; exacts [I.demand_nonneg 1 j, I.demand_nonneg 0 j]
      have hmem4 : ∀ j : Fin 4, j = j₁ ∨ j = j₂ ∨ j = j₃ ∨ j = j₄ := by
        intro j
        have hj : j ∈ A ∪ B := by simp [hunion]
        rw [hA_pair, hB_pair] at hj
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
        tauto
      have hdisj_elem : ∀ u ∈ A, ∀ v ∈ B, u ≠ v :=
        fun u hu v hv heq => Finset.disjoint_left.mp hdisj hu (heq ▸ hv)
      have h13 : j₁ ≠ j₃ := hdisj_elem j₁ (hA_pair ▸ by simp) j₃ (hB_pair ▸ by simp)
      have h24 : j₂ ≠ j₄ := hdisj_elem j₂ (hA_pair ▸ by simp) j₄ (hB_pair ▸ by simp)
      have hx_sat : I.SatisfiesAll ((4 : ℝ) - 1) x := by
        intro i
        change Covers (((4 : ℕ) : ℝ) - 1) x (I.demand i)
        rw [covers_allButOne_iff]
        fin_cases i
        · refine le_trans (Finset.card_le_card (t := {j₂}) ?_) (by simp)
          intro j hj
          have hlt : x j < a j := (Finset.mem_filter.mp hj).2
          rcases hmem4 j with rfl | rfl | rfl | rfl
          · simp [x] at hlt
          · simp
          · simp [x, h13.symm, hj₃₄] at hlt; linarith
          · simp [x] at hlt
        · refine le_trans (Finset.card_le_card (t := {j₄}) ?_) (by simp)
          intro j hj
          have hlt : x j < b j := (Finset.mem_filter.mp hj).2
          rcases hmem4 j with rfl | rfl | rfl | rfl
          · simp [x] at hlt; linarith
          · simp [x, hj₁₂.symm, h24] at hlt
          · simp [x, h13.symm, hj₃₄] at hlt
          · simp
      have hy_sat : I.SatisfiesAll ((4 : ℝ) - 1) y := by
        intro i
        change Covers (((4 : ℕ) : ℝ) - 1) y (I.demand i)
        rw [covers_allButOne_iff]
        fin_cases i
        · refine le_trans (Finset.card_le_card (t := {j₁}) ?_) (by simp)
          intro j hj
          have hlt : y j < a j := (Finset.mem_filter.mp hj).2
          rcases hmem4 j with rfl | rfl | rfl | rfl
          · simp
          · simp [y, hj₁₂.symm, h24] at hlt
          · simp [y, h13.symm, hj₃₄] at hlt
          · simp [y] at hlt; linarith
        · refine le_trans (Finset.card_le_card (t := {j₃}) ?_) (by simp)
          intro j hj
          have hlt : y j < b j := (Finset.mem_filter.mp hj).2
          rcases hmem4 j with rfl | rfl | rfl | rfl
          · simp [y] at hlt
          · simp [y, hj₁₂.symm, h24] at hlt; linarith
          · simp
          · simp [y] at hlt
      by_cases hxb : totalBudget x ≤ 1
      · exact ⟨x, ⟨hx_alloc, hxb⟩, hx_sat⟩
      · exact ⟨y, ⟨hy_alloc, by linarith⟩, hy_sat⟩

/-- Raw `2 × 5` demand matrix of **Instance 3** (`\label{nocover_five}`,
`techreport.tex:804-809`). -/
noncomputable def noCoverFiveDemand : Fin 2 → Fin 5 → ℝ
  | 0 => ![32 / 100, 32 / 100, 32 / 100, 2 / 100, 2 / 100]
  | 1 => ![5 / 100, 5 / 100, 5 / 100, 425 / 1000, 425 / 1000]

/-- **Instance 3** (`\label{nocover_five}`, `techreport.tex:804-809`): a tight `2`-agent,
`5`-project instance showing Proposition 2 does not extend to `m = 5` projects. -/
noncomputable def noCoverFiveInstance : BudgetDivisionInstance 2 5 where
  demand := noCoverFiveDemand
  demand_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [noCoverFiveDemand]
  sum_demand_le_one i := by
    have h5 : ∀ f : Fin 5 → ℝ, ∑ j : Fin 5, f j = f 0 + f 1 + f 2 + f 3 + f 4 :=
      fun f => by simp [Fin.sum_univ_succ, add_assoc]
    fin_cases i <;> rw [h5] <;> norm_num [noCoverFiveDemand]

/-- Instance 3 has tight total demand `1` for both agents. -/
theorem noCoverFiveInstance_isTight : noCoverFiveInstance.IsTight := by
  have h5 : ∀ f : Fin 5 → ℝ, ∑ j : Fin 5, f j = f 0 + f 1 + f 2 + f 3 + f 4 :=
    fun f => by simp [Fin.sum_univ_succ, add_assoc]
  intro i
  fin_cases i <;> rw [h5] <;> norm_num [noCoverFiveInstance, noCoverFiveDemand]

/-- **Instance 3 impossibility** (`\label{nocover_five}`, `techreport.tex:801-809`, Table 3): no
budget-feasible solution satisfies both agents of `noCoverFiveInstance` when `τ = 5 - 1 = 4`. -/
theorem not_allAgentsSat_noCoverFiveInstance :
    ¬ noCoverFiveInstance.AllAgentsSat ((5 : ℝ) - 1) := by
  rintro ⟨x, ⟨hx0, hxsum⟩, hsat⟩
  have hsum : x 0 + x 1 + x 2 + x 3 + x 4 ≤ 1 := by
    rw [totalBudget_eq_sum] at hxsum
    have h5 : ∑ j : Fin 5, x j = x 0 + x 1 + x 2 + x 3 + x 4 := by
      simp [Fin.sum_univ_succ, add_assoc]
    linarith
  obtain ⟨s0, hs0⟩ := exists_skip_of_covers_allButOne (by decide) (hsat 0)
  obtain ⟨s1, hs1⟩ := exists_skip_of_covers_allButOne (by decide) (hsat 1)
  have n0 := hx0 0; have n1 := hx0 1; have n2 := hx0 2; have n3 := hx0 3; have n4 := hx0 4
  fin_cases s0 <;> fin_cases s1 <;>
    (have a0 := hs0 0; have a1 := hs0 1; have a2 := hs0 2; have a3 := hs0 3; have a4 := hs0 4
     have b0 := hs1 0; have b1 := hs1 1; have b2 := hs1 2; have b3 := hs1 3; have b4 := hs1 4
     simp [noCoverFiveInstance, noCoverFiveDemand] at a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
     linarith)

/-- Monotonicity of `τ = m - 1` counterexamples in `(n, m)` (`techreport.tex:772, 782`): padding a
tight `(n₀, m₀)` counterexample by duplicating row `0` and adding zero-demand columns yields a
tight `(n, m)` counterexample for all `n ≥ n₀, m ≥ m₀`. -/
private lemma lift_not_allAgentsSat_allButOne {n₀ m₀ n m : ℕ} (hn₀ : 0 < n₀)
    (hn : n₀ ≤ n) (hm : m₀ ≤ m) {I₀ : BudgetDivisionInstance n₀ m₀} (ht₀ : I₀.IsTight)
    (hnot : ¬ I₀.AllAgentsSat ((m₀ : ℝ) - 1)) :
    ∃ I : BudgetDivisionInstance n m, I.IsTight ∧ ¬ I.AllAgentsSat ((m : ℝ) - 1) := by
  let rowMap : Fin n → Fin n₀ := fun i => if hi : i.val < n₀ then ⟨i.val, hi⟩ else ⟨0, hn₀⟩
  let emb : Fin m₀ ↪ Fin m :=
    ⟨fun j₀ => ⟨j₀.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let I : BudgetDivisionInstance n m :=
    { demand := fun i j => if hj : j.val < m₀ then I₀.demand (rowMap i) ⟨j.val, hj⟩ else 0
      demand_nonneg := fun _ j => by
        split_ifs with hj
        · exact I₀.demand_nonneg _ _
        · exact le_rfl
      sum_demand_le_one := fun i => by
        have hsum :
            (∑ j : Fin m, if hj : j.val < m₀ then I₀.demand (rowMap i) ⟨j.val, hj⟩ else 0) =
              ∑ j₀ : Fin m₀, I₀.demand (rowMap i) j₀ := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun j₀ _ => by
              change (if hj : j₀.val < m₀ then I₀.demand (rowMap i) ⟨j₀.val, hj⟩ else 0) = _
              rw [dite_eq_left j₀.isLt]
          · intro j _ hj_not
            have hge : ¬ j.val < m₀ := fun hlt =>
              hj_not (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)
            exact dite_eq_right hge
        rw [hsum, ht₀ (rowMap i)] }
  have htight : I.IsTight := by
    intro i
    apply le_antisymm (I.sum_demand_le_one i)
    calc
      (1 : ℝ) = ∑ j₀ : Fin m₀, I₀.demand (rowMap i) j₀ := (ht₀ (rowMap i)).symm
      _ = ∑ j ∈ Finset.univ.map emb, I.demand i j := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun j₀ _ => by
          change _ = if hj : j₀.val < m₀ then I₀.demand (rowMap i) ⟨j₀.val, hj⟩ else 0
          rw [dite_eq_left j₀.isLt]
      _ ≤ ∑ j : Fin m, I.demand i j := Finset.sum_le_univ_sum_of_nonneg fun j => I.demand_nonneg i j
  refine ⟨I, htight, ?_⟩
  rintro ⟨x, hx, hsat⟩
  classical
  let x₀ : Fin m₀ → ℝ := fun j₀ => x (emb j₀)
  have hx₀ : IsBudgetFeasible x₀ := by
    refine ⟨fun j₀ => hx.1 (emb j₀), ?_⟩
    calc
      totalBudget x₀ = ∑ j ∈ Finset.univ.map emb, x j := by
        rw [totalBudget_eq_sum, Finset.sum_map]
      _ ≤ ∑ j : Fin m, x j := Finset.sum_le_univ_sum_of_nonneg fun j => hx.1 j
      _ = totalBudget x := (totalBudget_eq_sum x).symm
      _ ≤ 1 := hx.2
  refine hnot ⟨x₀, hx₀, fun i₀ => ?_⟩
  rw [BudgetDivisionInstance.satisfies_iff_covers, covers_allButOne_iff]
  have hi := hsat ⟨i₀.val, by omega⟩
  rw [BudgetDivisionInstance.satisfies_iff_covers, covers_allButOne_iff] at hi
  have hsub :
      (Finset.univ.filter fun j₀ : Fin m₀ => x₀ j₀ < I₀.demand i₀ j₀).map emb ⊆
        Finset.univ.filter (fun j : Fin m => x j < I.demand ⟨i₀.val, by omega⟩ j) := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨j₀, hj₀, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hlt : x (emb j₀) < I₀.demand i₀ j₀ := (Finset.mem_filter.mp hj₀).2
    have hrow : rowMap ⟨i₀.val, by omega⟩ = i₀ := dite_eq_left i₀.isLt
    change x (emb j₀) <
      if hj : j₀.val < m₀ then I₀.demand (rowMap ⟨i₀.val, by omega⟩) ⟨j₀.val, hj⟩ else 0
    rw [dite_eq_left j₀.isLt, hrow]
    exact hlt
  exact (Finset.card_map emb).symm.le.trans ((Finset.card_le_card hsub).trans hi)

/-- **Complete Table 3 characterization** (`\label{tab_ABO}`, `techreport.tex:754-810`): for all
`n ≥ 1` and `m ≥ 2`, every `I : BudgetDivisionInstance n m` admits a budget-feasible solution
satisfying all agents when `τ = m - 1` if and only if
`n = 1 ∨ m = 2 ∨ (m = 3 ∧ n ≤ 3) ∨ (m = 4 ∧ n = 2)`. -/
theorem forall_allAgentsSat_allButOne_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (∀ I : BudgetDivisionInstance n m, I.AllAgentsSat ((m : ℝ) - 1)) ↔
      n = 1 ∨ m = 2 ∨ (m = 3 ∧ n ≤ 3) ∨ (m = 4 ∧ n = 2) := by
  constructor
  · intro hall
    by_contra hbad
    have hcases : (4 ≤ n ∧ 3 ≤ m) ∨ (3 ≤ n ∧ 4 ≤ m) ∨ (2 ≤ n ∧ 5 ≤ m) := by omega
    rcases hcases with ⟨hn4, hm3⟩ | ⟨hn3, hm4⟩ | ⟨hn2, hm5⟩
    · have hlib : ¬ libraryInstance.AllAgentsSat (((3 : ℕ) : ℝ) - 1) := by
        rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]
        exact not_allAgentsSat_libraryInstance
      obtain ⟨I, _, hnot⟩ := lift_not_allAgentsSat_allButOne (by decide) hn4 hm3
        libraryInstance_isTight hlib
      exact hnot (hall I)
    · have h4 : ¬ noCoverFourInstance.AllAgentsSat (((4 : ℕ) : ℝ) - 1) := by
        simpa using not_allAgentsSat_noCoverFourInstance
      obtain ⟨I, _, hnot⟩ := lift_not_allAgentsSat_allButOne (by decide) hn3 hm4
        noCoverFourInstance_isTight h4
      exact hnot (hall I)
    · have h5 : ¬ noCoverFiveInstance.AllAgentsSat (((5 : ℕ) : ℝ) - 1) := by
        simpa using not_allAgentsSat_noCoverFiveInstance
      obtain ⟨I, _, hnot⟩ := lift_not_allAgentsSat_allButOne (by decide) hn2 hm5
        noCoverFiveInstance_isTight h5
      exact hnot (hall I)
  · intro hgood I
    rcases hgood with rfl | rfl | ⟨rfl, hn3⟩ | ⟨rfl, rfl⟩
    · exact ⟨I.demand 0, I.demand_isBudgetFeasible 0, fun i => by
        fin_cases i; exact I.satisfies_self (by linarith) 0⟩
    · rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]
      exact allAgentsSat_one (by decide) I
    · rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]
      obtain ⟨x, hx, hsat⟩ := allAgentsSat_half_le_three_agents hn3 (by decide) I
      refine ⟨x, hx, fun i => ?_⟩
      have hi : Covers ((3 : ℝ) / 2) x (I.demand i) := by
        have h := hsat i; rw [BudgetDivisionInstance.satisfies_iff_covers] at h; simpa using h
      exact covers_three_halves_iff.mp hi
    · simpa using allAgentsSat_allButOne_two_four I

/-! ### Section 3.3: Extreme Threshold Characterization (`τ = m`) -/

/-- Section 3.3 characterization for `τ = m` (`\label{sec:extreme:classes}`,
`techreport.tex:813-816`): every `I : BudgetDivisionInstance n m` admits a budget-feasible solution
satisfying all agents at threshold `τ = m` if and only if `n ≤ 1 ∨ m ≤ 1`. -/
theorem forall_allAgentsSat_all_iff (n m : ℕ) :
    (∀ I : BudgetDivisionInstance n m, I.AllAgentsSat (m : ℝ)) ↔ n ≤ 1 ∨ m ≤ 1 := by
  constructor
  · intro hall
    by_contra h
    have hn : 2 ≤ n := by omega
    have hm : 2 ≤ m := by omega
    obtain ⟨x, hx, hsat⟩ := hall (allProjectsDistinctInstance n m hm)
    have hle1 := allProjectsDistinctInstance_satisfiedCount_le_one (n := n) hm hx
    have heq :=
      ((allProjectsDistinctInstance n m hm).satisfiesAll_iff_satisfiedCount_eq _ _).mp hsat
    omega
  · intro h I
    rcases h with hn | hm
    · by_cases hn0 : n = 0
      · subst hn0
        exact ⟨0, isBudgetFeasible_zero m, fun i => Fin.elim0 i⟩
      · have hn1 : n = 1 := by omega
        subst hn1
        exact ⟨I.demand 0, I.demand_isBudgetFeasible 0,
          fun i => by fin_cases i; exact I.satisfies_self le_rfl 0⟩
    · by_cases hm0 : m = 0
      · subst hm0
        exact ⟨0, isBudgetFeasible_zero 0, fun i => covers_all_iff.mpr fun j => Fin.elim0 j⟩
      · have hm1 : m = 1 := by omega
        subst hm1
        exact ⟨fun _ => 1, ⟨fun _ => by norm_num, by simp [totalBudget_eq_sum]⟩,
          fun i => covers_all_iff.mpr fun j => I.demand_le_one i j⟩

end Papers.arxiv_2502_00484
