module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Rajibul Islam, Suman Banerjee,
   "Multi-product Influence Maximization in Billboard Advertisement", arXiv:2510.09050,
   https://arxiv.org/abs/2510.09050. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2510_09050.ContinuousGreedy
public import Papers.arxiv_2510_09050.Defs
public import Papers.arxiv_2510_09050.DisjointSampling
public import Papers.arxiv_2510_09050.MultiSubmodularCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case-2 Refutation of Theorem `Th:Sample` (`main.tex:320-338`) and Joint Non-Vacuity Witnesses

Provides formal, standard-Lean-axioms disproofs of **Theorem `Th:Sample`** (`main.tex:320-322`)
and its intermediate concentration claim **Equation `InEq:Hoeefding`** (`main.tex:325-327`) from
Dildar Ali, Rajibul Islam, and Suman Banerjee, *Multi-product Influence Maximization in Billboard
Advertisement* (`arXiv:2510.09050`), together with unconditional non-degenerate joint-hypothesis
non-vacuity witnesses for all headline theorems.

## Why Theorem `Th:Sample` is irreparably false

The proof of `Th:Sample` (`main.tex:323-338`) applies Hoeffding's inequality — which bounds
deviations of a **sample mean** around the **population mean** — to the **sample minimum**
`W^A` around the **global minimum** `W*`, and places the random quantity `W^A` inside the
deterministic sample-size threshold. We refute `Th:Sample` and `InEq:Hoeefding` on concrete,
non-degenerate `BillboardAdvertisement` instances satisfying every standing and local hypothesis
in two independent settings:

1. `refute_theorem_sample_algo3`: under literal Algorithm 3 (`Algo:3`) permutation sampling on a
   `3`-slot, `2`-product, `2`-user instance (`W* = 2`, `w(BS) = 12`), Algorithm 3 deterministically
   returns cost `W^A = 11` for every permutation `(p, q)`, so `Pr[|W* - W^A| < ε · W*] = 0 < 1 - δ`
   for `ε = δ = 1/2` and sample size `m = 150` exceeding both the `W^A`- and `W*`-thresholds.
2. `refute_theorem_sample_uniform_feasible`: even under ideal uniform i.i.d. sampling over the
   entire set `M` of all feasible disjoint solutions on a `12`-slot, `2`-product, `2`-user,
   `3`-location unit-cost instance (`W* = 2`, `w(BS) = 12`, `|M| ≥ 3^10 = 59049`), for
   `ε = 1/4`, `δ = 1/2`, and `m = 600` exceeding the threshold pointwise for every sample outcome,
   `Pr[|W* - W^A| < ε · W*] ≤ 600 / 59049 < 1/2 = 1 - δ`.

## Main results

* `refute_theorem_sample_algo3`: refutes `Th:Sample` and `InEq:Hoeefding` for Algorithm 3.
* `refute_theorem_sample_uniform_feasible`: refutes `Th:Sample` and `InEq:Hoeefding` for uniform
  i.i.d. sampling over all feasible disjoint solutions.
* `nonvacuity_headline_theorems`: unconditional non-degenerate joint-hypothesis witness confirming
  non-vacuity of the standing hypotheses and all positive headline theorems.
-/

public section

open Cslib.Algorithms.Lean.Submodular

namespace Papers.arxiv_2510_09050

/-! ## Elementary Analytic Helpers -/

private theorem log_four_lt_two : Real.log (4 : ℝ) < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have h2 : (1 : ℝ) + 1 / 2 ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by linarith : (3 / 2 : ℝ) ≤ Real.exp (1 / 2)) 2
    rw [← Real.exp_nat_mul] at hsq
    have hm : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [hm] at hsq
    linarith
  have hsq : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at hsq
  have hm : ((2 : ℕ) : ℝ) * 1 = 2 := by norm_num
  rw [hm] at hsq
  linarith

private theorem two_mul_exp_neg_lt_half {x : ℝ} (hx : 2 ≤ x) :
    2 * Real.exp (-x) < 1 / 2 := by
  have h4 : Real.log (4 : ℝ) < x := log_four_lt_two.trans_le hx
  have hexp : (4 : ℝ) < Real.exp x := by
    have := Real.exp_lt_exp.mpr h4
    rwa [Real.exp_log (by norm_num)] at this
  rw [Real.exp_neg]
  have hinv : (Real.exp x)⁻¹ < (4 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos x) (by norm_num)).mpr hexp
  linarith

/-! ## Disproof 1: Refutation of `Th:Sample` and `InEq:Hoeefding` for Algorithm 3 -/

section Algo3Refutation

/-- Non-degenerate `3`-slot, `2`-product, `2`-user, `2`-location billboard advertisement instance
used to refute `Th:Sample` and `InEq:Hoeefding` for Algorithm 3 (`main.tex:320-338`). -/
def algo3CounterexampleBA : BillboardAdvertisement (Fin 3) (Fin 2) (Fin 2) (Fin 2) where
  slots := Finset.univ
  users := Finset.univ
  products := Finset.univ
  slotLoc := fun s => if s = 2 then 1 else 0
  slotSize := fun s => if s = 1 then 1 else 2
  userLocAt := fun u _ => u
  relevantUsers := fun j => {j}
  relevantUsers_subset := fun _ => Finset.subset_univ _
  slotSize_nonneg := fun s _ => by fin_cases s <;> norm_num
  cost := fun s => if s = 0 then 10 else 1
  cost_pos := fun s _ => by fin_cases s <;> norm_num

/-- Product budgets for `algo3CounterexampleBA`: each product has budget `10`. -/
def algo3CounterexampleBudget : Fin 2 → ℝ := fun _ => 10

/-- Product demands for `algo3CounterexampleBA`: `σ_0 = 1/2`, `σ_1 = 1`. -/
noncomputable def algo3CounterexampleDemand : Fin 2 → ℝ := fun j => if j = 0 then 1 / 2 else 1

/-- Optimal feasible disjoint allocation `S* = ({1}, {2})` of cost `2`. -/
def algo3CounterexampleOpt : Fin 2 → Finset (Fin 3) := fun j => if j = 0 then {1} else {2}

/-- Suboptimal allocation `S^A = ({0}, {2})` of cost `11` produced by Algorithm 3 on every
permutation. -/
def algo3CounterexampleOut : Fin 2 → Finset (Fin 3) := fun j => if j = 0 then {0} else {2}

/-- Product order list `[p 0, p 1]` induced by `p : Equiv.Perm (Fin 2)`. -/
def prodPermList (p : Equiv.Perm (Fin 2)) : List (Fin 2) := [p 0, p 1]

/-- Slot order list `[q 0, q 1, q 2]` induced by `q : Equiv.Perm (Fin 3)`. -/
def slotPermList (q : Equiv.Perm (Fin 3)) : List (Fin 3) := [q 0, q 1, q 2]

private theorem algo3Counterexample_maxSlotSize : maxSlotSize algo3CounterexampleBA = 2 := by
  rw [maxSlotSize_eq_sup' algo3CounterexampleBA Finset.univ_nonempty]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun s _ => ?_
    fin_cases s <;> norm_num [algo3CounterexampleBA]
  · have h0 := Finset.le_sup' algo3CounterexampleBA.slotSize (Finset.mem_univ (0 : Fin 3))
    have hval : (2 : ℝ) = algo3CounterexampleBA.slotSize 0 := by simp [algo3CounterexampleBA]
    exact hval.le.trans h0

private theorem algo3Counterexample_prob_0_0 : influenceProb algo3CounterexampleBA 0 0 = 1 := by
  have hloc : algo3CounterexampleBA.userLocAt 0 0 = algo3CounterexampleBA.slotLoc 0 := rfl
  rw [influenceProb_of_loc_eq algo3CounterexampleBA (Finset.mem_univ 0) hloc,
    algo3Counterexample_maxSlotSize]
  norm_num [algo3CounterexampleBA]

private theorem algo3Counterexample_prob_1_0 : influenceProb algo3CounterexampleBA 1 0 = 1 / 2 := by
  have hloc : algo3CounterexampleBA.userLocAt 0 1 = algo3CounterexampleBA.slotLoc 1 := rfl
  rw [influenceProb_of_loc_eq algo3CounterexampleBA (Finset.mem_univ 1) hloc,
    algo3Counterexample_maxSlotSize]
  norm_num [algo3CounterexampleBA]

private theorem algo3Counterexample_prob_2_0 : influenceProb algo3CounterexampleBA 2 0 = 0 := by
  rw [influenceProb_of_loc_ne algo3CounterexampleBA]
  decide

private theorem algo3Counterexample_prob_0_1 : influenceProb algo3CounterexampleBA 0 1 = 0 := by
  rw [influenceProb_of_loc_ne algo3CounterexampleBA]
  decide

private theorem algo3Counterexample_prob_1_1 : influenceProb algo3CounterexampleBA 1 1 = 0 := by
  rw [influenceProb_of_loc_ne algo3CounterexampleBA]
  decide

private theorem algo3Counterexample_prob_2_1 : influenceProb algo3CounterexampleBA 2 1 = 1 := by
  have hloc : algo3CounterexampleBA.userLocAt 1 2 = algo3CounterexampleBA.slotLoc 2 := rfl
  rw [influenceProb_of_loc_eq algo3CounterexampleBA (Finset.mem_univ 2) hloc,
    algo3Counterexample_maxSlotSize]
  norm_num [algo3CounterexampleBA]

private theorem algo3Counterexample_inf_0 (s : Fin 3) :
    productInfluence algo3CounterexampleBA 0 {s} =
      if s = 0 then 1 else if s = 1 then 1 / 2 else 0 := by
  rw [productInfluence_singleton]
  have hrel : algo3CounterexampleBA.relevantUsers 0 = {0} := rfl
  rw [hrel, Finset.sum_singleton]
  fin_cases s
  · simpa using algo3Counterexample_prob_0_0
  · simpa using algo3Counterexample_prob_1_0
  · simpa using algo3Counterexample_prob_2_0

private theorem algo3Counterexample_inf_1 (s : Fin 3) :
    productInfluence algo3CounterexampleBA 1 {s} = if s = 2 then 1 else 0 := by
  rw [productInfluence_singleton]
  have hrel : algo3CounterexampleBA.relevantUsers 1 = {1} := rfl
  rw [hrel, Finset.sum_singleton]
  fin_cases s
  · simpa using algo3Counterexample_prob_0_1
  · simpa using algo3Counterexample_prob_1_1
  · simpa using algo3Counterexample_prob_2_1

/-- `algo3CounterexampleOpt` is feasible, has cost `2`, and achieves the global minimum cost
over all feasible disjoint solutions (`W* = 2`). -/
theorem algo3Counterexample_opt_spec :
    IsDisjointBudgetFeasible algo3CounterexampleBA algo3CounterexampleBudget
      algo3CounterexampleDemand algo3CounterexampleOpt ∧
    disjointSolutionCost algo3CounterexampleBA.products algo3CounterexampleBA.cost
      algo3CounterexampleOpt = 2 ∧
    modularSum algo3CounterexampleBA.cost algo3CounterexampleBA.slots = 12 ∧
    ∀ S : Fin 2 → Finset (Fin 3),
      IsDisjointBudgetFeasible algo3CounterexampleBA algo3CounterexampleBudget
        algo3CounterexampleDemand S →
      2 ≤ disjointSolutionCost algo3CounterexampleBA.products algo3CounterexampleBA.cost S := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isDisjointBudgetFeasible_iff]
    refine ⟨fun _ _ => Finset.subset_univ _, fun j _ => ?_, fun i _ j _ hij => ?_, fun j _ => ?_⟩
    · fin_cases j <;> simp [algo3CounterexampleOpt, algo3CounterexampleBudget,
        algo3CounterexampleBA, modularSum]
    · fin_cases i <;> fin_cases j <;> simp [algo3CounterexampleOpt] at hij ⊢
    · fin_cases j
      · change (1 / 2 : ℝ) ≤ productInfluence algo3CounterexampleBA 0 {1}
        rw [algo3Counterexample_inf_0 1]; norm_num
      · change (1 : ℝ) ≤ productInfluence algo3CounterexampleBA 1 {2}
        rw [algo3Counterexample_inf_1 2]; norm_num
  · rw [disjointSolutionCost_eq_sum]
    · change ∑ j : Fin 2, modularSum algo3CounterexampleBA.cost (algo3CounterexampleOpt j) = 2
      rw [Fin.sum_univ_two]
      simp [algo3CounterexampleOpt, algo3CounterexampleBA, modularSum]
      norm_num
    · intro i _ j _ hij
      fin_cases i <;> fin_cases j <;> simp [algo3CounterexampleOpt] at hij ⊢
  · unfold modularSum
    change ∑ s : Fin 3, algo3CounterexampleBA.cost s = 12
    rw [Fin.sum_univ_three]
    norm_num [algo3CounterexampleBA]
  · intro S hS
    rw [isDisjointBudgetFeasible_iff] at hS
    have hne0 : (S 0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have hcov := hS.2.2.2 0 (Finset.mem_univ 0)
      rw [h0, productInfluence_empty] at hcov
      norm_num [algo3CounterexampleDemand] at hcov
    have hne1 : (S 1).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h1
      have hcov := hS.2.2.2 1 (Finset.mem_univ 1)
      rw [h1, productInfluence_empty] at hcov
      norm_num [algo3CounterexampleDemand] at hcov
    obtain ⟨a, ha⟩ := hne0
    obtain ⟨b, hb⟩ := hne1
    have hge1 : ∀ s : Fin 3, (1 : ℝ) ≤ algo3CounterexampleBA.cost s := fun s => by
      fin_cases s <;> norm_num [algo3CounterexampleBA]
    rw [disjointSolutionCost_eq_sum hS.2.2.1]
    change ∑ j : Fin 2, modularSum algo3CounterexampleBA.cost (S j) ≥ 2
    rw [Fin.sum_univ_two]
    have h0 : 1 ≤ modularSum algo3CounterexampleBA.cost (S 0) := by
      unfold modularSum
      calc
        (1 : ℝ) ≤ algo3CounterexampleBA.cost a := hge1 a
        _ = ∑ s ∈ ({a} : Finset (Fin 3)), algo3CounterexampleBA.cost s := by simp
        _ ≤ ∑ s ∈ S 0, algo3CounterexampleBA.cost s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr ha)
            fun s _ _ => (algo3CounterexampleBA.cost_pos s (Finset.mem_univ s)).le
    have h1 : 1 ≤ modularSum algo3CounterexampleBA.cost (S 1) := by
      unfold modularSum
      calc
        (1 : ℝ) ≤ algo3CounterexampleBA.cost b := hge1 b
        _ = ∑ s ∈ ({b} : Finset (Fin 3)), algo3CounterexampleBA.cost s := by simp
        _ ≤ ∑ s ∈ S 1, algo3CounterexampleBA.cost s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hb)
            fun s _ _ => (algo3CounterexampleBA.cost_pos s (Finset.mem_univ s)).le
    linarith

private theorem slotPermList_mem (q : Equiv.Perm (Fin 3)) (s : Fin 3) : s ∈ slotPermList q := by
  have h : q (q.symm s) = s := q.apply_symm_apply s
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, q.symm s = k := ⟨q.symm s, rfl⟩
  rw [hk] at h
  fin_cases k <;> simp [← h, slotPermList]

private theorem algo3Counterexample_loop_prod0 (q : Equiv.Perm (Fin 3)) {used : Finset (Fin 3)}
    (h0not : (0 : Fin 3) ∉ used) :
    algo3ProductLoop (productInfluence algo3CounterexampleBA 0) algo3CounterexampleBA.cost
      (algo3CounterexampleDemand 0) (slotPermList q) (slotPermList q).length ∅ used
      (algo3CounterexampleBudget 0) = ({0}, insert 0 used, 1) := by
  have hpick :
      algo3PickBest (productInfluence algo3CounterexampleBA 0) algo3CounterexampleBA.cost
        ∅ used (algo3CounterexampleBudget 0) (slotPermList q) = some 0 := by
    refine algo3PickBest_eq_some_of_unique_max (slotPermList_mem q 0) h0not (by
      norm_num [algo3CounterexampleBA, algo3CounterexampleBudget]) ?_
    intro s _ _ _ hne
    rw [marginalGain_empty_of_map_empty (productInfluence_empty _ _),
      marginalGain_empty_of_map_empty (productInfluence_empty _ _),
      algo3Counterexample_inf_0 s, algo3Counterexample_inf_0 0]
    fin_cases s
    · exact absurd rfl hne
    · norm_num
    · norm_num
  have hlen : (slotPermList q).length = 3 := rfl
  rw [hlen]
  have hstep := algo3ProductLoop_succ_some (productInfluence algo3CounterexampleBA 0)
    algo3CounterexampleBA.cost (algo3CounterexampleDemand 0) (slotPermList q) 2 ∅ used
    (algo3CounterexampleBudget 0) (by norm_num [algo3CounterexampleBudget])
    (by rw [productInfluence_empty]; norm_num [algo3CounterexampleDemand]) hpick
  have hstop :
      algo3ProductLoop (productInfluence algo3CounterexampleBA 0) algo3CounterexampleBA.cost
        (algo3CounterexampleDemand 0) (slotPermList q) 2 {0} (insert 0 used)
        (algo3CounterexampleBudget 0 - algo3CounterexampleBA.cost 0) = ({0}, insert 0 used, 0) :=
    algo3ProductLoop_of_ge _ _ _ _ _ _ _ _ (by
      rw [algo3Counterexample_inf_0 0]
      norm_num [algo3CounterexampleDemand])
  simpa [hstop] using hstep

private theorem algo3Counterexample_loop_prod1 (q : Equiv.Perm (Fin 3)) {used : Finset (Fin 3)}
    (h2not : (2 : Fin 3) ∉ used) :
    algo3ProductLoop (productInfluence algo3CounterexampleBA 1) algo3CounterexampleBA.cost
      (algo3CounterexampleDemand 1) (slotPermList q) (slotPermList q).length ∅ used
      (algo3CounterexampleBudget 1) = ({2}, insert 2 used, 1) := by
  have hpick :
      algo3PickBest (productInfluence algo3CounterexampleBA 1) algo3CounterexampleBA.cost
        ∅ used (algo3CounterexampleBudget 1) (slotPermList q) = some 2 := by
    refine algo3PickBest_eq_some_of_unique_max (slotPermList_mem q 2) h2not (by
      norm_num [algo3CounterexampleBA, algo3CounterexampleBudget]) ?_
    intro s _ _ _ hne
    rw [marginalGain_empty_of_map_empty (productInfluence_empty _ _),
      marginalGain_empty_of_map_empty (productInfluence_empty _ _),
      algo3Counterexample_inf_1 s, algo3Counterexample_inf_1 2]
    fin_cases s
    · norm_num
    · norm_num
    · exact absurd rfl hne
  have hlen : (slotPermList q).length = 3 := rfl
  rw [hlen]
  have hstep := algo3ProductLoop_succ_some (productInfluence algo3CounterexampleBA 1)
    algo3CounterexampleBA.cost (algo3CounterexampleDemand 1) (slotPermList q) 2 ∅ used
    (algo3CounterexampleBudget 1) (by norm_num [algo3CounterexampleBudget])
    (by rw [productInfluence_empty]; norm_num [algo3CounterexampleDemand]) hpick
  have hstop :
      algo3ProductLoop (productInfluence algo3CounterexampleBA 1) algo3CounterexampleBA.cost
        (algo3CounterexampleDemand 1) (slotPermList q) 2 {2} (insert 2 used)
        (algo3CounterexampleBudget 1 - algo3CounterexampleBA.cost 2) = ({2}, insert 2 used, 0) :=
    algo3ProductLoop_of_ge _ _ _ _ _ _ _ _ (by
      rw [algo3Counterexample_inf_1 2]
      norm_num [algo3CounterexampleDemand])
  simpa [hstop] using hstep

/-- For **every** permutation `(p, q)` of products and slots, Algorithm 3 on
`algo3CounterexampleBA` returns `some algo3CounterexampleOut`, whose cost is `11`. -/
theorem algo3Counterexample_every_perm (p : Equiv.Perm (Fin 2)) (q : Equiv.Perm (Fin 3)) :
    (algo3RunPermutation algo3CounterexampleBA algo3CounterexampleBudget
      algo3CounterexampleDemand (prodPermList p) (slotPermList q)).1 =
      some algo3CounterexampleOut ∧
    disjointSolutionCost algo3CounterexampleBA.products algo3CounterexampleBA.cost
      algo3CounterexampleOut = 11 := by
  have hcost_out :
      disjointSolutionCost algo3CounterexampleBA.products algo3CounterexampleBA.cost
        algo3CounterexampleOut = 11 := by
    rw [disjointSolutionCost_eq_sum]
    · change ∑ j : Fin 2, modularSum algo3CounterexampleBA.cost (algo3CounterexampleOut j) = 11
      rw [Fin.sum_univ_two]
      simp [algo3CounterexampleOut, algo3CounterexampleBA, modularSum]
      norm_num
    · intro i _ j _ hij
      fin_cases i <;> fin_cases j <;> simp [algo3CounterexampleOut] at hij ⊢
  refine ⟨?_, hcost_out⟩
  have hsat0 : algo3CounterexampleDemand 0 ≤ productInfluence algo3CounterexampleBA 0 {0} := by
    rw [algo3Counterexample_inf_0 0]; norm_num [algo3CounterexampleDemand]
  have hsat1 : algo3CounterexampleDemand 1 ≤ productInfluence algo3CounterexampleBA 1 {2} := by
    rw [algo3Counterexample_inf_1 2]; norm_num [algo3CounterexampleDemand]
  have hp_cases : (p 0 = 0 ∧ p 1 = 1) ∨ (p 0 = 1 ∧ p 1 = 0) := by
    have hne : p 0 ≠ p 1 := fun h => by
      have := p.injective h
      exact absurd this (by decide)
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, p 0 = a := ⟨p 0, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, p 1 = b := ⟨p 1, rfl⟩
    rw [ha, hb] at hne ⊢
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne
  unfold prodPermList
  rcases hp_cases with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
  · rw [hp0, hp1]
    have hrun := algo3RunPermutation_pair algo3CounterexampleBA algo3CounterexampleBudget
      algo3CounterexampleDemand 0 1 (slotPermList q)
      (algo3Counterexample_loop_prod0 q (Finset.notMem_empty 0)) hsat0
      (algo3Counterexample_loop_prod1 q (by decide)) hsat1
    rw [hrun]
    congr 1
    ext j s
    fin_cases j <;> simp [algo3CounterexampleOut]
  · rw [hp0, hp1]
    have hrun := algo3RunPermutation_pair algo3CounterexampleBA algo3CounterexampleBudget
      algo3CounterexampleDemand 1 0 (slotPermList q)
      (algo3Counterexample_loop_prod1 q (Finset.notMem_empty 2)) hsat1
      (algo3Counterexample_loop_prod0 q (by decide)) hsat0
    rw [hrun]
    congr 1
    ext j s
    fin_cases j <;> simp [algo3CounterexampleOut]

/-- Best solution cost selected by Algorithm 3 (`Algo:3` Line 379) from a sample of `m`
permutations `(p, q)` on `algo3CounterexampleBA` (defaulting to `w(BS)` for infeasible entries). -/
noncomputable def algo3SampleBestCost (m : ℕ) (hm : 0 < m)
    (ω : Fin m → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun t =>
    match (algo3RunPermutation algo3CounterexampleBA algo3CounterexampleBudget
        algo3CounterexampleDemand (prodPermList (ω t).1) (slotPermList (ω t).2)).1 with
    | some S => disjointSolutionCost algo3CounterexampleBA.products algo3CounterexampleBA.cost S
    | none => modularSum algo3CounterexampleBA.cost algo3CounterexampleBA.slots

private theorem algo3SampleBestCost_eq_eleven {m : ℕ} (hm : 0 < m)
    (ω : Fin m → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) :
    algo3SampleBestCost m hm ω = 11 := by
  unfold algo3SampleBestCost
  have hconst : ∀ t : Fin m,
      (match (algo3RunPermutation algo3CounterexampleBA algo3CounterexampleBudget
          algo3CounterexampleDemand (prodPermList (ω t).1) (slotPermList (ω t).2)).1 with
      | some S => disjointSolutionCost algo3CounterexampleBA.products algo3CounterexampleBA.cost S
      | none => modularSum algo3CounterexampleBA.cost algo3CounterexampleBA.slots) = 11 := by
    intro t
    obtain ⟨heq, hcost⟩ := algo3Counterexample_every_perm (ω t).1 (ω t).2
    rw [heq]
    exact hcost
  apply le_antisymm
  · have hmem : (⟨0, hm⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.inf'_le (f := fun t : Fin m =>
      match (algo3RunPermutation algo3CounterexampleBA algo3CounterexampleBudget
          algo3CounterexampleDemand (prodPermList (ω t).1) (slotPermList (ω t).2)).1 with
      | some S => disjointSolutionCost algo3CounterexampleBA.products algo3CounterexampleBA.cost S
      | none => modularSum algo3CounterexampleBA.cost algo3CounterexampleBA.slots) hmem
    simpa [hconst ⟨0, hm⟩] using hle
  · refine Finset.le_inf' _ _ fun t _ => (hconst t).ge

/-- **Case-2 Refutation 1 of Theorem `Th:Sample` (`main.tex:320-322`) and Equation
`InEq:Hoeefding` (`main.tex:325-327`)**: on the concrete non-degenerate `3`-slot, `2`-product
instance `algo3CounterexampleBA` (satisfying every standing and local hypothesis with optimal
feasible cost `W* = 2`, total slot cost `w(BS) = 12`, `ε = 1/2 ∈ (0, 1)`, `δ = 1/2 ∈ (0, 1)`,
and sample size `m = 150` strictly exceeding both the `W^A`-threshold and the `W*`-threshold),
under uniform i.i.d. permutation sampling:
1. `Pr[|W* - W^A| < ε · W*] = 0 < 1 - δ` (refuting `Th:Sample`), and
2. `2 · exp(-2 ε² (W^A)² m / w(BS)²) < 1 = Pr[|W* - W^A| ≥ ε · W*]` (refuting `InEq:Hoeefding`). -/
theorem refute_theorem_sample_algo3 :
    let ba := algo3CounterexampleBA
    let wBS := modularSum ba.cost ba.slots
    let Wstar : ℝ := 2
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let m : ℕ := 150
    let samplePMF : PMF (Fin m → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) :=
      Cslib.Probability.PMF.uniformOfFintype _
    (0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1) ∧
    (∀ ω,
      Real.log (2 / δ) * wBS ^ 2 / (2 * ε ^ 2 * (algo3SampleBestCost m (by norm_num) ω) ^ 2) ≤
        (m : ℝ) ∧
      Real.log (2 / δ) * wBS ^ 2 / (2 * ε ^ 2 * Wstar ^ 2) ≤ (m : ℝ)) ∧
    (samplePMF.toOuterMeasure
      {ω | |Wstar - algo3SampleBestCost m (by norm_num) ω| < ε * Wstar}).toReal <
      1 - δ ∧
    2 * Real.exp (-(2 * ε ^ 2 * (11 : ℝ) ^ 2 * (m : ℝ)) / wBS ^ 2) <
      (samplePMF.toOuterMeasure
        {ω | ε * Wstar ≤ |Wstar - algo3SampleBestCost m (by norm_num) ω|}).toReal := by
  intro ba wBS Wstar ε δ m samplePMF
  have hwBS : wBS = 12 := algo3Counterexample_opt_spec.2.2.1
  have hlog4 : Real.log (2 / δ) < 2 := by
    have h2δ : 2 / δ = 4 := by norm_num [δ]
    rw [h2δ]
    exact log_four_lt_two
  refine ⟨by norm_num [ε, δ], ?_, ?_, ?_⟩
  · intro ω
    have hWA : algo3SampleBestCost m (by norm_num) ω = 11 :=
      algo3SampleBestCost_eq_eleven (by norm_num) ω
    rw [hWA, hwBS]
    constructor
    · have h1 : Real.log (2 / δ) * (12 : ℝ) ^ 2 / (2 * ε ^ 2 * (11 : ℝ) ^ 2) <
          2 * (12 : ℝ) ^ 2 / (2 * ε ^ 2 * (11 : ℝ) ^ 2) := by
        apply div_lt_div_of_pos_right _ (by positivity)
        nlinarith
      norm_num [ε, m] at h1 ⊢
      linarith
    · have h1 : Real.log (2 / δ) * (12 : ℝ) ^ 2 / (2 * ε ^ 2 * Wstar ^ 2) <
          2 * (12 : ℝ) ^ 2 / (2 * ε ^ 2 * Wstar ^ 2) := by
        apply div_lt_div_of_pos_right _ (by positivity)
        nlinarith
      norm_num [ε, Wstar, m] at h1 ⊢
      linarith
  · have hemp :
        {ω : Fin m → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3) |
          |Wstar - algo3SampleBestCost m (by norm_num) ω| < ε * Wstar} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [algo3SampleBestCost_eq_eleven (by norm_num) ω]
      norm_num [Wstar, ε]
    have hemp0 : samplePMF.toOuterMeasure ∅ = 0 := samplePMF.toOuterMeasure.empty
    rw [hemp, hemp0, ENNReal.toReal_zero]
    norm_num [δ]
  · have huniv :
        {ω : Fin m → Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3) |
          ε * Wstar ≤ |Wstar - algo3SampleBestCost m (by norm_num) ω|} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [algo3SampleBestCost_eq_eleven (by norm_num) ω]
      norm_num [Wstar, ε]
    rw [huniv]
    have hprob1 : (samplePMF.toOuterMeasure Set.univ).toReal = 1 := by
      have h := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl samplePMF Set.univ
      have hemp0 : samplePMF.toOuterMeasure ∅ = 0 := samplePMF.toOuterMeasure.empty
      rw [Set.compl_univ, hemp0, ENNReal.toReal_zero, add_zero] at h
      exact h
    rw [hprob1, hwBS]
    have hexp_lt : 2 * Real.exp (-(2 * ε ^ 2 * (11 : ℝ) ^ 2 * (m : ℝ)) / (12 : ℝ) ^ 2) < 1 / 2 := by
      have harg : (2 : ℝ) ≤ (2 * ε ^ 2 * (11 : ℝ) ^ 2 * (m : ℝ)) / (12 : ℝ) ^ 2 := by
        norm_num [ε, m]
      have h := two_mul_exp_neg_lt_half harg
      simpa [neg_div] using h
    linarith

end Algo3Refutation

/-! ## Disproof 2: Refutation of `Th:Sample` Under Uniform Sampling Over All Feasible Solutions -/

section UniformFeasibleRefutation

/-- Non-degenerate `12`-slot, `2`-product, `2`-user, `3`-location unit-cost billboard
advertisement instance used to refute `Th:Sample` and `InEq:Hoeefding` even under ideal uniform
i.i.d. sampling over the entire set of all feasible disjoint solutions. -/
def uniformCounterexampleBA : BillboardAdvertisement (Fin 12) (Fin 2) (Fin 2) (Fin 3) where
  slots := Finset.univ
  users := Finset.univ
  products := Finset.univ
  slotLoc := fun s => if s = 0 then 0 else if s = 1 then 1 else 2
  slotSize := fun _ => 1
  userLocAt := fun u _ => if u = 0 then 0 else 1
  relevantUsers := fun j => {j}
  relevantUsers_subset := fun _ => Finset.subset_univ _
  slotSize_nonneg := fun _ _ => zero_le_one
  cost := fun _ => 1
  cost_pos := fun _ _ => zero_lt_one

/-- Product budgets for `uniformCounterexampleBA`: each product has budget `12`. -/
def uniformCounterexampleBudget : Fin 2 → ℝ := fun _ => 12

/-- Product demands for `uniformCounterexampleBA`: each product has demand `1`. -/
def uniformCounterexampleDemand : Fin 2 → ℝ := fun _ => 1

/-- Computably decidable type of all feasible disjoint solutions of `uniformCounterexampleBA`. -/
abbrev UniformFeasibleSol : Type :=
  {S : Fin 2 → Finset (Fin 12) // (0 : Fin 12) ∈ S 0 ∧ (1 : Fin 12) ∈ S 1 ∧ Disjoint (S 0) (S 1)}

/-- Optimal feasible disjoint solution `S* = ({0}, {1})` of cost `2`. -/
def uniformOptSol : UniformFeasibleSol :=
  ⟨fun j => if j = 0 then {0} else {1}, by decide⟩

private theorem uniformCounterexample_maxSlotSize : maxSlotSize uniformCounterexampleBA = 1 := by
  rw [maxSlotSize_eq_sup' uniformCounterexampleBA Finset.univ_nonempty]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun _ _ => le_rfl
  · exact Finset.le_sup' uniformCounterexampleBA.slotSize (Finset.mem_univ (0 : Fin 12))

private theorem uniformCounterexample_prob (s : Fin 12) (u : Fin 2) :
    influenceProb uniformCounterexampleBA s u =
      if (u = 0 ∧ s = 0) ∨ (u = 1 ∧ s = 1) then 1 else 0 := by
  by_cases h0 : u = 0 ∧ s = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hloc : uniformCounterexampleBA.userLocAt 0 0 = uniformCounterexampleBA.slotLoc 0 := rfl
    rw [influenceProb_of_loc_eq uniformCounterexampleBA (Finset.mem_univ 0) hloc,
      uniformCounterexample_maxSlotSize]
    norm_num [uniformCounterexampleBA]
  · by_cases h1 : u = 1 ∧ s = 1
    · rcases h1 with ⟨rfl, rfl⟩
      have hloc : uniformCounterexampleBA.userLocAt 1 1 = uniformCounterexampleBA.slotLoc 1 := rfl
      rw [influenceProb_of_loc_eq uniformCounterexampleBA (Finset.mem_univ 1) hloc,
        uniformCounterexample_maxSlotSize]
      norm_num [uniformCounterexampleBA]
    · have hne : uniformCounterexampleBA.userLocAt u s ≠ uniformCounterexampleBA.slotLoc s := by
        fin_cases u <;> fin_cases s <;> simp_all [uniformCounterexampleBA]
      rw [influenceProb_of_loc_ne uniformCounterexampleBA hne]
      simp [h0, h1]

private theorem uniformCounterexample_inf_0 (S : Finset (Fin 12)) :
    productInfluence uniformCounterexampleBA 0 S = if (0 : Fin 12) ∈ S then 1 else 0 := by
  rw [productInfluence_eq_sum]
  have hrel : uniformCounterexampleBA.relevantUsers 0 = {0} := rfl
  rw [hrel, Finset.sum_singleton]
  by_cases h0 : (0 : Fin 12) ∈ S
  · rw [ite_eq_left h0]
    have hprod : ∏ s ∈ S, (1 - influenceProb uniformCounterexampleBA s 0) = 0 :=
      Finset.prod_eq_zero h0 (by rw [uniformCounterexample_prob 0 0]; norm_num)
    rw [hprod, sub_zero]
  · rw [ite_eq_right h0]
    have hprod : ∏ s ∈ S, (1 - influenceProb uniformCounterexampleBA s 0) = 1 :=
      Finset.prod_eq_one fun s hs => by
        have hne : s ≠ 0 := fun h => h0 (h ▸ hs)
        rw [uniformCounterexample_prob s 0]
        simp [hne]
    rw [hprod, sub_self]

private theorem uniformCounterexample_inf_1 (S : Finset (Fin 12)) :
    productInfluence uniformCounterexampleBA 1 S = if (1 : Fin 12) ∈ S then 1 else 0 := by
  rw [productInfluence_eq_sum]
  have hrel : uniformCounterexampleBA.relevantUsers 1 = {1} := rfl
  rw [hrel, Finset.sum_singleton]
  by_cases h1 : (1 : Fin 12) ∈ S
  · rw [ite_eq_left h1]
    have hprod : ∏ s ∈ S, (1 - influenceProb uniformCounterexampleBA s 1) = 0 :=
      Finset.prod_eq_zero h1 (by rw [uniformCounterexample_prob 1 1]; norm_num)
    rw [hprod, sub_zero]
  · rw [ite_eq_right h1]
    have hprod : ∏ s ∈ S, (1 - influenceProb uniformCounterexampleBA s 1) = 1 :=
      Finset.prod_eq_one fun s hs => by
        have hne : s ≠ 1 := fun h => h1 (h ▸ hs)
        rw [uniformCounterexample_prob s 1]
        simp [hne]
    rw [hprod, sub_self]

/-- `UniformFeasibleSol` coincides exactly with the set of all `IsDisjointBudgetFeasible`
solutions of `uniformCounterexampleBA`. -/
theorem uniformCounterexample_feasible_iff (S : Fin 2 → Finset (Fin 12)) :
    IsDisjointBudgetFeasible uniformCounterexampleBA uniformCounterexampleBudget
      uniformCounterexampleDemand S ↔
      (0 : Fin 12) ∈ S 0 ∧ (1 : Fin 12) ∈ S 1 ∧ Disjoint (S 0) (S 1) := by
  rw [isDisjointBudgetFeasible_iff]
  constructor
  · rintro ⟨_, _, hdisj, hcov⟩
    have h0 : (0 : Fin 12) ∈ S 0 := by
      have hc := hcov 0 (Finset.mem_univ 0)
      rw [uniformCounterexample_inf_0] at hc
      by_contra hnot
      rw [ite_eq_right hnot] at hc
      norm_num [uniformCounterexampleDemand] at hc
    have h1 : (1 : Fin 12) ∈ S 1 := by
      have hc := hcov 1 (Finset.mem_univ 1)
      rw [uniformCounterexample_inf_1] at hc
      by_contra hnot
      rw [ite_eq_right hnot] at hc
      norm_num [uniformCounterexampleDemand] at hc
    exact ⟨h0, h1, hdisj 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1) (by decide)⟩
  · rintro ⟨h0, h1, hdisj⟩
    refine ⟨fun _ _ => Finset.subset_univ _, fun j _ => ?_, fun i _ j _ hij => ?_, fun j _ => ?_⟩
    · unfold modularSum
      have hcard : ((S j).card : ℝ) ≤ 12 := by
        exact_mod_cast (Finset.card_le_univ (S j)).trans (by simp)
      simpa [uniformCounterexampleBA, uniformCounterexampleBudget] using hcard
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hij
    · fin_cases j
      · change uniformCounterexampleDemand 0 ≤ productInfluence uniformCounterexampleBA 0 (S 0)
        rw [uniformCounterexample_inf_0, ite_eq_left h0]
        norm_num [uniformCounterexampleDemand]
      · change uniformCounterexampleDemand 1 ≤ productInfluence uniformCounterexampleBA 1 (S 1)
        rw [uniformCounterexample_inf_1, ite_eq_left h1]
        norm_num [uniformCounterexampleDemand]

private theorem uniformCounterexample_cost_eq_card (S : UniformFeasibleSol) :
    disjointSolutionCost uniformCounterexampleBA.products uniformCounterexampleBA.cost S.1 =
      ((S.1 0 ∪ S.1 1).card : ℝ) := by
  rw [disjointSolutionCost_eq_modularSum]
  have hbi : uniformCounterexampleBA.products.biUnion S.1 = S.1 0 ∪ S.1 1 := by
    ext x
    simp only [uniformCounterexampleBA, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_union, Fin.exists_fin_two]
  rw [hbi]
  unfold modularSum
  simp [uniformCounterexampleBA]

private theorem uniformCounterexample_cost_ge_two (S : UniformFeasibleSol) :
    2 ≤ disjointSolutionCost uniformCounterexampleBA.products uniformCounterexampleBA.cost S.1 := by
  rw [uniformCounterexample_cost_eq_card]
  have hsub : ({0, 1} : Finset (Fin 12)) ⊆ S.1 0 ∪ S.1 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Finset.mem_union_left _ S.2.1
    · rw [Finset.mem_singleton.mp hx1]
      exact Finset.mem_union_right _ S.2.2.1
  have hcard : 2 ≤ (S.1 0 ∪ S.1 1).card :=
    le_trans (by decide : 2 ≤ ({0, 1} : Finset (Fin 12)).card) (Finset.card_le_card hsub)
  exact_mod_cast hcard

private theorem uniformCounterexample_eq_opt_of_lt (S : UniformFeasibleSol)
    (hlt : disjointSolutionCost uniformCounterexampleBA.products uniformCounterexampleBA.cost S.1 <
      5 / 2) :
    S = uniformOptSol := by
  rw [uniformCounterexample_cost_eq_card] at hlt
  have hcard_le : (S.1 0 ∪ S.1 1).card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have h3 : (3 : ℝ) ≤ ((S.1 0 ∪ S.1 1).card : ℝ) := by exact_mod_cast hgt
    linarith
  have hsub : ({0, 1} : Finset (Fin 12)) ⊆ S.1 0 ∪ S.1 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Finset.mem_union_left _ S.2.1
    · rw [Finset.mem_singleton.mp hx1]
      exact Finset.mem_union_right _ S.2.2.1
  have h2 : ({0, 1} : Finset (Fin 12)).card = 2 := by decide
  have hunion : S.1 0 ∪ S.1 1 = {0, 1} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [h2]; exact hcard_le)).symm
  apply Subtype.ext
  ext j s
  have h01 : (1 : Fin 12) ∉ S.1 0 := Finset.disjoint_right.mp S.2.2.2 S.2.2.1
  have h10 : (0 : Fin 12) ∉ S.1 1 := Finset.disjoint_left.mp S.2.2.2 S.2.1
  fin_cases j
  · change s ∈ S.1 0 ↔ s ∈ ({0} : Finset (Fin 12))
    rw [Finset.mem_singleton]
    constructor
    · intro hs
      have hmem : s ∈ ({0, 1} : Finset (Fin 12)) := hunion ▸ Finset.mem_union_left _ hs
      rcases Finset.mem_insert.mp hmem with rfl | h1
      · rfl
      · exact absurd (Finset.mem_singleton.mp h1 ▸ hs) h01
    · rintro rfl
      exact S.2.1
  · change s ∈ S.1 1 ↔ s ∈ ({1} : Finset (Fin 12))
    rw [Finset.mem_singleton]
    constructor
    · intro hs
      have hmem : s ∈ ({0, 1} : Finset (Fin 12)) := hunion ▸ Finset.mem_union_right _ hs
      rcases Finset.mem_insert.mp hmem with h0 | h1
      · exact absurd (h0 ▸ hs) h10
      · exact Finset.mem_singleton.mp h1
    · rintro rfl
      exact S.2.2.1

/-- Explicit injection `Fin 10 → Fin 3 ↪ UniformFeasibleSol` assigning each of the `10` extra
slots `{2, …, 11}` to product `0`, product `1`, or neither, proving `3^10 = 59049 ≤ |M|`. -/
private theorem card_uniformFeasibleSol_ge : 59049 ≤ Fintype.card UniformFeasibleSol := by
  let emb : (Fin 10 → Fin 3) → UniformFeasibleSol := fun f =>
    ⟨fun j =>
      if j = 0 then
        insert 0 (Finset.univ.filter fun s : Fin 12 =>
          if h : 2 ≤ s.val then f ⟨s.val - 2, by omega⟩ = 0 else False)
      else
        insert 1 (Finset.univ.filter fun s : Fin 12 =>
          if h : 2 ≤ s.val then f ⟨s.val - 2, by omega⟩ = 1 else False),
      by
        refine ⟨by simp, by simp, ?_⟩
        rw [Finset.disjoint_left]
        intro s hs0 hs1
        simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Finset.mem_insert,
          Finset.mem_filter, Finset.mem_univ, true_and] at hs0 hs1
        rcases hs0 with rfl | h0
        · rcases hs1 with h1 | h1
          · exact absurd h1 (by decide)
          · simp at h1
        · rcases hs1 with rfl | h1
          · simp at h0
          · split_ifs at h0 h1 with hge
            · rw [h0] at h1
              exact absurd h1 (by decide)⟩
  have hinj : Function.Injective emb := by
    intro f g hfg
    funext k
    let s : Fin 12 := ⟨k.val + 2, by omega⟩
    have hs_ge : 2 ≤ s.val := by simp [s]
    have hs_sub : (⟨s.val - 2, by omega⟩ : Fin 10) = k := by
      ext; simp [s]
    have h0eq : (emb f).1 0 = (emb g).1 0 := congrArg (fun x => x.1 0) hfg
    have h1eq : (emb f).1 1 = (emb g).1 1 := congrArg (fun x => x.1 1) hfg
    have hiff0 : f k = 0 ↔ g k = 0 := by
      have hm := Finset.ext_iff.mp h0eq s
      have hsne0 : s ≠ 0 := by intro h; have := congrArg Fin.val h; simp [s] at this
      simp only [emb, ↓reduceIte, Finset.mem_insert, hsne0, false_or, Finset.mem_filter,
        Finset.mem_univ, true_and, hs_ge, ↓reduceDIte, hs_sub] at hm
      exact hm
    have hiff1 : f k = 1 ↔ g k = 1 := by
      have hm := Finset.ext_iff.mp h1eq s
      have hsne1 : s ≠ 1 := by intro h; have := congrArg Fin.val h; simp [s] at this
      simp only [emb, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Finset.mem_insert, hsne1,
        false_or, Finset.mem_filter, Finset.mem_univ, true_and, hs_ge, ↓reduceDIte, hs_sub] at hm
      exact hm
    obtain ⟨a, ha⟩ : ∃ a : Fin 3, f k = a := ⟨f k, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 3, g k = b := ⟨g k, rfl⟩
    rw [ha, hb] at hiff0 hiff1 ⊢
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (hiff0.mp rfl) (by decide)
    · exact absurd (hiff0.mp rfl) (by decide)
    · exact absurd (hiff0.mpr rfl) (by decide)
    · rfl
    · exact absurd (hiff1.mp rfl) (by decide)
    · exact absurd (hiff0.mpr rfl) (by decide)
    · exact absurd (hiff1.mpr rfl) (by decide)
    · rfl
  have hle := Fintype.card_le_of_injective emb hinj
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

/-- Best (minimum) cost among `m` i.i.d. uniform draws from all feasible disjoint solutions of
`uniformCounterexampleBA`. -/
noncomputable def uniformSampleBestCost (m : ℕ) (hm : 0 < m)
    (ω : Fin m → UniformFeasibleSol) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun t =>
    disjointSolutionCost uniformCounterexampleBA.products uniformCounterexampleBA.cost (ω t).1

/-- **Case-2 Refutation 2 of Theorem `Th:Sample` (`main.tex:320-322`) and Equation
`InEq:Hoeefding` (`main.tex:325-327`)**: even under ideal uniform i.i.d. sampling over the entire
set `M` (`UniformFeasibleSol`) of all feasible disjoint solutions of `uniformCounterexampleBA`
(with `12` unit-cost slots, `2` products, `2` users, `3` locations, `W* = 2`, `w(BS) = 12`,
`ε = 1/4 ∈ (0, 1)`, `δ = 1/2 ∈ (0, 1)`, and `m = 600` exceeding the threshold of `Th:Sample`
pointwise for every sample outcome `ω`):
1. `Pr[|W* - W^A| < ε · W*] ≤ 600 / 59049 < 1 / 2 = 1 - δ` (refuting `Th:Sample`), and
2. `2 · exp(-2 ε² (W*)² m / w(BS)²) < Pr[|W* - W^A| ≥ ε · W*]` (refuting `InEq:Hoeefding`). -/
theorem refute_theorem_sample_uniform_feasible :
    let ba := uniformCounterexampleBA
    let wBS := modularSum ba.cost ba.slots
    let Wstar : ℝ := 2
    let ε : ℝ := 1 / 4
    let δ : ℝ := 1 / 2
    let m : ℕ := 600
    let samplePMF : PMF (Fin m → UniformFeasibleSol) :=
      Cslib.Probability.PMF.pi fun _ : Fin m =>
        @Cslib.Probability.PMF.uniformOfFintype UniformFeasibleSol _ ⟨uniformOptSol⟩
    (0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1) ∧
    (∀ ω : Fin m → UniformFeasibleSol,
      Wstar ≤ uniformSampleBestCost m (by norm_num) ω ∧
      Real.log (2 / δ) * wBS ^ 2 / (2 * ε ^ 2 * (uniformSampleBestCost m (by norm_num) ω) ^ 2) ≤
        (m : ℝ) ∧
      Real.log (2 / δ) * wBS ^ 2 / (2 * ε ^ 2 * Wstar ^ 2) ≤ (m : ℝ)) ∧
    (samplePMF.toOuterMeasure
      {ω | |Wstar - uniformSampleBestCost m (by norm_num) ω| < ε * Wstar}).toReal <
      1 - δ ∧
    2 * Real.exp (-(2 * ε ^ 2 * Wstar ^ 2 * (m : ℝ)) / wBS ^ 2) <
      (samplePMF.toOuterMeasure
        {ω | ε * Wstar ≤ |Wstar - uniformSampleBestCost m (by norm_num) ω|}).toReal := by
  classical
  intro ba wBS Wstar ε δ m samplePMF
  have hwBS : wBS = 12 := by
    unfold wBS modularSum
    simp [ba, uniformCounterexampleBA]
  have hlog4 : Real.log (2 / δ) < 2 := by
    have h2δ : 2 / δ = 4 := by norm_num [δ]
    rw [h2δ]
    exact log_four_lt_two
  have hW_ge : ∀ ω : Fin m → UniformFeasibleSol, Wstar ≤ uniformSampleBestCost m (by norm_num) ω :=
    fun ω => Finset.le_inf' _ _ fun t _ => uniformCounterexample_cost_ge_two (ω t)
  have hthresh_star : Real.log (2 / δ) * wBS ^ 2 / (2 * ε ^ 2 * Wstar ^ 2) ≤ (m : ℝ) := by
    rw [hwBS]
    have h1 : Real.log (2 / δ) * (12 : ℝ) ^ 2 / (2 * ε ^ 2 * Wstar ^ 2) <
        2 * (12 : ℝ) ^ 2 / (2 * ε ^ 2 * Wstar ^ 2) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      nlinarith
    norm_num [ε, Wstar, m] at h1 ⊢
    linarith
  set goodEv : Set (Fin m → UniformFeasibleSol) :=
    {ω | |Wstar - uniformSampleBestCost m (by norm_num) ω| < ε * Wstar}
  have hgood_sub : goodEv ⊆
      ⋃ t : Fin m, {ω : Fin m → UniformFeasibleSol | ω t = uniformOptSol} := by
    intro ω hω
    simp only [goodEv, Set.mem_ofPred_eq] at hω
    have hle : Wstar ≤ uniformSampleBestCost m (by norm_num) ω := hW_ge ω
    have hlt : uniformSampleBestCost m (by norm_num) ω < 5 / 2 := by
      rw [abs_of_nonpos (by linarith)] at hω
      norm_num [Wstar, ε] at hω
      linarith
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin m)))
      ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩
      (fun t => disjointSolutionCost ba.products ba.cost (ω t).1)
    have hcost_t : disjointSolutionCost ba.products ba.cost (ω t).1 < 5 / 2 := by
      unfold uniformSampleBestCost at hlt
      linarith
    exact Set.mem_iUnion.mpr ⟨t, uniformCounterexample_eq_opt_of_lt (ω t) hcost_t⟩
  have hsingle_prob : ∀ t : Fin m,
      (samplePMF.toOuterMeasure {ω : Fin m → UniformFeasibleSol | ω t = uniformOptSol}).toReal =
        1 / (Fintype.card UniformFeasibleSol : ℝ) := by
    intro t
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hsum_eval := Cslib.Probability.PMF.sum_pi_mul_eval
      (fun _ : Fin m =>
        @Cslib.Probability.PMF.uniformOfFintype UniformFeasibleSol _ ⟨uniformOptSol⟩) t
      (fun S => if S = uniformOptSol then (1 : ℝ) else 0)
    trans (∑ ω : Fin m → UniformFeasibleSol,
      (samplePMF ω).toReal * (if ω t = uniformOptSol then (1 : ℝ) else 0))
    · refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> ring
    · rw [hsum_eval]
      have hrhs :
          (∑ a : UniformFeasibleSol,
              (@Cslib.Probability.PMF.uniformOfFintype UniformFeasibleSol _
                ⟨uniformOptSol⟩ a).toReal *
                if a = uniformOptSol then (1 : ℝ) else 0) =
            (@Cslib.Probability.PMF.uniformOfFintype UniformFeasibleSol _
              ⟨uniformOptSol⟩ uniformOptSol).toReal := by
        rw [Finset.sum_eq_single uniformOptSol]
        · rw [ite_eq_left rfl, mul_one]
        · intro a _ hne
          rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hrhs, @Cslib.Probability.PMF.uniformOfFintype_apply UniformFeasibleSol _
          ⟨uniformOptSol⟩ uniformOptSol,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have hprob_good_le :
      (samplePMF.toOuterMeasure goodEv).toReal ≤
        (m : ℝ) / (Fintype.card UniformFeasibleSol : ℝ) := by
    have h1 :
        samplePMF.toOuterMeasure goodEv ≤
        ∑ t : Fin m, samplePMF.toOuterMeasure
          {ω : Fin m → UniformFeasibleSol | ω t = uniformOptSol} := by
      calc
        samplePMF.toOuterMeasure goodEv
            ≤ samplePMF.toOuterMeasure
                (⋃ t : Fin m, {ω : Fin m → UniformFeasibleSol | ω t = uniformOptSol}) :=
              samplePMF.toOuterMeasure.mono hgood_sub
        _ ≤ ∑' t : Fin m, samplePMF.toOuterMeasure
                {ω : Fin m → UniformFeasibleSol | ω t = uniformOptSol} :=
              MeasureTheory.measure_iUnion_le _
        _ = ∑ t : Fin m, samplePMF.toOuterMeasure
                {ω : Fin m → UniformFeasibleSol | ω t = uniformOptSol} :=
              tsum_fintype _
    have hne_top :
        (∑ t : Fin m, samplePMF.toOuterMeasure
          {ω : Fin m → UniformFeasibleSol | ω t = uniformOptSol}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun t _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have h2 := ENNReal.toReal_mono hne_top h1
    rw [ENNReal.toReal_sum fun t _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _] at h2
    refine h2.trans_eq ?_
    simp only [hsingle_prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div]
  have hcard_ge : (59049 : ℝ) ≤ (Fintype.card UniformFeasibleSol : ℝ) := by
    exact_mod_cast card_uniformFeasibleSol_ge
  have hgood_lt_half : (samplePMF.toOuterMeasure goodEv).toReal < 1 / 2 := by
    have hfrac : (m : ℝ) / (Fintype.card UniformFeasibleSol : ℝ) ≤ (600 : ℝ) / 59049 :=
      div_le_div_of_nonneg_left (by norm_num [m]) (by norm_num) hcard_ge
    linarith
  refine ⟨by norm_num [ε, δ], ?_, ?_, ?_⟩
  · intro ω
    have hge := hW_ge ω
    refine ⟨hge, ?_, hthresh_star⟩
    have hden_le : 2 * ε ^ 2 * Wstar ^ 2 ≤
        2 * ε ^ 2 * (uniformSampleBestCost m (by norm_num) ω) ^ 2 := by
      have hsq : Wstar ^ 2 ≤ (uniformSampleBestCost m (by norm_num) ω) ^ 2 :=
        pow_le_pow_left₀ (by norm_num [Wstar]) hge 2
      have hpos : 0 ≤ 2 * ε ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left hsq hpos
    have hnum_nonneg : 0 ≤ Real.log (2 / δ) * wBS ^ 2 := by
      have hl : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by norm_num [δ])
      positivity
    exact (div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_le).trans hthresh_star
  · have h1δ : 1 - δ = 1 / 2 := by norm_num [δ]
    rw [h1δ]
    exact hgood_lt_half
  · have hcompl :
        goodEvᶜ =
        {ω : Fin m → UniformFeasibleSol |
          ε * Wstar ≤ |Wstar - uniformSampleBestCost m (by norm_num) ω|} := by
      ext ω
      simp [goodEv, not_lt]
    have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl samplePMF goodEv
    have hbad_gt_half : 1 / 2 < (samplePMF.toOuterMeasure goodEvᶜ).toReal := by linarith
    rw [← hcompl, hwBS]
    have hexp_lt :
        2 * Real.exp (-(2 * ε ^ 2 * Wstar ^ 2 * (m : ℝ)) / (12 : ℝ) ^ 2) < 1 / 2 := by
      have harg : (2 : ℝ) ≤ (2 * ε ^ 2 * Wstar ^ 2 * (m : ℝ)) / (12 : ℝ) ^ 2 := by
        norm_num [ε, Wstar, m]
      have h := two_mul_exp_neg_lt_half harg
      simpa [neg_div] using h
    linarith

end UniformFeasibleRefutation

/-! ## Unconditional Non-Degenerate Joint Non-Vacuity Witness -/

/-- **Unconditional Joint Non-Vacuity Witness**: confirms that the standing hypotheses of the
paper's billboard advertisement model and every positive headline theorem
(`continuousGreedy_approx`, `commonSlotSelection_bicriteria_approx`, `prop1_solution_cost_bounds`,
`algo3RunPermutation_feasible`, and `algo3_resource_bounds`) are jointly inhabited on the
non-degenerate `3`-slot, `2`-product, `2`-user, `2`-location instance `algo3CounterexampleBA`. -/
theorem nonvacuity_headline_theorems :
    let ba := algo3CounterexampleBA
    let S_common : Finset (Fin 3) := {1, 2}
    let P : Set (Fin 3 → ℝ) := unitCube (Fin 3)
    IsCommonFeasible ba algo3CounterexampleDemand S_common ∧
    IsDisjointFeasible ba (fun _ => 1) algo3CounterexampleDemand algo3CounterexampleOpt ∧
    IsDisjointBudgetFeasible ba algo3CounterexampleBudget algo3CounterexampleDemand
      algo3CounterexampleOpt ∧
    IsRSparse (fun j : {p // p ∈ ba.products} => productInfluence ba j.1) 1 ∧
    IsCompact P ∧ P.Nonempty ∧
    (0 < (1 : ℝ) ∧ 0 < Fintype.card (Fin 3)) := by
  intro ba S_common P
  have hinf0_1 : productInfluence ba 0 {1} = 1 / 2 := algo3Counterexample_inf_0 1
  have hinf1_2 : productInfluence ba 1 {2} = 1 := algo3Counterexample_inf_1 2
  refine ⟨?_, ?_, algo3Counterexample_opt_spec.1, ?_, ?_,
    ⟨0, (mem_unitCube).mpr fun _ => ⟨le_rfl, zero_le_one⟩⟩,
    by norm_num, by decide⟩
  · rw [isCommonFeasible_iff]
    refine ⟨Finset.subset_univ _, fun j _ => ?_⟩
    fin_cases j
    · have hsub : ({1} : Finset (Fin 3)) ⊆ S_common := by decide
      have hle := monotone_productInfluence ba 0 hsub
      rw [hinf0_1] at hle
      simpa [algo3CounterexampleDemand] using hle
    · have hsub : ({2} : Finset (Fin 3)) ⊆ S_common := by decide
      have hle := monotone_productInfluence ba 1 hsub
      rw [hinf1_2] at hle
      simpa [algo3CounterexampleDemand] using hle
  · rw [isDisjointFeasible_iff]
    have hopt := (isDisjointBudgetFeasible_iff ba algo3CounterexampleBudget
      algo3CounterexampleDemand algo3CounterexampleOpt).mp algo3Counterexample_opt_spec.1
    refine ⟨hopt.1, fun j _ => ?_, hopt.2.2.1, hopt.2.2.2⟩
    fin_cases j <;> simp [algo3CounterexampleOpt]
  · rw [isRSparse_iff]
    intro s
    have hprod_ne : ∀ (j : Fin 2) (x : Fin 3), influenceProb ba x j = 0 →
        ¬ Affects (productInfluence ba j) x := by
      intro j x hp0 haff
      rw [affects_iff] at haff
      obtain ⟨S, hne⟩ := haff
      apply hne
      rw [productInfluence_eq_sum, productInfluence_eq_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huj : u = j := Finset.mem_singleton.mp hu
      subst huj
      by_cases hxS : x ∈ S
      · rw [Finset.insert_eq_of_mem hxS]
      · rw [Finset.prod_insert hxS, hp0, sub_zero, one_mul]
    fin_cases s
    · refine ⟨{⟨0, Finset.mem_univ 0⟩}, by simp, fun j hj => ?_⟩
      rcases j with ⟨jval, hjmem⟩
      fin_cases jval
      · simp
      · exfalso
        exact hprod_ne 1 0 algo3Counterexample_prob_0_1 hj
    · refine ⟨{⟨0, Finset.mem_univ 0⟩}, by simp, fun j hj => ?_⟩
      rcases j with ⟨jval, hjmem⟩
      fin_cases jval
      · simp
      · exfalso
        exact hprod_ne 1 1 algo3Counterexample_prob_1_1 hj
    · refine ⟨{⟨1, Finset.mem_univ 1⟩}, by simp, fun j hj => ?_⟩
      rcases j with ⟨jval, hjmem⟩
      fin_cases jval
      · exfalso
        exact hprod_ne 0 2 algo3Counterexample_prob_2_0 hj
      · simp
  · have hpi : P = Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) := by
      ext x
      simp [P, mem_unitCube, Pi.le_def, forall_and]
    rw [hpi]
    exact isCompact_univ_pi fun _ => isCompact_Icc

end Papers.arxiv_2510_09050
