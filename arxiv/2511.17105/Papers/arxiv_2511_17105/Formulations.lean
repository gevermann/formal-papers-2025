module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Agnetis, Roel Leus, Emmeline
   Perneel, Ilaria Salvadori, "The Unreliable Job Selection and Sequencing Problem",
   arXiv:2511.17105, https://arxiv.org/abs/2511.17105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17105.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MILP Formulation, Assignment Upper Bound, and Dynamic Programming

This module formalizes Sections 4, 5, and 6 of Agnetis–Leus–Perneel–Salvadori
(`arXiv:2511.17105`):

1. **Compact MILP formulation (Section 4, Eqs. `mip:fobj`–`mip:P_real`)**: proves exact
   equivalence between the MILP optimal value and `max_S subsetNetProfit inst S` (`milp_exact`).
2. **Assignment upper bound (Section 5, Eqs. `ass:obj`–`ass:2`)**: defines the order-statistic
   upper-bound matrix `q_{jk}` (`ubMatrix`) via descending prefix probabilities, proves validity of
   the assignment upper bound (`assignment_upper_bound`), and formalizes three concrete Case-1
   counterexamples together with sharp repairs for the refined ordering constraints (`uncr:1`,
   `uncr:2.1`–`uncr:2.4`, and the big-M constant `M_{2jk}`).
3. **Backward dynamic programming (Section 6, lines 382–416)**: for integer costs, proves exactness
   of `dpValue` and `dpOpt` (`dpValue_eq_max_reward`, `dpOpt_eq_max_netProfit`) and the
   pseudopolynomial state-space bound `dp_state_count_le`.

## Main definitions

* `Papers.arxiv_2511_17105.IsMILPFeasible`, `Papers.arxiv_2511_17105.milpObj`,
  `Papers.arxiv_2511_17105.subsetToMILP`: Section 4 MILP formulation.
* `Papers.arxiv_2511_17105.ubMatrix`, `Papers.arxiv_2511_17105.IsAssignmentFeasible`,
  `Papers.arxiv_2511_17105.IsPartialAssignmentFeasible`,
  `Papers.arxiv_2511_17105.SatisfiesUncr1`, `Papers.arxiv_2511_17105.SatisfiesUncr2`: Section 5
  assignment upper bound and ordering refinements.
* `Papers.arxiv_2511_17105.IntCostUJSSP`, `Papers.arxiv_2511_17105.dpValue`,
  `Papers.arxiv_2511_17105.dpOpt`: Section 6 backward dynamic programming.

## Main results

* `Papers.arxiv_2511_17105.milp_le_subsetNetProfit`, `Papers.arxiv_2511_17105.milp_exact`:
  exactness of the Section 4 MILP.
* `Papers.arxiv_2511_17105.assignment_upper_bound`: validity of the Section 5 assignment bound.
* `Papers.arxiv_2511_17105.refined_uncr1_equality_counterexample`,
  `Papers.arxiv_2511_17105.refined_uncr2_equality_counterexample`,
  `Papers.arxiv_2511_17105.refined_uncr2_bigM_counterexample`: Case-1 counterexamples to
  combining `uncr:1` / `uncr:2.1`–`uncr:2.4` with equality constraints (`ass:1`–`ass:2`) and to
  `M_{2jk} = min {k, n - j}`.
* `Papers.arxiv_2511_17105.partial_assignment_uncr1_upper_bound`,
  `Papers.arxiv_2511_17105.partial_assignment_uncr2_upper_bound`: sharp repaired upper bounds
  under partial-assignment constraints with `M_{2jk} = min {k, n - j + 1}`.
* `Papers.arxiv_2511_17105.dpValue_eq_max_reward`,
  `Papers.arxiv_2511_17105.dpOpt_eq_max_netProfit`,
  `Papers.arxiv_2511_17105.dp_state_count_le`: exactness and complexity of Section 6 DP.
-/

public section

namespace Papers.arxiv_2511_17105

open Finset
open scoped List

/-! ## Section 4: Compact MILP Formulation -/

section MILP

variable {n : ℕ} (inst : UJSSPInstance n)

/-- Feasibility predicate for the Section 4 MILP (Eqs. `mip:initial'`–`mip:P_real`). -/
def IsMILPFeasible (x P : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, P j ≤ inst.prob j * x j) ∧
  (∀ i j : Fin n, i < j → P j ≤ inst.prob j * (P i + 1 - x i)) ∧
  (∀ j : Fin n, x j = 0 ∨ x j = 1) ∧
  (∀ j : Fin n, 0 ≤ P j)

/-- Characterization of `IsMILPFeasible`. -/
theorem isMILPFeasible_iff (x P : Fin n → ℝ) :
    IsMILPFeasible inst x P ↔
      (∀ j : Fin n, P j ≤ inst.prob j * x j) ∧
      (∀ i j : Fin n, i < j → P j ≤ inst.prob j * (P i + 1 - x i)) ∧
      (∀ j : Fin n, x j = 0 ∨ x j = 1) ∧
      (∀ j : Fin n, 0 ≤ P j) := by
  simp [IsMILPFeasible]

/-- Objective function `∑_{j} (r_j P_j - c_j x_j)` of the Section 4 MILP (Eq. `mip:fobj`). -/
def milpObj (x P : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (inst.reward j * P j - inst.cost j * x j)

/-- Explicit formula for `milpObj`. -/
theorem milpObj_eq (x P : Fin n → ℝ) :
    milpObj inst x P = ∑ j : Fin n, (inst.reward j * P j - inst.cost j * x j) := by
  simp [milpObj]

/-- Canonical MILP solution `(x, P)` associated with a job subset `S`. -/
def subsetToMILP (S : Finset (Fin n)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun j => if j ∈ S then 1 else 0,
   fun j => if j ∈ S then subsetProd inst (S.filter (· ≤ j)) else 0)

/-- In any feasible MILP solution, `P_j` is upper-bounded by the cumulative success probability of
selected jobs up to `j` (and vanishes whenever `x_j = 0`). -/
theorem milp_P_le_subsetProd {x P : Fin n → ℝ} (hfeas : IsMILPFeasible inst x P) :
    let S : Finset (Fin n) := Finset.univ.filter (fun j => x j = 1)
    ∀ j : Fin n,
      (j ∉ S → P j = 0) ∧ (j ∈ S → P j ≤ subsetProd inst (S.filter (· ≤ j))) := by
  intro S
  obtain ⟨hinit, hord, hbin, hP0⟩ := hfeas
  have hzero : ∀ j : Fin n, j ∉ S → P j = 0 := by
    intro j hj
    have hxj : x j = 0 := by
      rcases hbin j with h0 | h1
      · exact h0
      · exact (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)).elim
    have h1 := hinit j
    rw [hxj, mul_zero] at h1
    linarith [hP0 j]
  have hbound : ∀ m (j : Fin n), j.1 = m → j ∈ S → P j ≤ subsetProd inst (S.filter (· ≤ j)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hjm hjS
      by_cases hlt : (S.filter (· < j)).Nonempty
      · let i := (S.filter (· < j)).max' hlt
        have hi_mem : i ∈ S.filter (· < j) := Finset.max'_mem _ hlt
        have hiS : i ∈ S := (Finset.mem_filter.mp hi_mem).1
        have hij : i < j := (Finset.mem_filter.mp hi_mem).2
        have hxi : x i = 1 := (Finset.mem_filter.mp hiS).2
        have hstep := hord i j hij
        rw [hxi, add_sub_cancel_right] at hstep
        have hih : P i ≤ subsetProd inst (S.filter (· ≤ i)) :=
          ih i.1 (hjm ▸ hij) i rfl hiS
        have hset : S.filter (· ≤ j) = insert j (S.filter (· ≤ i)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hkS, hkj⟩
            rcases eq_or_lt_of_le hkj with rfl | hlt'
            · exact Or.inl rfl
            · exact Or.inr ⟨hkS, Finset.le_max' _ k (Finset.mem_filter.mpr ⟨hkS, hlt'⟩)⟩
          · rintro (rfl | ⟨hkS, hki⟩)
            · exact ⟨hjS, le_rfl⟩
            · exact ⟨hkS, hki.trans hij.le⟩
        have hjnot : j ∉ S.filter (· ≤ i) := by
          simp only [Finset.mem_filter, not_and, not_le]
          intro _; exact hij
        rw [hset, subsetProd_insert inst hjnot]
        exact hstep.trans (mul_le_mul_of_nonneg_left hih (inst.prob_nonneg j))
      · have hfilt : S.filter (· ≤ j) = {j} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hkS, hkj⟩
            rcases eq_or_lt_of_le hkj with rfl | hlt'
            · rfl
            · exact (hlt ⟨k, Finset.mem_filter.mpr ⟨hkS, hlt'⟩⟩).elim
          · rintro rfl
            exact ⟨hjS, le_rfl⟩
        rw [hfilt, subsetProd_singleton]
        have hxj : x j = 1 := (Finset.mem_filter.mp hjS).2
        simpa [hxj] using hinit j
  exact fun j => ⟨hzero j, hbound j.1 j rfl⟩

/-- Every feasible MILP solution has objective at most the net expected profit of its selected
subset `S = {j | x_j = 1}`. -/
theorem milp_le_subsetNetProfit {x P : Fin n → ℝ} (hfeas : IsMILPFeasible inst x P) :
    milpObj inst x P ≤ subsetNetProfit inst (Finset.univ.filter fun j => x j = 1) := by
  set S : Finset (Fin n) := Finset.univ.filter fun j => x j = 1
  have hP := milp_P_le_subsetProd inst hfeas
  have hbin := hfeas.2.2.1
  rw [milpObj, subsetNetProfit_eq, subsetReward_eq_sum_le, subsetCost_eq_sum,
    ← Finset.sum_sub_distrib]
  have hsplit : ∑ j : Fin n, (inst.reward j * P j - inst.cost j * x j) =
      ∑ j ∈ S, (inst.reward j * P j - inst.cost j * x j) +
        ∑ j ∈ Sᶜ, (inst.reward j * P j - inst.cost j * x j) :=
    (Finset.sum_add_sum_compl S _).symm
  rw [hsplit]
  have hcompl : ∑ j ∈ Sᶜ, (inst.reward j * P j - inst.cost j * x j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjnot : j ∉ S := Finset.mem_compl.mp hj
    have hxj : x j = 0 := by
      rcases hbin j with h0 | h1
      · exact h0
      · exact (hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)).elim
    rw [(hP j).1 hjnot, hxj]
    ring
  rw [hcompl, add_zero]
  refine Finset.sum_le_sum fun j hj => ?_
  have hxj : x j = 1 := (Finset.mem_filter.mp hj).2
  rw [hxj, mul_one]
  have hle := (hP j).2 hj
  rw [subsetProd_eq_prod] at hle
  nlinarith [inst.reward_nonneg j]

/-- For every subset `S`, `subsetToMILP inst S` is MILP-feasible. -/
theorem subsetToMILP_feasible (S : Finset (Fin n)) :
    IsMILPFeasible inst (subsetToMILP inst S).1 (subsetToMILP inst S).2 := by
  dsimp only [subsetToMILP]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte, mul_one]
      have hsplit : S.filter (· ≤ j) = insert j (S.filter (· < j)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hkS, hkj⟩
          rcases eq_or_lt_of_le hkj with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hkS, hlt⟩
        · rintro (rfl | ⟨hkS, hlt⟩)
          · exact ⟨hj, le_rfl⟩
          · exact ⟨hkS, hlt.le⟩
      have hjnot : j ∉ S.filter (· < j) := by simp
      rw [hsplit, subsetProd_insert inst hjnot]
      nlinarith [inst.prob_nonneg j, subsetProd_le_one inst (S.filter (· < j))]
    · simp [hj]
  · intro i j hij
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, add_sub_cancel_right]
        have hsub : S.filter (· ≤ i) ⊆ S.filter (· < j) := by
          intro k hk
          simp only [Finset.mem_filter] at hk ⊢
          exact ⟨hk.1, lt_of_le_of_lt hk.2 hij⟩
        have hsplit : S.filter (· ≤ j) = insert j (S.filter (· < j)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hkS, hkj⟩
            rcases eq_or_lt_of_le hkj with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hkS, hlt⟩
          · rintro (rfl | ⟨hkS, hlt⟩)
            · exact ⟨hj, le_rfl⟩
            · exact ⟨hkS, hlt.le⟩
        have hjnot : j ∉ S.filter (· < j) := by simp
        rw [hsplit, subsetProd_insert inst hjnot]
        exact mul_le_mul_of_nonneg_left (subsetProd_anti inst hsub) (inst.prob_nonneg j)
      · simp only [hi, ↓reduceIte, sub_zero, zero_add, mul_one]
        have hsub : ({j} : Finset (Fin n)) ⊆ S.filter (· ≤ j) := by
          intro k hk
          rw [Finset.mem_singleton.mp hk]
          exact Finset.mem_filter.mpr ⟨hj, le_rfl⟩
        have hle := subsetProd_anti inst hsub
        simpa [subsetProd_singleton] using hle
    · simp only [hj, ↓reduceIte]
      have h1 : 0 ≤ (if i ∈ S then subsetProd inst (S.filter (· ≤ i)) else 0) + 1 -
          (if i ∈ S then (1 : ℝ) else 0) := by
        split_ifs
        · linarith [subsetProd_nonneg inst (S.filter (· ≤ i))]
        · norm_num
      exact mul_nonneg (inst.prob_nonneg j) h1
  · intro j
    by_cases hj : j ∈ S <;> simp [hj]
  · intro j
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]; exact subsetProd_nonneg inst _
    · simp [hj]

/-- For every subset `S`, `subsetToMILP inst S` attains objective value `subsetNetProfit inst S`. -/
theorem subsetToMILP_obj (S : Finset (Fin n)) :
    milpObj inst (subsetToMILP inst S).1 (subsetToMILP inst S).2 = subsetNetProfit inst S := by
  dsimp only [subsetToMILP]
  rw [milpObj, subsetNetProfit_eq, subsetReward_eq_sum_le, subsetCost_eq_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl S]
  have hcompl :
      ∑ j ∈ Sᶜ, (inst.reward j * (if j ∈ S then subsetProd inst (S.filter (· ≤ j)) else 0) -
        inst.cost j * (if j ∈ S then (1 : ℝ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjnot : j ∉ S := Finset.mem_compl.mp hj
    simp [hjnot]
  rw [hcompl, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [hj, subsetProd_eq_prod]

/-- **Exactness of the Section 4 MILP**: `S` is an optimal UJSSP subset if and only if
`subsetToMILP inst S` maximizes `milpObj` over all MILP-feasible `(x, P)`. -/
theorem milp_exact (S : Finset (Fin n)) :
    IsOptimalSubset inst S ↔
      ∀ x P : Fin n → ℝ, IsMILPFeasible inst x P →
        milpObj inst x P ≤ milpObj inst (subsetToMILP inst S).1 (subsetToMILP inst S).2 := by
  rw [isOptimalSubset_iff, subsetToMILP_obj]
  constructor
  · intro hopt x P hfeas
    exact (milp_le_subsetNetProfit inst hfeas).trans (hopt _)
  · intro hmilp T
    rw [← subsetToMILP_obj inst T]
    exact hmilp _ _ (subsetToMILP_feasible inst T)

end MILP

/-! ## Section 5: Assignment Upper Bound and Ordering Refinements -/

section UpperBound

/-- Descending-sorted list of probabilities `{π_0, …, π_{j-1}}` preceding job `j`. -/
noncomputable def sortedPrefixProbs {n : ℕ} (inst : UJSSPInstance n) (j : Fin n) : List ℝ :=
  ((List.finRange j.1).map fun i => inst.prob ⟨i.1, i.2.trans j.2⟩).mergeSort (· ≥ ·)

/-- Product `∏_{s=0}^{k-1} π^{[s]}_{1:j-1}` of the `k` largest probabilities among jobs strictly
preceding `j` (equal to `1` when `k = 0`). -/
noncomputable def topKPrefixProd {n : ℕ} (inst : UJSSPInstance n) (j : Fin n) (k : ℕ) : ℝ :=
  ((sortedPrefixProbs inst j).take k).prod

/-- Section 5 upper-bound matrix `q_{jk}` (Eq. `main.tex:358-361`):
`max {0, (∏_{s=0}^{k-1} π^{[s]}_{1:j-1}) π_j r_j - c_j}` when `k ≤ j`, and `0` when `k > j`. -/
noncomputable def ubMatrix {n : ℕ} (inst : UJSSPInstance n) (j k : Fin n) : ℝ :=
  if k.1 ≤ j.1 then
    max 0 (topKPrefixProd inst j k.1 * inst.prob j * inst.reward j - inst.cost j)
  else
    0

/-- `ubMatrix` entries are always non-negative. -/
theorem ubMatrix_nonneg {n : ℕ} (inst : UJSSPInstance n) (j k : Fin n) :
    0 ≤ ubMatrix inst j k := by
  unfold ubMatrix
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- Any sublist of a descending-sorted list is entrywise bounded above by the prefix of the same
length. -/
private theorem sublist_getElem_le_of_pairwise_ge {L sub : List ℝ}
    (hpw : L.Pairwise (· ≥ ·)) (hsub : sub <+ L) :
    ∀ (m : ℕ) (hm : m < sub.length),
      sub[m]'hm ≤ L[m]'(hm.trans_le hsub.length_le) := by
  induction hsub with
  | slnil => intro m hm; simp at hm
  | @cons s l a hs ih =>
    rw [List.pairwise_cons] at hpw
    intro m hm
    have hih := ih hpw.2 m hm
    cases m with
    | zero =>
      exact hih.trans (hpw.1 _ (List.getElem_mem _))
    | succ m' =>
      have hpw_ge := List.pairwise_iff_getElem.mp hpw.2
      have hlt : m' < m' + 1 := Nat.lt_succ_self m'
      have hm_lt : m' + 1 < l.length := (hm.trans_le hs.length_le)
      exact hih.trans (hpw_ge m' (m' + 1) (hlt.trans hm_lt) hm_lt hlt)
  | @cons_cons s l a hs ih =>
    rw [List.pairwise_cons] at hpw
    intro m hm
    cases m with
    | zero => exact le_rfl
    | succ m' =>
      exact ih hpw.2 m' (Nat.lt_of_succ_lt_succ hm)

/-- Product of a sublist of a descending-sorted non-negative list is bounded by the product of the
same-length prefix. -/
private theorem sublist_prod_le_take_prod {L sub : List ℝ}
    (hpw : L.Pairwise (· ≥ ·)) (hnonneg : ∀ x ∈ L, 0 ≤ x) (hsub : sub <+ L) :
    sub.prod ≤ (L.take sub.length).prod := by
  have hlen : (L.take sub.length).length = sub.length :=
    List.length_take_of_le hsub.length_le
  have hprod_le : ∀ (l₁ l₂ : List ℝ) (hl : l₁.length = l₂.length),
      (∀ i (hi : i < l₁.length), 0 ≤ l₁[i] ∧ l₁[i] ≤ l₂[i]'(hl ▸ hi)) →
      l₁.prod ≤ l₂.prod := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hl _
      cases l₂ with
      | nil => simp
      | cons => simp at hl
    | cons a t₁ ih =>
      intro l₂ hl hle
      cases l₂ with
      | nil => simp at hl
      | cons b t₂ =>
        have hlen' : t₁.length = t₂.length := by simpa using hl
        have h0 := hle 0 (Nat.zero_lt_succ _)
        have hrest : t₁.prod ≤ t₂.prod := ih t₂ hlen' fun i hi =>
          hle (i + 1) (Nat.succ_lt_succ hi)
        have ht1_nonneg : 0 ≤ t₁.prod := List.prod_nonneg fun x hx => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          exact (hle (i + 1) (Nat.succ_lt_succ hi)).1
        rw [List.prod_cons, List.prod_cons]
        exact mul_le_mul h0.2 hrest ht1_nonneg (h0.1.trans h0.2)
  refine hprod_le sub (L.take sub.length) hlen.symm fun i hi => ?_
  refine ⟨hnonneg _ (hsub.subset (List.getElem_mem hi)), ?_⟩
  rw [List.getElem_take]
  exact sublist_getElem_le_of_pairwise_ge hpw hsub i hi

/-- Product of probabilities of any `k`-element subset of `{i | i < j}` is bounded by
`topKPrefixProd inst j k`. -/
theorem subsetProd_le_topKPrefixProd {n : ℕ} (inst : UJSSPInstance n) {j : Fin n}
    {T : Finset (Fin n)} (hT : ∀ i ∈ T, i < j) :
    subsetProd inst T ≤ topKPrefixProd inst j T.card := by
  let prefixList : List (Fin n) := (List.finRange j.1).map fun i => ⟨i.1, i.2.trans j.2⟩
  have hprefix_nodup : prefixList.Nodup := by
    dsimp only [prefixList]
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange j.1)]
    intro a _ b _ hab
    exact Fin.ext (congrArg (fun k : Fin n => k.val) hab)
  have hsub_perm : (subsetSeq T).Subperm prefixList := by
    refine (List.subperm_of_subset (subsetSeq_nodup T)) fun x hx => ?_
    have hxlt : x < j := hT x (mem_subsetSeq.mp hx)
    dsimp only [prefixList]
    exact List.mem_map.mpr ⟨⟨x.1, hxlt⟩, List.mem_finRange _, Fin.ext rfl⟩
  have hmap_subperm : ((subsetSeq T).map inst.prob).Subperm (prefixList.map inst.prob) := by
    obtain ⟨t, ht_perm, ht_sub⟩ := hsub_perm
    exact ⟨t.map inst.prob, ht_perm.map inst.prob, ht_sub.map inst.prob⟩
  have hsort_perm : (sortedPrefixProbs inst j).Perm (prefixList.map inst.prob) := by
    have heq : prefixList.map inst.prob =
        (List.finRange j.1).map fun i => inst.prob ⟨i.1, i.2.trans j.2⟩ := by
      dsimp only [prefixList]
      rw [List.map_map]
      rfl
    rw [heq]
    exact List.mergeSort_perm _ _
  have hsubperm_sort : ((subsetSeq T).map inst.prob).Subperm (sortedPrefixProbs inst j) :=
    hmap_subperm.trans hsort_perm.symm.subperm
  obtain ⟨sub, hsub_perm', hsub_sub⟩ := hsubperm_sort
  have hsub_len : sub.length = T.card := by
    rw [hsub_perm'.length_eq, List.length_map, length_subsetSeq]
  have hsub_prod : sub.prod = subsetProd inst T := by
    rw [hsub_perm'.prod_eq, map_prob_prod_subsetSeq]
  have hpw : (sortedPrefixProbs inst j).Pairwise (· ≥ ·) := by
    have htrans : ∀ a b c : ℝ, decide (a ≥ b) = true → decide (b ≥ c) = true →
        decide (a ≥ c) = true := by
      intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab
    have htot : ∀ a b : ℝ, (decide (a ≥ b) || decide (b ≥ a)) = true := by
      intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total b a
    have hraw := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≥ b))
      (fun a b c hab hbc => htrans a b c hab hbc) (fun a b => htot a b)
      ((List.finRange j.1).map fun i => inst.prob ⟨i.1, i.2.trans j.2⟩)
    exact hraw.imp fun h => of_decide_eq_true h
  have hnonneg : ∀ x ∈ sortedPrefixProbs inst j, 0 ≤ x := by
    intro x hx
    have hx' := hsort_perm.subset hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx'
    exact inst.prob_nonneg i
  rw [← hsub_prod, topKPrefixProd, ← hsub_len]
  exact sublist_prod_le_take_prod hpw hnonneg hsub_sub

/-- Doubly stochastic assignment constraints (Section 5, Eqs. `ass:1`–`ass:2`). -/
def IsAssignmentFeasible {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ j : Fin n, ∑ k : Fin n, x j k = 1) ∧
  (∀ k : Fin n, ∑ j : Fin n, x j k = 1) ∧
  (∀ j k : Fin n, 0 ≤ x j k)

/-- Relaxed partial-assignment constraints (`∑_k x_{jk} ≤ 1`, `∑_j x_{jk} ≤ 1`, `x_{jk} ≥ 0`). -/
def IsPartialAssignmentFeasible {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ j : Fin n, ∑ k : Fin n, x j k ≤ 1) ∧
  (∀ k : Fin n, ∑ j : Fin n, x j k ≤ 1) ∧
  (∀ j k : Fin n, 0 ≤ x j k)

/-- Assignment upper-bound objective `∑_j ∑_k q_{jk} x_{jk}` (Eq. `ass:obj`). -/
noncomputable def assignmentObj {n : ℕ} (inst : UJSSPInstance n) (x : Fin n → Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, ubMatrix inst j k * x j k

/-- Explicit formula for `assignmentObj`. -/
theorem assignmentObj_eq {n : ℕ} (inst : UJSSPInstance n) (x : Fin n → Fin n → ℝ) :
    assignmentObj inst x = ∑ j : Fin n, ∑ k : Fin n, ubMatrix inst j k * x j k := by
  simp [assignmentObj]

/-- Ordering constraint (`uncr:1`, `main.tex:373`): no two jobs invert Z-order across positions. -/
def SatisfiesUncr1 {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop :=
  ∀ j j' k k' : Fin n, j < j' → k' < k → x j k + x j' k' ≤ 1

/-- Parameterized big-M ordering constraints (`uncr:2.1`–`uncr:2.4`, `main.tex:374-377`). -/
def SatisfiesUncr2With {n : ℕ} (M1 M2 : Fin n → Fin n → ℝ)
    (x : Fin n → Fin n → ℝ) (δ1 δ2 : Fin n → Fin n → ℝ) : Prop :=
  ∀ j k : Fin n, 1 ≤ j.1 → k.1 + 1 < n →
    (∑ j' ∈ Finset.univ.filter (· < j), ∑ k' ∈ Finset.univ.filter (k < ·), x j' k') ≤
      M1 j k * δ1 j k ∧
    (∑ j' ∈ Finset.univ.filter (j ≤ ·), ∑ k' ∈ Finset.univ.filter (· ≤ k), x j' k') ≤
      M2 j k * δ2 j k ∧
    δ1 j k + δ2 j k ≤ 1 ∧
    (δ1 j k = 0 ∨ δ1 j k = 1) ∧ (δ2 j k = 0 ∨ δ2 j k = 1)

/-- Literal paper big-M constants (`main.tex:380`, converted to 0-based indices `j, k ∈ Fin n`):
`M_{1jk} = min {n - (k + 1), j + 1}` and `M_{2jk} = min {k + 1, n - (j + 1)}`. -/
def paperM1 {n : ℕ} (j k : Fin n) : ℝ :=
  (min (n - (k.1 + 1)) (j.1 + 1) : ℕ)

/-- Literal paper constant `M_{2jk} = min {k, n - j}` (`main.tex:380`, 0-based `j, k`). -/
def paperM2 {n : ℕ} (j k : Fin n) : ℝ :=
  (min (k.1 + 1) (n - (j.1 + 1)) : ℕ)

/-- Repaired sharp constant `M_{2jk} = min {k, n - j + 1}` (0-based `min {k + 1, n - j}`). -/
def sharpM2 {n : ℕ} (j k : Fin n) : ℝ :=
  (min (k.1 + 1) (n - j.1) : ℕ)

private theorem card_filter_lt_lt {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) :
    (S.filter (· < j)).card < S.card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ S, fun h => ?_⟩
  have hmem : j ∈ S.filter (· < j) := by rw [h]; exact hj
  simp at hmem

/-- Explicit bijection assigning `S` in increasing order to `{0, …, |S|-1}` and `Sᶜ` in increasing
order to `{|S|, …, n-1}`. -/
private def assignPos {n : ℕ} (S : Finset (Fin n)) (j : Fin n) : Fin n :=
  if hj : j ∈ S then
    ⟨(S.filter (· < j)).card,
      (card_filter_lt_lt hj).trans_le (by simpa using Finset.card_le_univ S)⟩
  else
    ⟨S.card + (Sᶜ.filter (· < j)).card, by
      have hlt := card_filter_lt_lt (Finset.mem_compl.mpr hj)
      have hsum : S.card + Sᶜ.card = n := by simp
      omega⟩

private theorem assignPos_bijective {n : ℕ} (S : Finset (Fin n)) :
    Function.Bijective (assignPos S) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro a b hab
  have hval := congrArg Fin.val hab
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp only [assignPos, ha, hb, ↓reduceDIte] at hval
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hss : S.filter (· < a) ⊂ S.filter (· < b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hlt⟩, fun h => ?_⟩
        have hmem : a ∈ S.filter (· < a) := by rw [h]; exact Finset.mem_filter.mpr ⟨ha, hlt⟩
        simp at hmem
      exact (Finset.card_lt_card hss).ne hval
    · have hss : S.filter (· < b) ⊂ S.filter (· < a) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hgt⟩, fun h => ?_⟩
        have hmem : b ∈ S.filter (· < b) := by rw [h]; exact Finset.mem_filter.mpr ⟨hb, hgt⟩
        simp at hmem
      exact (Finset.card_lt_card hss).ne hval.symm
  · simp only [assignPos, ha, hb, ↓reduceDIte] at hval
    have hlt := card_filter_lt_lt ha
    omega
  · simp only [assignPos, ha, hb, ↓reduceDIte] at hval
    have hlt := card_filter_lt_lt hb
    omega
  · simp only [assignPos, ha, hb, ↓reduceDIte] at hval
    have hcard : (Sᶜ.filter (· < a)).card = (Sᶜ.filter (· < b)).card := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hss : Sᶜ.filter (· < a) ⊂ Sᶜ.filter (· < b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hlt⟩, fun h => ?_⟩
        have hmem : a ∈ Sᶜ.filter (· < a) := by
          rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ha, hlt⟩
        simp at hmem
      exact (Finset.card_lt_card hss).ne hcard
    · have hss : Sᶜ.filter (· < b) ⊂ Sᶜ.filter (· < a) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hgt⟩, fun h => ?_⟩
        have hmem : b ∈ Sᶜ.filter (· < b) := by
          rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hb, hgt⟩
        simp at hmem
      exact (Finset.card_lt_card hss).ne hcard.symm

/-- Number of indices in `Fin n` strictly below `j` equals `j.1`. -/
private theorem card_univ_filter_lt {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (· < j)).card = j.1 := by
  have hbij' : (Finset.univ.filter (· < j)).card = (Finset.range j.1).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ hab; exact Fin.ext hab
    · intro m hm
      exact ⟨⟨m, (Finset.mem_range.mp hm).trans j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
  simpa using hbij'

/-- **Section 5 Assignment Upper Bound (`main.tex:364-369`)**: for every subset `S`, there exists
an integral feasible assignment `x` whose objective `∑ q_{jk} x_{jk}` is at least `z(S)`. -/
theorem assignment_upper_bound {n : ℕ} (inst : UJSSPInstance n) (S : Finset (Fin n)) :
    ∃ x : Fin n → Fin n → ℝ,
      IsAssignmentFeasible x ∧
      (∀ j k : Fin n, x j k = 0 ∨ x j k = 1) ∧
      subsetNetProfit inst S ≤ assignmentObj inst x := by
  let x : Fin n → Fin n → ℝ := fun j k => if assignPos S j = k then 1 else 0
  have hbij := assignPos_bijective S
  refine ⟨x, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    simp [x]
  · intro k
    obtain ⟨j₀, hj₀⟩ := hbij.2 k
    have huniq : ∀ j : Fin n, assignPos S j = k ↔ j = j₀ := fun j =>
      ⟨fun h => hbij.1 (h.trans hj₀.symm), fun h => h ▸ hj₀⟩
    simp [x, huniq]
  · intro j k
    dsimp only [x]
    split_ifs <;> norm_num
  · intro j k
    dsimp only [x]
    split_ifs <;> simp
  · rw [assignmentObj, subsetNetProfit_eq, subsetReward_eq_sum_lt, subsetCost_eq_sum,
      ← Finset.sum_sub_distrib]
    have hobj : ∑ j : Fin n, ∑ k : Fin n, ubMatrix inst j k * x j k =
        ∑ j : Fin n, ubMatrix inst j (assignPos S j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [x]
    rw [hobj, ← Finset.sum_add_sum_compl S]
    have hcompl_nonneg : 0 ≤ ∑ j ∈ Sᶜ, ubMatrix inst j (assignPos S j) :=
      Finset.sum_nonneg fun j _ => ubMatrix_nonneg inst j _
    have hS_le :
        ∑ j ∈ S, (inst.prob j * inst.reward j * (∏ i ∈ S.filter (· < j), inst.prob i) -
          inst.cost j) ≤ ∑ j ∈ S, ubMatrix inst j (assignPos S j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hk_val : (assignPos S j).1 = (S.filter (· < j)).card := by
        simp [assignPos, hj]
      have hk_le : (assignPos S j).1 ≤ j.1 := by
        rw [hk_val]
        have hsub : S.filter (· < j) ⊆ Finset.univ.filter (· < j) :=
          Finset.filter_subset_filter _ (Finset.subset_univ S)
        exact (Finset.card_le_card hsub).trans_eq (card_univ_filter_lt j)
      have hprod_le : subsetProd inst (S.filter (· < j)) ≤
          topKPrefixProd inst j (assignPos S j).1 := by
        rw [hk_val]
        exact subsetProd_le_topKPrefixProd inst fun i hi => (Finset.mem_filter.mp hi).2
      rw [subsetProd_eq_prod] at hprod_le
      unfold ubMatrix
      simp only [hk_le, ↓reduceIte]
      have hterm :
          inst.prob j * inst.reward j * (∏ i ∈ S.filter (· < j), inst.prob i) - inst.cost j ≤
            topKPrefixProd inst j (assignPos S j).1 * inst.prob j * inst.reward j -
              inst.cost j := by
        have hpr := mul_nonneg (inst.prob_nonneg j) (inst.reward_nonneg j)
        nlinarith
      exact hterm.trans (le_max_right _ _)
    linarith

/-! ### Case-1 Counterexamples and Sharp Repairs for Section 5 Refinements -/

/-- Concrete 2-job Z-ordered instance (`π = (1/10, 1/2)`, `r = (10, 1)`, `c = (100, 1/5)`)
witnessing the Case-1 failures of Eqs. (`uncr:1`) and (`uncr:2.1`–`uncr:2.4`) under equality
constraints (`ass:1`–`ass:2`) and of the literal constant `M_{2jk} = min {k, n - j}`. -/
noncomputable def ubCounterexampleInst : UJSSPInstance 2 where
  prob
    | ⟨0, _⟩ => 1 / 10
    | ⟨1, _⟩ => 1 / 2
  reward
    | ⟨0, _⟩ => 10
    | ⟨1, _⟩ => 1
  cost
    | ⟨0, _⟩ => 100
    | ⟨1, _⟩ => 1 / 5
  prob_nonneg j := by fin_cases j <;> norm_num
  prob_le_one j := by fin_cases j <;> norm_num
  reward_nonneg j := by fin_cases j <;> norm_num
  cost_nonneg j := by fin_cases j <;> norm_num

/-- `ubCounterexampleInst` is Z-ordered (`Z_0 = 10/9 ≥ 1 = Z_1`). -/
theorem ubCounterexampleInst_isZOrdered : ubCounterexampleInst.IsZOrdered := by
  rw [UJSSPInstance.isZOrdered_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [ubCounterexampleInst]; norm_num

/-- Selecting job `1` alone in `ubCounterexampleInst` achieves net profit `3 / 10`. -/
theorem ubCounterexampleInst_profit_singleton_one :
    subsetNetProfit ubCounterexampleInst ({(1 : Fin 2)}) = 3 / 10 := by
  rw [subsetNetProfit_singleton]
  norm_num [ubCounterexampleInst]

private theorem ubCounterexample_ubMatrix :
    ubMatrix ubCounterexampleInst 0 0 = 0 ∧
    ubMatrix ubCounterexampleInst 0 1 = 0 ∧
    ubMatrix ubCounterexampleInst 1 0 = 3 / 10 ∧
    ubMatrix ubCounterexampleInst 1 1 = 0 := by
  have h00 : ubMatrix ubCounterexampleInst 0 0 = 0 := by
    unfold ubMatrix topKPrefixProd sortedPrefixProbs
    norm_num [ubCounterexampleInst]
  have h01 : ubMatrix ubCounterexampleInst 0 1 = 0 := by
    unfold ubMatrix
    simp
  have h10 : ubMatrix ubCounterexampleInst 1 0 = 3 / 10 := by
    unfold ubMatrix topKPrefixProd sortedPrefixProbs
    norm_num [ubCounterexampleInst]
  have h11 : ubMatrix ubCounterexampleInst 1 1 = 0 := by
    unfold ubMatrix topKPrefixProd sortedPrefixProbs
    have h1val : (1 : Fin 2).1 = 1 := rfl
    have hlist :
        ((List.finRange (1 : Fin 2).1).map fun i =>
            ubCounterexampleInst.prob ⟨i.1, i.2.trans (1 : Fin 2).2⟩) = [(1 / 10 : ℝ)] := by
      simp [List.finRange, ubCounterexampleInst]
    rw [hlist, h1val]
    simp only [le_refl, ↓reduceIte, List.mergeSort_singleton, List.take_succ_cons, List.take_zero,
      List.prod_cons, List.prod_nil, mul_one]
    norm_num [ubCounterexampleInst]
  exact ⟨h00, h01, h10, h11⟩

private theorem ubCounterexample_obj_eq (x : Fin 2 → Fin 2 → ℝ) :
    assignmentObj ubCounterexampleInst x = (3 / 10 : ℝ) * x 1 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := ubCounterexample_ubMatrix
  rw [assignmentObj, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, h00, h01, h10, h11]
  ring

/-- **Case-1 Counterexample (Section 5, `ass:1`–`ass:2` + `uncr:1`)**: under equality assignment
constraints (`ass:1`–`ass:2`), adding (`uncr:1`) is **not** a valid upper bound on `z(S)`: for
`ubCounterexampleInst`, every LP-feasible `x` achieves at most `3/20 < 3/10 = z({1})`. -/
theorem refined_uncr1_equality_counterexample :
    ubCounterexampleInst.IsZOrdered ∧
    ∀ x : Fin 2 → Fin 2 → ℝ, IsAssignmentFeasible x → SatisfiesUncr1 x →
      assignmentObj ubCounterexampleInst x <
        subsetNetProfit ubCounterexampleInst ({(1 : Fin 2)}) := by
  refine ⟨ubCounterexampleInst_isZOrdered, fun x hfeas huncr => ?_⟩
  rw [ubCounterexample_obj_eq, ubCounterexampleInst_profit_singleton_one]
  have hr0 := hfeas.1 0
  have hc0 := hfeas.2.1 0
  simp only [Fin.sum_univ_two] at hr0 hc0
  have h1 := huncr 0 1 1 0 (by decide) (by decide)
  linarith

/-- **Case-1 Counterexample (Section 5, `ass:1`–`ass:2` + `uncr:2.1`–`uncr:2.4`)**: under equality
assignment constraints (`ass:1`–`ass:2`), adding (`uncr:2.1`–`uncr:2.4`) (even with the corrected
constant `sharpM2`) is **not** a valid upper bound on `z(S)`: every feasible `(x, δ₁, δ₂)` has
objective `0 < 3/10 = z({1})`. -/
theorem refined_uncr2_equality_counterexample :
    ubCounterexampleInst.IsZOrdered ∧
    ∀ x δ1 δ2 : Fin 2 → Fin 2 → ℝ,
      IsAssignmentFeasible x → SatisfiesUncr2With paperM1 sharpM2 x δ1 δ2 →
        assignmentObj ubCounterexampleInst x <
          subsetNetProfit ubCounterexampleInst ({(1 : Fin 2)}) := by
  refine ⟨ubCounterexampleInst_isZOrdered, fun x δ1 δ2 hfeas huncr => ?_⟩
  rw [ubCounterexample_obj_eq, ubCounterexampleInst_profit_singleton_one]
  have hr0 := hfeas.1 0
  have hc0 := hfeas.2.1 0
  have hnn01 := hfeas.2.2 0 1
  have hnn10 := hfeas.2.2 1 0
  simp only [Fin.sum_univ_two] at hr0 hc0
  obtain ⟨h1, h2, hsum, hbin1, hbin2⟩ := huncr 1 0 (by decide) (by decide)
  have hf1 : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by decide
  have hf2 : (Finset.univ.filter ((0 : Fin 2) < ·)) = {1} := by decide
  have hf3 : (Finset.univ.filter ((1 : Fin 2) ≤ ·)) = {1} := by decide
  have hf4 : (Finset.univ.filter (· ≤ (0 : Fin 2))) = {0} := by decide
  rw [hf1, hf2, Finset.sum_singleton, Finset.sum_singleton] at h1
  rw [hf3, hf4, Finset.sum_singleton, Finset.sum_singleton] at h2
  rcases hbin1 with hd1 | hd1 <;> rcases hbin2 with hd2 | hd2
  · rw [hd1, mul_zero] at h1; linarith
  · rw [hd1, mul_zero] at h1; linarith
  · rw [hd2, mul_zero] at h2; linarith
  · linarith

/-- **Case-1 Counterexample (Section 5, literal `M_{2jk} = min {k, n - j}`)**: even after relaxing
to partial-assignment constraints, the literal constant `paperM2` (`M_{2jk} = min {k, n - j}`)
vanishes at `j = n`, forcing `x_{n, k'} = 0` and invalidating the upper bound (`0 < 3/10`). -/
theorem refined_uncr2_bigM_counterexample :
    ubCounterexampleInst.IsZOrdered ∧
    ∀ x δ1 δ2 : Fin 2 → Fin 2 → ℝ,
      IsPartialAssignmentFeasible x → SatisfiesUncr2With paperM1 paperM2 x δ1 δ2 →
        assignmentObj ubCounterexampleInst x <
          subsetNetProfit ubCounterexampleInst ({(1 : Fin 2)}) := by
  refine ⟨ubCounterexampleInst_isZOrdered, fun x δ1 δ2 hfeas huncr => ?_⟩
  rw [ubCounterexample_obj_eq, ubCounterexampleInst_profit_singleton_one]
  obtain ⟨_, h2, _, _, _⟩ := huncr 1 0 (by decide) (by decide)
  have hf3 : (Finset.univ.filter ((1 : Fin 2) ≤ ·)) = {1} := by decide
  have hf4 : (Finset.univ.filter (· ≤ (0 : Fin 2))) = {0} := by decide
  have hM2 : paperM2 (1 : Fin 2) (0 : Fin 2) = 0 := by simp [paperM2]
  rw [hf3, hf4, Finset.sum_singleton, Finset.sum_singleton, hM2, zero_mul] at h2
  linarith

/-- Canonical partial-assignment indicator matrix for a subset `S`: assigns each `j ∈ S` to its
rank `|S_{< j}|` and leaves unselected jobs unassigned. -/
def subsetToPartialAssignment {n : ℕ} (S : Finset (Fin n)) (j k : Fin n) : ℝ :=
  if j ∈ S ∧ (S.filter (· < j)).card = k.1 then 1 else 0

private theorem subsetToPartialAssignment_feasible {n : ℕ} (S : Finset (Fin n)) :
    IsPartialAssignmentFeasible (subsetToPartialAssignment S) ∧
    (∀ j k : Fin n, subsetToPartialAssignment S j k = 0 ∨ subsetToPartialAssignment S j k = 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    by_cases hj : j ∈ S
    · have hlt : (S.filter (· < j)).card < n :=
        (card_filter_lt_lt hj).trans_le (by simpa using Finset.card_le_univ S)
      let k₀ : Fin n := ⟨(S.filter (· < j)).card, hlt⟩
      have huniq : ∀ k : Fin n, (j ∈ S ∧ (S.filter (· < j)).card = k.1) ↔ k = k₀ := fun k =>
        ⟨fun h => Fin.ext h.2.symm, fun h => ⟨hj, h ▸ rfl⟩⟩
      simp [subsetToPartialAssignment, huniq]
    · simp [subsetToPartialAssignment, hj]
  · intro k
    by_cases hk : k.1 < S.card
    · let j₀ : Fin n := (subsetSeq S)[k.1]'(by rwa [length_subsetSeq])
      have hj₀S : j₀ ∈ S := mem_subsetSeq.mp (List.getElem_mem _)
      have hj₀_card : (S.filter (· < j₀)).card = k.1 :=
        card_filter_lt_getElem_subsetSeq (S := S) (by rwa [length_subsetSeq])
      have huniq : ∀ j : Fin n, (j ∈ S ∧ (S.filter (· < j)).card = k.1) ↔ j = j₀ := by
        intro j
        constructor
        · rintro ⟨hjS, hjc⟩
          have hlt : (S.filter (· < j)).card < (subsetSeq S).length := by
            rw [length_subsetSeq, hjc]; exact hk
          have hget := getElem_subsetSeq_card_filter_lt hjS hlt
          dsimp only [j₀]
          simpa [hjc] using hget.symm
        · rintro rfl; exact ⟨hj₀S, hj₀_card⟩
      simp [subsetToPartialAssignment, huniq]
    · have hzero : ∀ j : Fin n, ¬ (j ∈ S ∧ (S.filter (· < j)).card = k.1) := by
        rintro j ⟨hjS, hjc⟩
        have := card_filter_lt_lt hjS
        omega
      simp [subsetToPartialAssignment, hzero]
  · intro j k
    dsimp only [subsetToPartialAssignment]
    split_ifs <;> norm_num
  · intro j k
    dsimp only [subsetToPartialAssignment]
    split_ifs <;> simp

private theorem subsetNetProfit_le_partialAssignmentObj {n : ℕ} (inst : UJSSPInstance n)
    (S : Finset (Fin n)) :
    subsetNetProfit inst S ≤ assignmentObj inst (subsetToPartialAssignment S) := by
  rw [assignmentObj, subsetNetProfit_eq, subsetReward_eq_sum_lt, subsetCost_eq_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl S]
  have hcompl : 0 ≤ ∑ j ∈ Sᶜ, ∑ k : Fin n, ubMatrix inst j k * subsetToPartialAssignment S j k :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (ubMatrix_nonneg inst j k) ((subsetToPartialAssignment_feasible S).1.2.2 j k)
  have hS_le :
      ∑ j ∈ S, (inst.prob j * inst.reward j * (∏ i ∈ S.filter (· < j), inst.prob i) -
        inst.cost j) ≤
      ∑ j ∈ S, ∑ k : Fin n, ubMatrix inst j k * subsetToPartialAssignment S j k := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hk_le : (S.filter (· < j)).card ≤ j.1 := by
      have hsub : S.filter (· < j) ⊆ Finset.univ.filter (· < j) :=
        Finset.filter_subset_filter _ (Finset.subset_univ S)
      exact (Finset.card_le_card hsub).trans_eq (card_univ_filter_lt j)
    let k₀ : Fin n := ⟨(S.filter (· < j)).card, hk_le.trans_lt j.2⟩
    have hsum_k :
        ∑ k : Fin n, ubMatrix inst j k * subsetToPartialAssignment S j k = ubMatrix inst j k₀ := by
      have huniq : ∀ k : Fin n, (j ∈ S ∧ (S.filter (· < j)).card = k.1) ↔ k = k₀ := fun k =>
        ⟨fun h => Fin.ext h.2.symm, fun h => ⟨hj, h ▸ rfl⟩⟩
      simp [subsetToPartialAssignment, huniq]
    rw [hsum_k]
    have hprod_le : subsetProd inst (S.filter (· < j)) ≤ topKPrefixProd inst j k₀.1 :=
      subsetProd_le_topKPrefixProd inst fun i hi => (Finset.mem_filter.mp hi).2
    rw [subsetProd_eq_prod] at hprod_le
    unfold ubMatrix
    simp only [show k₀.1 ≤ j.1 from hk_le, ↓reduceIte]
    have hpr := mul_nonneg (inst.prob_nonneg j) (inst.reward_nonneg j)
    have hterm :
        inst.prob j * inst.reward j * (∏ i ∈ S.filter (· < j), inst.prob i) - inst.cost j ≤
          topKPrefixProd inst j k₀.1 * inst.prob j * inst.reward j - inst.cost j := by
      nlinarith
    exact hterm.trans (le_max_right _ _)
  linarith

/-- **Sharp Repair for Section 5 (`uncr:1`)**: under relaxed partial-assignment constraints
(`∑_k x_{jk} ≤ 1`, `∑_j x_{jk} ≤ 1`), adding (`uncr:1`) yields a valid upper bound on `z(S)`. -/
theorem partial_assignment_uncr1_upper_bound {n : ℕ} (inst : UJSSPInstance n)
    (S : Finset (Fin n)) :
    ∃ x : Fin n → Fin n → ℝ,
      IsPartialAssignmentFeasible x ∧
      (∀ j k : Fin n, x j k = 0 ∨ x j k = 1) ∧
      SatisfiesUncr1 x ∧
      subsetNetProfit inst S ≤ assignmentObj inst x := by
  refine ⟨subsetToPartialAssignment S, (subsetToPartialAssignment_feasible S).1,
    (subsetToPartialAssignment_feasible S).2, ?_, subsetNetProfit_le_partialAssignmentObj inst S⟩
  intro j j' k k' hjj' hk'k
  dsimp only [subsetToPartialAssignment]
  split_ifs with h1 h2
  · exfalso
    have hss : S.filter (· < j) ⊂ S.filter (· < j') := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hjj'⟩, fun h => ?_⟩
      have : j ∈ S.filter (· < j) := h ▸ Finset.mem_filter.mpr ⟨h1.1, hjj'⟩
      simp at this
    have hlt := Finset.card_lt_card hss
    have hklt : k'.1 < k.1 := hk'k
    omega
  · norm_num
  · norm_num
  · norm_num

/-- **Sharp Repair for Section 5 (`uncr:2.1`–`uncr:2.4`)**: under relaxed partial-assignment
constraints with the corrected big-M constant `sharpM2` (`M_{2jk} = min {k, n - j + 1}`),
constraints (`uncr:2.1`–`uncr:2.4`) yield a valid upper bound on `z(S)`. -/
theorem partial_assignment_uncr2_upper_bound {n : ℕ} (inst : UJSSPInstance n)
    (S : Finset (Fin n)) :
    ∃ x δ1 δ2 : Fin n → Fin n → ℝ,
      IsPartialAssignmentFeasible x ∧
      (∀ j k : Fin n, x j k = 0 ∨ x j k = 1) ∧
      SatisfiesUncr2With paperM1 sharpM2 x δ1 δ2 ∧
      subsetNetProfit inst S ≤ assignmentObj inst x := by
  let x := subsetToPartialAssignment S
  let δ1 : Fin n → Fin n → ℝ := fun j k => if k.1 + 1 < (S.filter (· < j)).card then 1 else 0
  let δ2 : Fin n → Fin n → ℝ := fun j k => if k.1 + 1 < (S.filter (· < j)).card then 0 else 1
  have hfeas := (subsetToPartialAssignment_feasible S).1
  refine ⟨x, δ1, δ2, hfeas, (subsetToPartialAssignment_feasible S).2, ?_,
    subsetNetProfit_le_partialAssignmentObj inst S⟩
  intro j k _ _
  have hcard_lt : (Finset.univ.filter (· < j)).card = j.1 := card_univ_filter_lt j
  have hcard_ge : (Finset.univ.filter (j ≤ ·)).card = n - j.1 := by
    have hcomp : Finset.univ.filter (j ≤ ·) = (Finset.univ.filter (· < j))ᶜ := by
      ext i; simp [not_lt]
    rw [hcomp]
    have hsum := Finset.card_add_card_compl (Finset.univ.filter (· < j))
    simp only [Fintype.card_fin] at hsum
    omega
  have hcard_le_k : (Finset.univ.filter (· ≤ k)).card = k.1 + 1 := by
    have hbij' : (Finset.univ.filter (· ≤ k)).card = (Finset.range (k.1 + 1)).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        have hle : i.1 ≤ k.1 := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by omega)
      · intro a _ b _ hab; exact Fin.ext hab
      · intro m hm
        have hm' : m < k.1 + 1 := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change m ≤ k.1; omega⟩,
          rfl⟩
    simpa using hbij'
  have hcard_gt_k : (Finset.univ.filter (k < ·)).card = n - (k.1 + 1) := by
    have hcomp : Finset.univ.filter (k < ·) = (Finset.univ.filter (· ≤ k))ᶜ := by
      ext i; simp [not_le]
    rw [hcomp]
    have hsum := Finset.card_add_card_compl (Finset.univ.filter (· ≤ k))
    simp only [Fintype.card_fin] at hsum
    omega
  have hsum1_le :
      (∑ j' ∈ Finset.univ.filter (· < j), ∑ k' ∈ Finset.univ.filter (k < ·), x j' k') ≤
        paperM1 j k := by
    have hle_j :
        (∑ j' ∈ Finset.univ.filter (· < j), ∑ k' ∈ Finset.univ.filter (k < ·), x j' k') ≤
          ((j.1 + 1 : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ j' ∈ Finset.univ.filter (· < j), ∑ k' : Fin n, x j' k' :=
          Finset.sum_le_sum fun j' _ =>
            Finset.sum_le_univ_sum_of_nonneg fun k' => hfeas.2.2 j' k'
        _ ≤ ∑ _j' ∈ Finset.univ.filter (· < j), (1 : ℝ) :=
          Finset.sum_le_sum fun j' _ => hfeas.1 j'
        _ = (j.1 : ℝ) := by simp [hcard_lt]
        _ ≤ ((j.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hle_k :
        (∑ j' ∈ Finset.univ.filter (· < j), ∑ k' ∈ Finset.univ.filter (k < ·), x j' k') ≤
          ((n - (k.1 + 1) : ℕ) : ℝ) := by
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ k' ∈ Finset.univ.filter (k < ·), ∑ j' : Fin n, x j' k' :=
          Finset.sum_le_sum fun k' _ =>
            Finset.sum_le_univ_sum_of_nonneg fun j' => hfeas.2.2 j' k'
        _ ≤ ∑ _k' ∈ Finset.univ.filter (k < ·), (1 : ℝ) :=
          Finset.sum_le_sum fun k' _ => hfeas.2.1 k'
        _ = ((n - (k.1 + 1) : ℕ) : ℝ) := by simp [hcard_gt_k]
    unfold paperM1
    rw [Nat.cast_min]
    exact le_min hle_k hle_j
  have hsum2_le :
      (∑ j' ∈ Finset.univ.filter (j ≤ ·), ∑ k' ∈ Finset.univ.filter (· ≤ k), x j' k') ≤
        sharpM2 j k := by
    have hle_j :
        (∑ j' ∈ Finset.univ.filter (j ≤ ·), ∑ k' ∈ Finset.univ.filter (· ≤ k), x j' k') ≤
          ((n - j.1 : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ j' ∈ Finset.univ.filter (j ≤ ·), ∑ k' : Fin n, x j' k' :=
          Finset.sum_le_sum fun j' _ =>
            Finset.sum_le_univ_sum_of_nonneg fun k' => hfeas.2.2 j' k'
        _ ≤ ∑ _j' ∈ Finset.univ.filter (j ≤ ·), (1 : ℝ) :=
          Finset.sum_le_sum fun j' _ => hfeas.1 j'
        _ = ((n - j.1 : ℕ) : ℝ) := by simp [hcard_ge]
    have hle_k :
        (∑ j' ∈ Finset.univ.filter (j ≤ ·), ∑ k' ∈ Finset.univ.filter (· ≤ k), x j' k') ≤
          ((k.1 + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ k' ∈ Finset.univ.filter (· ≤ k), ∑ j' : Fin n, x j' k' :=
          Finset.sum_le_sum fun k' _ =>
            Finset.sum_le_univ_sum_of_nonneg fun j' => hfeas.2.2 j' k'
        _ ≤ ∑ _k' ∈ Finset.univ.filter (· ≤ k), (1 : ℝ) :=
          Finset.sum_le_sum fun k' _ => hfeas.2.1 k'
        _ = ((k.1 + 1 : ℕ) : ℝ) := by simp [hcard_le_k]
    unfold sharpM2
    rw [Nat.cast_min]
    exact le_min hle_k hle_j
  by_cases hcond : k.1 + 1 < (S.filter (· < j)).card
  · simp only [δ1, δ2, hcond, ↓reduceIte, mul_one, mul_zero, add_zero, le_refl, or_true, true_or,
      and_true]
    refine ⟨hsum1_le, ?_⟩
    have hzero :
        ∑ j' ∈ Finset.univ.filter (j ≤ ·), ∑ k' ∈ Finset.univ.filter (· ≤ k), x j' k' = 0 := by
      refine Finset.sum_eq_zero fun j' hj' => Finset.sum_eq_zero fun k' hk' => ?_
      have hjj' : j ≤ j' := (Finset.mem_filter.mp hj').2
      have hk'k : k' ≤ k := (Finset.mem_filter.mp hk').2
      have hsub : S.filter (· < j) ⊆ S.filter (· < j') := fun a ha =>
        Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp ha).1, lt_of_lt_of_le (Finset.mem_filter.mp ha).2 hjj'⟩
      have hcle : (S.filter (· < j)).card ≤ (S.filter (· < j')).card := Finset.card_le_card hsub
      have hk'val : k'.1 ≤ k.1 := hk'k
      dsimp only [x, subsetToPartialAssignment]
      exact ite_eq_right (by omega)
    rw [hzero]
  · simp only [δ1, δ2, hcond, ↓reduceIte, mul_one, mul_zero, zero_add, le_refl, or_true, true_or,
      and_true]
    refine ⟨?_, hsum2_le⟩
    have hzero :
        ∑ j' ∈ Finset.univ.filter (· < j), ∑ k' ∈ Finset.univ.filter (k < ·), x j' k' = 0 := by
      refine Finset.sum_eq_zero fun j' hj' => Finset.sum_eq_zero fun k' hk' => ?_
      have hj'j : j' < j := (Finset.mem_filter.mp hj').2
      have hkk' : k < k' := (Finset.mem_filter.mp hk').2
      dsimp only [x, subsetToPartialAssignment]
      split_ifs with h1
      · exfalso
        have hss : S.filter (· < j') ⊂ S.filter (· < j) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun a ha => Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.trans hj'j⟩, fun h => ?_⟩
          have : j' ∈ S.filter (· < j') := h ▸ Finset.mem_filter.mpr ⟨h1.1, hj'j⟩
          simp at this
        have hclt := Finset.card_lt_card hss
        have hklt : k.1 < k'.1 := hkk'
        omega
      · rfl
    rw [hzero]

end UpperBound

/-! ## Section 6: Backward Dynamic Programming for Integer Costs -/

section DynamicProgramming

/-- A UJSSP instance whose job selection costs are natural numbers (`c_j ∈ ℕ`). -/
@[ext]
structure IntCostUJSSP (n : ℕ) extends UJSSPInstance n where
  /-- Integer selection cost `c_j ∈ ℕ` of job `j`. -/
  costNat : Fin n → ℕ
  /-- Consistency of `cost` with `costNat`. -/
  cost_eq_nat : ∀ j : Fin n, cost j = (costNat j : ℝ)

/-- Total integer cost `∑_j c_j` of all jobs in `inst`. -/
def dpTotalCost {n : ℕ} (inst : IntCostUJSSP n) : ℕ :=
  ∑ j : Fin n, inst.costNat j

/-- Backward DP value function `g(b, i)` (Section 6, lines 387–400): maximum attainable expected
reward from suffix jobs `{i, …, n - 1}` within integer budget `b`. Indexed by `0 ≤ i ≤ n` with
base `dpValue inst b n = 0`. -/
def dpValue {n : ℕ} (inst : IntCostUJSSP n) (b i : ℕ) : ℝ :=
  if h : i < n then
    let j : Fin n := ⟨i, h⟩
    if b < inst.costNat j then
      dpValue inst b (i + 1)
    else
      max (dpValue inst b (i + 1))
        (inst.prob j * (inst.reward j + dpValue inst (b - inst.costNat j) (i + 1)))
  else
    0
termination_by n - i

/-- Base case `g(b, n) = 0` after the last job. -/
theorem dpValue_ge {n : ℕ} (inst : IntCostUJSSP n) (b i : ℕ) (h : n ≤ i) :
    dpValue inst b i = 0 := by
  rw [dpValue, dite_eq_right (not_lt.mpr h)]

/-- Last-job formula (`main.tex:387-392`): for `n = m + 1`, `g(b, m)` is `0` if `b < c_m` and
`π_m r_m` if `c_m ≤ b`. -/
theorem dpValue_last {m : ℕ} (inst : IntCostUJSSP (m + 1)) (b : ℕ) :
    dpValue inst b m =
      if b < inst.costNat ⟨m, Nat.lt_succ_self m⟩ then 0
      else inst.prob ⟨m, Nat.lt_succ_self m⟩ * inst.reward ⟨m, Nat.lt_succ_self m⟩ := by
  rw [dpValue, dite_eq_left (Nat.lt_succ_self m)]
  dsimp only
  rw [dpValue_ge inst b (m + 1) le_rfl, dpValue_ge inst _ (m + 1) le_rfl, add_zero]
  split_ifs
  · rfl
  · exact max_eq_right (inst.prob_mul_reward_nonneg _)

/-- Recurrence step (`main.tex:395-400`) for `i < n`. -/
theorem dpValue_step {n : ℕ} (inst : IntCostUJSSP n) (b : ℕ) {i : ℕ} (hi : i < n) :
    dpValue inst b i =
      if b < inst.costNat ⟨i, hi⟩ then
        dpValue inst b (i + 1)
      else
        max (dpValue inst b (i + 1))
          (inst.prob ⟨i, hi⟩ *
            (inst.reward ⟨i, hi⟩ + dpValue inst (b - inst.costNat ⟨i, hi⟩) (i + 1))) := by
  rw [dpValue, dite_eq_left hi]

/-- **DP Value-Function Exactness (`main.tex:384-403`)**: for every budget `b` and suffix start
`i ≤ n`, `dpValue inst b i` equals the maximum expected reward `R(S)` over all subsets
`S ⊆ {j | i ≤ j}` with total cost `∑_{j ∈ S} c_j ≤ b`. -/
theorem dpValue_eq_max_reward {n : ℕ} (inst : IntCostUJSSP n) (i : ℕ) (hi : i ≤ n) :
    ∀ b : ℕ,
      (∀ S : Finset (Fin n), (∀ j ∈ S, i ≤ j.1) → (∑ j ∈ S, inst.costNat j ≤ b) →
        subsetReward inst.toUJSSPInstance S ≤ dpValue inst b i) ∧
      (∃ S : Finset (Fin n), (∀ j ∈ S, i ≤ j.1) ∧ (∑ j ∈ S, inst.costNat j ≤ b) ∧
        dpValue inst b i = subsetReward inst.toUJSSPInstance S) := by
  suffices h : ∀ d : ℕ, d ≤ n → ∀ b : ℕ,
      (∀ S : Finset (Fin n), (∀ j ∈ S, n - d ≤ j.1) → (∑ j ∈ S, inst.costNat j ≤ b) →
        subsetReward inst.toUJSSPInstance S ≤ dpValue inst b (n - d)) ∧
      (∃ S : Finset (Fin n), (∀ j ∈ S, n - d ≤ j.1) ∧ (∑ j ∈ S, inst.costNat j ≤ b) ∧
        dpValue inst b (n - d) = subsetReward inst.toUJSSPInstance S) by
    simpa [Nat.sub_sub_self hi] using h (n - i) (Nat.sub_le n i)
  intro d
  induction d with
  | zero =>
    intro _ b
    rw [Nat.sub_zero, dpValue_ge inst b n le_rfl]
    refine ⟨fun S hS _ => ?_, ⟨∅, by simp, by simp, by simp⟩⟩
    have hEmpty : S = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false]
      intro hj
      have := hS j hj
      omega
    simp [hEmpty]
  | succ d ih =>
    intro hd b
    have hlt : n - (d + 1) < n := by omega
    have hsucc : n - (d + 1) + 1 = n - d := by omega
    let j₀ : Fin n := ⟨n - (d + 1), hlt⟩
    have ih_b := ih (by omega) b
    constructor
    · intro S hS hcost
      rw [dpValue_step inst b hlt, hsucc]
      by_cases hj₀ : j₀ ∈ S
      · have hc_le : inst.costNat j₀ ≤ b := by
          have h1 : inst.costNat j₀ ≤ ∑ j ∈ S, inst.costNat j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀
          omega
        have hnotlt : ¬ b < inst.costNat ⟨n - (d + 1), hlt⟩ := not_lt.mpr hc_le
        simp only [hnotlt, ↓reduceIte]
        set S' := S.erase j₀
        have hS'_ge : ∀ j ∈ S', n - d ≤ j.1 := by
          intro j hj
          have hjS := Finset.mem_of_mem_erase hj
          have hjne := Finset.ne_of_mem_erase hj
          have hge := hS j hjS
          have hval_ne : j.1 ≠ n - (d + 1) := fun h => hjne (Fin.ext h)
          omega
        have hS'_cost : ∑ j ∈ S', inst.costNat j ≤ b - inst.costNat j₀ := by
          have hsum := Finset.add_sum_erase S inst.costNat hj₀
          dsimp only [S']
          omega
        have hS_ins : S = insert j₀ S' := (Finset.insert_erase hj₀).symm
        have hlt_all : ∀ s ∈ S', j₀ < s := fun s hs => by
          have := hS'_ge s hs
          change n - (d + 1) < s.1
          omega
        have hrew : subsetReward inst.toUJSSPInstance S =
            inst.prob j₀ * (inst.reward j₀ + subsetReward inst.toUJSSPInstance S') := by
          conv_lhs => rw [hS_ins]
          exact subsetReward_insert_lt inst.toUJSSPInstance hlt_all
        have hih' := (ih (by omega) (b - inst.costNat j₀)).1 S' hS'_ge hS'_cost
        rw [hrew]
        exact (mul_le_mul_of_nonneg_left (by linarith) (inst.prob_nonneg j₀)).trans
          (le_max_right _ _)
      · have hS_ge : ∀ j ∈ S, n - d ≤ j.1 := by
          intro j hj
          have hge := hS j hj
          have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
          have hval_ne : j.1 ≠ n - (d + 1) := fun h => hne (Fin.ext h)
          omega
        have hle := ih_b.1 S hS_ge hcost
        split_ifs
        · exact hle
        · exact hle.trans (le_max_left _ _)
    · rw [dpValue_step inst b hlt, hsucc]
      obtain ⟨S₁, hS₁_ge, hS₁_cost, hS₁_eq⟩ := ih_b.2
      by_cases hlt_c : b < inst.costNat ⟨n - (d + 1), hlt⟩
      · simp only [hlt_c, ↓reduceIte]
        exact ⟨S₁, fun j hj => by have := hS₁_ge j hj; omega, hS₁_cost, hS₁_eq⟩
      · simp only [hlt_c, ↓reduceIte]
        obtain ⟨S₂, hS₂_ge, hS₂_cost, hS₂_eq⟩ := (ih (by omega) (b - inst.costNat j₀)).2
        by_cases hcmp : dpValue inst b (n - d) ≤
            inst.prob j₀ * (inst.reward j₀ + dpValue inst (b - inst.costNat j₀) (n - d))
        · rw [max_eq_right hcmp]
          have hlt_all : ∀ s ∈ S₂, j₀ < s := fun s hs => by
            have := hS₂_ge s hs
            change n - (d + 1) < s.1
            omega
          have hj₀_not : j₀ ∉ S₂ := fun h => (hlt_all j₀ h).ne rfl
          refine ⟨insert j₀ S₂, ?_, ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj2
            · exact le_rfl
            · have := hS₂_ge j hj2; omega
          · rw [Finset.sum_insert hj₀_not]
            dsimp only [j₀] at hS₂_cost ⊢
            omega
          · rw [subsetReward_insert_lt inst.toUJSSPInstance hlt_all, hS₂_eq]
        · rw [max_eq_left (le_of_not_ge hcmp)]
          exact ⟨S₁, fun j hj => by have := hS₁_ge j hj; omega, hS₁_cost, hS₁_eq⟩

/-- Optimal net profit computed by the Section 6 DP: `max_{0 ≤ b ≤ ∑ c_j} (g(b, 0) - b)`. -/
noncomputable def dpOpt {n : ℕ} (inst : IntCostUJSSP n) : ℝ :=
  ((Finset.range (dpTotalCost inst + 1)).image fun b => dpValue inst b 0 - (b : ℝ)).max'
    (Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)))

/-- **Exactness of the Section 6 DP (`main.tex:410-414`)**: `dpOpt inst` equals the maximum UJSSP
net profit over all subsets `S ⊆ Fin n`, and is attained by an optimal subset. -/
theorem dpOpt_eq_max_netProfit {n : ℕ} (inst : IntCostUJSSP n) :
    (∀ S : Finset (Fin n), subsetNetProfit inst.toUJSSPInstance S ≤ dpOpt inst) ∧
    (∃ S : Finset (Fin n),
      dpOpt inst = subsetNetProfit inst.toUJSSPInstance S ∧
        IsOptimalSubset inst.toUJSSPInstance S) := by
  have h0 := dpValue_eq_max_reward inst 0 (Nat.zero_le n)
  have hupper : ∀ S : Finset (Fin n), subsetNetProfit inst.toUJSSPInstance S ≤ dpOpt inst := by
    intro S
    set b := ∑ j ∈ S, inst.costNat j
    have hb_le : b ≤ dpTotalCost inst :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hrew := (h0 b).1 S (fun _ _ => Nat.zero_le _) le_rfl
    have hcost : subsetCost inst.toUJSSPInstance S = (b : ℝ) := by
      rw [subsetCost_eq_sum]
      simp only [b, Nat.cast_sum, inst.cost_eq_nat]
    have hmem : dpValue inst b 0 - (b : ℝ) ∈
        (Finset.range (dpTotalCost inst + 1)).image fun b => dpValue inst b 0 - (b : ℝ) :=
      Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr (by omega), rfl⟩
    have hle_max : dpValue inst b 0 - (b : ℝ) ≤ dpOpt inst := Finset.le_max' _ _ hmem
    rw [subsetNetProfit_eq, hcost]
    linarith
  have hmax_mem : dpOpt inst ∈
      (Finset.range (dpTotalCost inst + 1)).image fun b => dpValue inst b 0 - (b : ℝ) :=
    Finset.max'_mem _ _
  obtain ⟨bOpt, _, hbOpt_eq⟩ := Finset.mem_image.mp hmax_mem
  obtain ⟨SOpt, _, hSOpt_cost, hSOpt_rew⟩ := (h0 bOpt).2
  have hcost_le : subsetCost inst.toUJSSPInstance SOpt ≤ (bOpt : ℝ) := by
    rw [subsetCost_eq_sum]
    have : ((∑ j ∈ SOpt, inst.costNat j : ℕ) : ℝ) ≤ (bOpt : ℝ) := by exact_mod_cast hSOpt_cost
    simpa [Nat.cast_sum, inst.cost_eq_nat] using this
  have hSOpt_ge : dpOpt inst ≤ subsetNetProfit inst.toUJSSPInstance SOpt := by
    rw [← hbOpt_eq, hSOpt_rew, subsetNetProfit_eq]
    linarith
  have hSOpt_eq : dpOpt inst = subsetNetProfit inst.toUJSSPInstance SOpt :=
    le_antisymm hSOpt_ge (hupper SOpt)
  refine ⟨hupper, SOpt, hSOpt_eq, ?_⟩
  rw [isOptimalSubset_iff]
  intro T
  rw [← hSOpt_eq]
  exact hupper T

/-- **DP State-Space Bound (`main.tex:415`)**: the number of DP states `(b, i)` is
`(n + 1) * (∑ c_j + 1) ≤ (n + 1) * (n * c_max + 1)`. -/
theorem dp_state_count_le {n : ℕ} (inst : IntCostUJSSP n) {cMax : ℕ}
    (hc : ∀ j : Fin n, inst.costNat j ≤ cMax) :
    (n + 1) * (dpTotalCost inst + 1) ≤ (n + 1) * (n * cMax + 1) := by
  have hsum : dpTotalCost inst ≤ n * cMax := by
    unfold dpTotalCost
    calc
      ∑ j : Fin n, inst.costNat j ≤ ∑ _j : Fin n, cMax := Finset.sum_le_sum fun j _ => hc j
      _ = n * cMax := by simp
  exact Nat.mul_le_mul_left (n + 1) (Nat.add_le_add_right hsum 1)

end DynamicProgramming

end Papers.arxiv_2511_17105
