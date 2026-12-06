module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Münch, Stephen Raach, "An Exact
   Solver for Submodular Knapsack Problems", arXiv:2507.16149, https://arxiv.org/abs/2507.16149.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16149.FractionalKnapsack

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Ring

/-!
# Acceleration Techniques: Lazy Evaluations, Early Pruning, and Candidate Reduction

This module formalizes Section 3 of Sabine Münch and Stephen Raach, *An Exact Solver for
Maximizing a Submodular Function Subject to a Knapsack Constraint* (`arXiv:2507.16149`,
`main.tex:328-575`).

## Main definitions

- `DecisionFn`, `lazyEvalScheme`, `lazyRelMarginalGain`, `SKMInstance.lv`,
  `SKMInstance.averageDecisionRule`, `SKMInstance.IsLazyGreedyList`,
  `SKMInstance.IsLazyGreedyOrderRel`: Lazy Evaluations (Section 3.1, Definitions 9–13,
  `main.tex:352-407`).
- `EarlyPruningCond`, `EarlyNoPruningCond`: Early Pruning and Early No-Pruning conditions
  (Section 3.2, Definition 14, `main.tex:488-492`).
- `reductionSet`: reduction set `R^k(S)` (Section 3.3, Definition 15, `main.tex:527-532`).

## Main results

- `elemMarginalGain_le_lazyEvalScheme`, `fkv_le_lv`, `val_union_le_lv`: soundness of lazy
  evaluation upper bounds (`main.tex:370`, `382`).
- `fkv_eq_of_earlyPruningThreshold`, `theorem_earlyPruning`: Theorem 1 (`th15`,
  `main.tex:460-483`) and Early No-Pruning impossibility (`main.tex:496-497`).
- `theorem_candidateReduction`: Theorem 2 (`th13`, `main.tex:540-554`).
- `reductionSet_inherited`, `candidateReduction_pruning_sound`: inheritance of reduction sets
  to child nodes and validity of the reduced pruning test `FKV(S, C(S) \ R(S^P)) ≤ s*`
  (`main.tex:573-574`).
-/

public section

namespace Papers.arxiv_2507_16149

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {inst : SKMInstance ι}

/-! ## Section 3.1: Lazy Evaluations (`main.tex:339-444`) -/

section LazyEvaluations

/-- A decision function `π^S : C(S) → {0, 1}` for nonempty feasible nodes `S`,
modeled as a `Bool`-valued map with `true` corresponding to `1` and `false` to `0`
(Definition 9, `main.tex:352-354`). -/
abbrev DecisionFn (inst : SKMInstance ι) : Type _ :=
  (S : Finset ι) → inst.IsFeasible S → S.Nonempty → ι → Bool

/-- Lazy evaluation scheme `u^T_S(c)` on a basic search tree `T` with decision function `π`
(Definition 10, `main.tex:358-367`): `u^T_∅(c) = f({c})`, and for `S ≠ ∅`,
`u^T_S(c) = π^S(c) f(c | S) + (1 - π^S(c)) u^T_{S^P}(c)`. -/
noncomputable def lazyEvalScheme (T : BasicSearchTree inst) (π : DecisionFn inst)
    (S : Finset ι) (hS : inst.IsFeasible S) (c : ι) : ℝ :=
  if hne : S.Nonempty then
    let p : ℝ := if π S hS hne c then 1 else 0
    p * inst.elemMarginalGain c S +
      (1 - p) * lazyEvalScheme T π (T.parent S hS hne) (T.parent_feasible hS hne) c
  else
    inst.val {c}
termination_by S.card
decreasing_by
  exact T.parent_card_lt hS hne

theorem lazyEvalScheme_empty (T : BasicSearchTree inst) (π : DecisionFn inst) (c : ι) :
    lazyEvalScheme T π ∅ inst.isFeasible_empty c = inst.val {c} := by
  have h : lazyEvalScheme T π ∅ inst.isFeasible_empty c =
      if hne : (∅ : Finset ι).Nonempty then
        (if π ∅ inst.isFeasible_empty hne c then (1 : ℝ) else 0) * inst.elemMarginalGain c ∅ +
          (1 - if π ∅ inst.isFeasible_empty hne c then (1 : ℝ) else 0) *
            lazyEvalScheme T π (T.parent ∅ inst.isFeasible_empty hne)
              (T.parent_feasible inst.isFeasible_empty hne) c
      else inst.val {c} := by
    rw [lazyEvalScheme]
  simp [h]

theorem lazyEvalScheme_nonempty (T : BasicSearchTree inst) (π : DecisionFn inst)
    {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty) (c : ι) :
    lazyEvalScheme T π S hS c =
      (if π S hS hne c then (1 : ℝ) else 0) * inst.elemMarginalGain c S +
        (1 - if π S hS hne c then (1 : ℝ) else 0) *
          lazyEvalScheme T π (T.parent S hS hne) (T.parent_feasible hS hne) c := by
  have h : lazyEvalScheme T π S hS c =
      if hne' : S.Nonempty then
        (if π S hS hne' c then (1 : ℝ) else 0) * inst.elemMarginalGain c S +
          (1 - if π S hS hne' c then (1 : ℝ) else 0) *
            lazyEvalScheme T π (T.parent S hS hne') (T.parent_feasible hS hne') c
      else inst.val {c} := by
    rw [lazyEvalScheme]
  simpa [hne] using h

/-- Lazy relative marginal gain `u^T_S(c) / w_c` (Definition 10, `main.tex:366`). -/
noncomputable def lazyRelMarginalGain (T : BasicSearchTree inst) (π : DecisionFn inst)
    (S : Finset ι) (hS : inst.IsFeasible S) (c : ι) : ℝ :=
  lazyEvalScheme T π S hS c / inst.weight c

theorem lazyRelMarginalGain_eq_div (T : BasicSearchTree inst) (π : DecisionFn inst)
    (S : Finset ι) (hS : inst.IsFeasible S) (c : ι) :
    lazyRelMarginalGain T π S hS c = lazyEvalScheme T π S hS c / inst.weight c := by rfl

/-- Every lazy evaluation scheme provides an upper bound on the true marginal gain:
`f(c | S) ≤ u^T_S(c)` (`main.tex:370`). -/
theorem elemMarginalGain_le_lazyEvalScheme (T : BasicSearchTree inst) (π : DecisionFn inst)
    (S : Finset ι) (hS : inst.IsFeasible S) (c : ι) :
    inst.elemMarginalGain c S ≤ lazyEvalScheme T π S hS c := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hne : S.Nonempty
    · rw [lazyEvalScheme_nonempty T π hS hne c]
      have hP_feas := T.parent_feasible hS hne
      have hP_lt : (T.parent S hS hne).card < n := hn ▸ T.parent_card_lt hS hne
      have hih := ih (T.parent S hS hne).card hP_lt (T.parent S hS hne) hP_feas rfl
      have hsub := inst.elemMarginalGain_le_of_subset (T.parent_subset hS hne) c
      cases π S hS hne c
      · simp; linarith
      · simp
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hS0
      rw [lazyEvalScheme_empty, inst.elemMarginalGain_empty]

theorem lazyEvalScheme_nonneg (T : BasicSearchTree inst) (π : DecisionFn inst)
    (S : Finset ι) (hS : inst.IsFeasible S) (c : ι) :
    0 ≤ lazyEvalScheme T π S hS c :=
  (inst.elemMarginalGain_nonneg c S).trans (elemMarginalGain_le_lazyEvalScheme T π S hS c)

theorem lazyEvalScheme_le_parent (T : BasicSearchTree inst) (π : DecisionFn inst)
    {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty) (c : ι) :
    lazyEvalScheme T π S hS c ≤
      lazyEvalScheme T π (T.parent S hS hne) (T.parent_feasible hS hne) c := by
  rw [lazyEvalScheme_nonempty T π hS hne c]
  have hsub := inst.elemMarginalGain_le_of_subset (T.parent_subset hS hne) c
  have hpar := elemMarginalGain_le_lazyEvalScheme T π (T.parent S hS hne)
    (T.parent_feasible hS hne) c
  cases π S hS hne c
  · simp
  · simp; linarith

/-- Lazy fractional knapsack value `LV(S, J, u)` of Definition 11 (`main.tex:374-380`). -/
noncomputable def SKMInstance.lv (inst : SKMInstance ι) (u : ι → ℝ) (S J : Finset ι) : ℝ :=
  inst.val S + fracKnapsackVal inst.weight u (inst.budget - inst.setWeight S) J

theorem SKMInstance.lv_eq_add_fracKnapsackVal (inst : SKMInstance ι) (u : ι → ℝ)
    (S J : Finset ι) :
    inst.lv u S J =
      inst.val S + fracKnapsackVal inst.weight u (inst.budget - inst.setWeight S) J := by rfl

/-- Any upper bound `u ≥ f(· | S)` satisfies `FKV(S, J) ≤ LV(S, J, u)` (`main.tex:382`). -/
theorem SKMInstance.fkv_le_lv_of_le (inst : SKMInstance ι) {u : ι → ℝ} {S J : Finset ι}
    (hS : inst.IsFeasible S) (hu : ∀ c ∈ J, inst.elemMarginalGain c S ≤ u c) :
    inst.fkv S J ≤ inst.lv u S J := by
  rw [inst.fkv_eq_add_linRelaxVal, inst.linRelaxVal_eq_fracKnapsackVal,
    inst.lv_eq_add_fracKnapsackVal]
  refine add_le_add_right ?_ (inst.val S)
  exact fracKnapsackVal_mono_val (inst.budget_sub_setWeight_nonneg hS)
    (fun c hc ↦ (inst.elemMarginalGain_nonneg c S).trans (hu c hc)) hu

/-- For any lazy evaluation scheme `u^T_S` on a basic search tree `T`,
`FKV(S, J) ≤ LV(S, J, u^T_S)` (`main.tex:382`). -/
theorem fkv_le_lv (T : BasicSearchTree inst) (π : DecisionFn inst)
    {S : Finset ι} (hS : inst.IsFeasible S) (J : Finset ι) :
    inst.fkv S J ≤ inst.lv (lazyEvalScheme T π S hS) S J :=
  inst.fkv_le_lv_of_le hS fun c _ ↦ elemMarginalGain_le_lazyEvalScheme T π S hS c

/-- Pruning soundness of `LV` (`main.tex:382`): for any `X ⊆ J` with `w(X) ≤ B - w(S)`,
`f(S ∪ X) ≤ LV(S, J, u^T_S)`. -/
theorem val_union_le_lv (T : BasicSearchTree inst) (π : DecisionFn inst)
    {S J X : Finset ι} (hS : inst.IsFeasible S)
    (hXJ : X ⊆ J) (hwt : inst.setWeight X ≤ inst.budget - inst.setWeight S) :
    inst.val (S ∪ X) ≤ inst.lv (lazyEvalScheme T π S hS) S J :=
  (inst.val_union_le_fkv hS hXJ hwt).trans (fkv_le_lv T π hS J)

/-- Average decision rule `π^S(c)` of Definition 12 (`main.tex:385-394`): returns `true` (`1`)
iff `u_{S^P}(c) / w_c ≥ (k(S) - f(S)) / (B - w(S))`, and `false` (`0`) otherwise. -/
noncomputable def SKMInstance.averageDecisionRule (inst : SKMInstance ι)
    (k : Finset ι → ℝ) (uParent : ι → ℝ) (S : Finset ι) (c : ι) : Bool :=
  @decide ((k S - inst.val S) / (inst.budget - inst.setWeight S) ≤ uParent c / inst.weight c)
    (Classical.propDecidable _)

theorem SKMInstance.averageDecisionRule_eq_true_iff (inst : SKMInstance ι)
    (k : Finset ι → ℝ) (uParent : ι → ℝ) (S : Finset ι) (c : ι) :
    inst.averageDecisionRule k uParent S c = true ↔
      (k S - inst.val S) / (inst.budget - inst.setWeight S) ≤ uParent c / inst.weight c := by
  classical
  change @decide ((k S - inst.val S) / (inst.budget - inst.setWeight S) ≤
    uParent c / inst.weight c) (Classical.propDecidable _) = true ↔ _
  simp

/-- Alignment of the average decision rule with `LV` (`main.tex:397`): if `k(S) ≥ f(S)` and
every `c ∈ J` has `averageDecisionRule = false` (strictly below the average threshold), then
`LV(S, J, uParent) ≤ k(S)`. -/
theorem SKMInstance.lv_le_of_averageDecisionRule_false (inst : SKMInstance ι)
    {k : Finset ι → ℝ} {uParent : ι → ℝ} {S J : Finset ι}
    (hcap : 0 < inst.budget - inst.setWeight S) (hk : inst.val S ≤ k S)
    (hfalse : ∀ c ∈ J, inst.averageDecisionRule k uParent S c = false) :
    inst.lv uParent S J ≤ k S := by
  rw [inst.lv_eq_add_fracKnapsackVal]
  have hbound : fracKnapsackVal inst.weight uParent (inst.budget - inst.setWeight S) J ≤
      k S - inst.val S := by
    refine fracKnapsackVal_le_of_forall hcap.le fun p hp ↦ ?_
    obtain ⟨hp_bounds, hp_wt⟩ := isFracFeasible_iff.mp hp
    set avg := (k S - inst.val S) / (inst.budget - inst.setWeight S)
    have havg_nonneg : 0 ≤ avg := div_nonneg (sub_nonneg.mpr hk) hcap.le
    have hterm : ∀ c ∈ J, p c * uParent c ≤ avg * (p c * inst.weight c) := by
      intro c hc
      have hlt : uParent c / inst.weight c < avg := by
        have hnot : ¬ avg ≤ uParent c / inst.weight c := by
          intro hle
          have htr := (inst.averageDecisionRule_eq_true_iff k uParent S c).mpr hle
          rw [hfalse c hc] at htr
          cases htr
        exact lt_of_not_ge hnot
      have hmul : uParent c ≤ avg * inst.weight c :=
        ((div_lt_iff₀ (inst.weight_pos c)).mp hlt).le
      calc
        p c * uParent c ≤ p c * (avg * inst.weight c) :=
          mul_le_mul_of_nonneg_left hmul (hp_bounds c hc).1
        _ = avg * (p c * inst.weight c) := by ring
    calc
      ∑ c ∈ J, p c * uParent c ≤ ∑ c ∈ J, avg * (p c * inst.weight c) :=
        Finset.sum_le_sum hterm
      _ = avg * ∑ c ∈ J, p c * inst.weight c := (Finset.mul_sum ..).symm
      _ ≤ avg * (inst.budget - inst.setWeight S) :=
        mul_le_mul_of_nonneg_left hp_wt havg_nonneg
      _ = k S - inst.val S := div_mul_cancel₀ _ hcap.ne'
  linarith

/-- A `u_S`-greedy list on `C(S)` (Definition 13, `main.tex:402-407`). -/
def SKMInstance.IsLazyGreedyList (inst : SKMInstance ι) (u : ι → ℝ) (l : List ι) : Prop :=
  IsGreedyList inst.weight u l

theorem SKMInstance.isLazyGreedyList_iff (inst : SKMInstance ι) {u : ι → ℝ} {l : List ι} :
    inst.IsLazyGreedyList u l ↔ IsGreedyList inst.weight u l := by rfl

/-- Relation form of a `u_S`-greedy order on `C(S)` (Definition 13, `main.tex:402-407`). -/
def SKMInstance.IsLazyGreedyOrderRel (inst : SKMInstance ι) (u : ι → ℝ)
    (C : Finset ι) (r : ι → ι → Prop) : Prop :=
  IsGreedyOrderRel inst.weight u C r

/-- Canonical `u`-greedy ordered list of `C`. -/
noncomputable def SKMInstance.lazyGreedyList (inst : SKMInstance ι) (u : ι → ℝ)
    (C : Finset ι) : List ι :=
  finsetSortDesc (fun c ↦ u c / inst.weight c) C

theorem SKMInstance.lazyGreedyList_nodup (inst : SKMInstance ι) (u : ι → ℝ) (C : Finset ι) :
    (inst.lazyGreedyList u C).Nodup :=
  finsetSortDesc_nodup (fun c ↦ u c / inst.weight c) C

theorem SKMInstance.lazyGreedyList_toFinset (inst : SKMInstance ι) (u : ι → ℝ) (C : Finset ι) :
    (inst.lazyGreedyList u C).toFinset = C :=
  finsetSortDesc_toFinset (fun c ↦ u c / inst.weight c) C

theorem SKMInstance.lazyGreedyList_isLazyGreedy (inst : SKMInstance ι) (u : ι → ℝ) (C : Finset ι) :
    inst.IsLazyGreedyList u (inst.lazyGreedyList u C) :=
  inst.isLazyGreedyList_iff.mpr (isGreedyList_iff.mpr (finsetSortDesc_pairwise _ C))

/-- `LV(S, J, u)` equals `f(S)` plus the greedy fractional objective along any `u`-greedy
ordering `l` of `J`. -/
theorem SKMInstance.lv_eq_greedy (inst : SKMInstance ι) {u : ι → ℝ} {S J : Finset ι} {l : List ι}
    (hS : inst.IsFeasible S) (hu : ∀ x ∈ J, 0 ≤ u x)
    (hl_nodup : l.Nodup) (hl_fin : l.toFinset = J) (hl_greedy : inst.IsLazyGreedyList u l) :
    inst.lv u S J =
      inst.val S +
        ∑ x ∈ J, greedyFracSol inst.weight (inst.budget - inst.setWeight S) l x * u x := by
  rw [inst.lv_eq_add_fracKnapsackVal,
    fracKnapsackVal_eq_greedy (inst.budget_sub_setWeight_nonneg hS)
      (fun x _ ↦ inst.weight_pos x) hu hl_nodup hl_fin (inst.isLazyGreedyList_iff.mp hl_greedy)]

end LazyEvaluations

/-! ## Section 3.2: Early Pruning and Theorem 1 (`th15`, `main.tex:446-520`) -/

section EarlyPruning

/-- Key equality in the proof of Theorem 1 (`th15`, `main.tex:471-475`): under the threshold
condition on the critical element `c_{j*}`, the fractional knapsack value on the subset
`U = l.toFinset` equals the full fractional knapsack value on `C(S)`. -/
theorem fkv_eq_of_earlyPruningThreshold (T : BasicSearchTree inst)
    {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty)
    {l : List ι} (hl_nodup : l.Nodup) (hl_sub : l.toFinset ⊆ T.candidateSet S)
    (hl_greedy : inst.IsGreedyListAt S l)
    (hl_wt : inst.budget - inst.setWeight S ≤ inst.setWeight l.toFinset)
    (hcrit : ∀ (hj : criticalIndex inst.weight (inst.budget - inst.setWeight S) l < l.length)
      (c : ι), c ∈ T.candidateSet S \ l.toFinset →
        inst.relMarginalGain c (T.parent S hS hne) ≤
          inst.relMarginalGain l[criticalIndex inst.weight (inst.budget - inst.setWeight S) l] S) :
    inst.fkv S l.toFinset = inst.fkv S (T.candidateSet S) := by
  by_cases hCne : (T.candidateSet S).Nonempty
  · have hWpos : 0 < inst.budget - inst.setWeight S :=
      T.budget_sub_pos_of_candidateSet_nonempty hCne
    rw [inst.fkv_eq_add_linRelaxVal, inst.fkv_eq_add_linRelaxVal,
      inst.linRelaxVal_eq_fracKnapsackVal, inst.linRelaxVal_eq_fracKnapsackVal]
    congr 1
    refine fracKnapsackVal_eq_of_prefix_threshold hWpos
      (fun x _ ↦ inst.weight_pos x) (fun x _ ↦ inst.elemMarginalGain_nonneg x S)
      hl_nodup hl_sub (inst.isGreedyListAt_iff.mp hl_greedy) ?_ ?_
    · rwa [← inst.setWeight_eq_sum]
    · intro hj c hc
      have h1 := inst.relMarginalGain_le_of_subset (T.parent_subset hS hne) c
      have h2 := hcrit hj c hc
      have h3 := h1.trans h2
      simpa only [SKMInstance.relMarginalGain_eq_div] using h3
  · have hCempty : T.candidateSet S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
    have hl_empty : l.toFinset = ∅ := Finset.subset_empty.mp (hCempty ▸ hl_sub)
    rw [hCempty, hl_empty]

/-- General form of **Theorem 1 (`th15`, Early Pruning, `main.tex:460-483`)** without the
redundant global assumptions `k ≥ 0` and `k ≥ f` (since `f(S) ≤ FKV(S, U) ≤ k(S)` already
follows from `hS` and `hl_fkv`). -/
theorem theorem_earlyPruning_general (T : BasicSearchTree inst) (k : Finset ι → ℝ)
    {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty)
    {l : List ι} (hl_nodup : l.Nodup) (hl_sub : l.toFinset ⊆ T.candidateSet S)
    (hl_greedy : inst.IsGreedyListAt S l)
    (hl_wt : inst.budget - inst.setWeight S ≤ inst.setWeight l.toFinset)
    (hl_fkv : inst.fkv S l.toFinset ≤ k S)
    (hcrit : ∀ (hj : criticalIndex inst.weight (inst.budget - inst.setWeight S) l < l.length)
      (c : ι), c ∈ T.candidateSet S \ l.toFinset →
        inst.relMarginalGain c (T.parent S hS hne) ≤
          inst.relMarginalGain l[criticalIndex inst.weight (inst.budget - inst.setWeight S) l] S)
    {X : Finset ι} (hXsub : X ⊆ T.candidateSet S)
    (hXwt : inst.setWeight X ≤ inst.budget - inst.setWeight S) :
    inst.val (S ∪ X) ≤ k S := by
  have heq := fkv_eq_of_earlyPruningThreshold T hS hne hl_nodup hl_sub hl_greedy hl_wt hcrit
  calc
    inst.val (S ∪ X) ≤ inst.fkv S (T.candidateSet S) := inst.val_union_le_fkv hS hXsub hXwt
    _ = inst.fkv S l.toFinset := heq.symm
    _ ≤ k S := hl_fkv

/-- **Theorem 1 (`th15`, Early Pruning, `main.tex:460-483`)**:
Let `(I, f, w, B) ∈ ℐ` with a basic search tree `T = (V, A)`, `k : V → ℝ_{≥ 0}` with `k ≥ f`,
and `∅ ≠ S ∈ V`. Let `U = {c_1, ..., c_i} ⊆ C(S)` be ordered by a greedy order w.r.t. `S` with
`w(U) ≥ B - w(S)` and `FKV(S, U) ≤ k(S)`. If the critical element `c_{j*}` satisfies
`f(c_{j*} | S) / w_{c_{j*}} ≥ f(c | S^P) / w_c` for all `c ∈ C(S) \ U`, then for every
`X ⊆ C(S)` with `w(X) ≤ B - w(S)`, we have `f(S ∪ X) ≤ k(S)`. -/
theorem theorem_earlyPruning (T : BasicSearchTree inst) (k : Finset ι → ℝ)
    (_hk_nonneg : ∀ V', inst.IsFeasible V' → 0 ≤ k V')
    (_hk_ge : ∀ V', inst.IsFeasible V' → inst.val V' ≤ k V')
    {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty)
    {l : List ι} (hl_nodup : l.Nodup) (hl_sub : l.toFinset ⊆ T.candidateSet S)
    (hl_greedy : inst.IsGreedyListAt S l)
    (hl_wt : inst.budget - inst.setWeight S ≤ inst.setWeight l.toFinset)
    (hl_fkv : inst.fkv S l.toFinset ≤ k S)
    (hcrit : ∀ (hj : criticalIndex inst.weight (inst.budget - inst.setWeight S) l < l.length)
      (c : ι), c ∈ T.candidateSet S \ l.toFinset →
        inst.relMarginalGain c (T.parent S hS hne) ≤
          inst.relMarginalGain l[criticalIndex inst.weight (inst.budget - inst.setWeight S) l] S)
    {X : Finset ι} (hXsub : X ⊆ T.candidateSet S)
    (hXwt : inst.setWeight X ≤ inst.budget - inst.setWeight S) :
    inst.val (S ∪ X) ≤ k S :=
  theorem_earlyPruning_general T k hS hne hl_nodup hl_sub hl_greedy hl_wt hl_fkv hcrit hXsub hXwt

/-- Descendant corollary of Theorem 1 (`th15`): under the hypotheses of Theorem 1, every
descendant `D` of `S` in `T` satisfies `f(D) ≤ k(S)`. -/
theorem theorem_earlyPruning_descendant (T : BasicSearchTree inst) (k : Finset ι → ℝ)
    {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty)
    {l : List ι} (hl_nodup : l.Nodup) (hl_sub : l.toFinset ⊆ T.candidateSet S)
    (hl_greedy : inst.IsGreedyListAt S l)
    (hl_wt : inst.budget - inst.setWeight S ≤ inst.setWeight l.toFinset)
    (hl_fkv : inst.fkv S l.toFinset ≤ k S)
    (hcrit : ∀ (hj : criticalIndex inst.weight (inst.budget - inst.setWeight S) l < l.length)
      (c : ι), c ∈ T.candidateSet S \ l.toFinset →
        inst.relMarginalGain c (T.parent S hS hne) ≤
          inst.relMarginalGain l[criticalIndex inst.weight (inst.budget - inst.setWeight S) l] S)
    {D : Finset ι} (hdesc : T.IsDescendant S D) :
    inst.val D ≤ k S := by
  obtain ⟨X, hXsub, hXwt, rfl⟩ := T.isDescendant_spec hS hdesc
  exact theorem_earlyPruning_general T k hS hne hl_nodup hl_sub hl_greedy hl_wt hl_fkv hcrit
    hXsub hXwt

/-- Early pruning conditions for `(S, l)` with current best value `s*`
(Definition 14, `main.tex:488-490`). -/
def EarlyPruningCond (T : BasicSearchTree inst) (S : Finset ι)
    (hS : inst.IsFeasible S) (hne : S.Nonempty) (l : List ι) (sStar : ℝ) : Prop :=
  l.Nodup ∧
  l.toFinset ⊆ T.candidateSet S ∧
  inst.IsGreedyListAt S l ∧
  inst.budget - inst.setWeight S ≤ inst.setWeight l.toFinset ∧
  (∀ (hj : criticalIndex inst.weight (inst.budget - inst.setWeight S) l < l.length) (c : ι),
    c ∈ T.candidateSet S \ l.toFinset →
      inst.relMarginalGain c (T.parent S hS hne) ≤
        inst.relMarginalGain l[criticalIndex inst.weight (inst.budget - inst.setWeight S) l] S) ∧
  inst.fkv S l.toFinset ≤ sStar

theorem earlyPruningCond_iff (T : BasicSearchTree inst) {S : Finset ι}
    (hS : inst.IsFeasible S) (hne : S.Nonempty) {l : List ι} {sStar : ℝ} :
    EarlyPruningCond T S hS hne l sStar ↔
      l.Nodup ∧
      l.toFinset ⊆ T.candidateSet S ∧
      inst.IsGreedyListAt S l ∧
      inst.budget - inst.setWeight S ≤ inst.setWeight l.toFinset ∧
      (∀ (hj : criticalIndex inst.weight (inst.budget - inst.setWeight S) l < l.length) (c : ι),
        c ∈ T.candidateSet S \ l.toFinset →
          inst.relMarginalGain c (T.parent S hS hne) ≤
            inst.relMarginalGain
              l[criticalIndex inst.weight (inst.budget - inst.setWeight S) l] S) ∧
      inst.fkv S l.toFinset ≤ sStar := by rfl

/-- Early no-pruning conditions for `(S, l)` with current best value `s*`
(Definition 14, `main.tex:491-492`). -/
def EarlyNoPruningCond (T : BasicSearchTree inst) (S : Finset ι)
    (hS : inst.IsFeasible S) (hne : S.Nonempty) (l : List ι) (sStar : ℝ) : Prop :=
  l.Nodup ∧
  l.toFinset ⊆ T.candidateSet S ∧
  inst.IsGreedyListAt S l ∧
  inst.budget - inst.setWeight S ≤ inst.setWeight l.toFinset ∧
  (∀ (hj : criticalIndex inst.weight (inst.budget - inst.setWeight S) l < l.length) (c : ι),
    c ∈ T.candidateSet S \ l.toFinset →
      inst.relMarginalGain c (T.parent S hS hne) ≤
        inst.relMarginalGain l[criticalIndex inst.weight (inst.budget - inst.setWeight S) l] S) ∧
  sStar < inst.fkv S l.toFinset

/-- Consequence of the early no-pruning conditions (`main.tex:496`):
`FKV(S, U) = FKV(S, C(S)) > s*`. -/
theorem earlyNoPruningCond_fkv_eq_and_gt (T : BasicSearchTree inst)
    {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty) {l : List ι} {sStar : ℝ}
    (hnp : EarlyNoPruningCond T S hS hne l sStar) :
    inst.fkv S l.toFinset = inst.fkv S (T.candidateSet S) ∧
      sStar < inst.fkv S (T.candidateSet S) := by
  obtain ⟨hnd, hsub, hgr, hwt, hcrit, hgt⟩ := hnp
  have heq := fkv_eq_of_earlyPruningThreshold T hS hne hnd hsub hgr hwt hcrit
  exact ⟨heq, heq ▸ hgt⟩

/-- Impossibility of early pruning after early no-pruning (`main.tex:497`): if `(S, l)` satisfies
the early no-pruning conditions, then NO subset `l'` of `C(S)` can satisfy the early pruning
conditions for `s*`. -/
theorem not_earlyPruningCond_of_earlyNoPruningCond (T : BasicSearchTree inst)
    {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty) {l : List ι} {sStar : ℝ}
    (hnp : EarlyNoPruningCond T S hS hne l sStar) (l' : List ι) :
    ¬ EarlyPruningCond T S hS hne l' sStar := by
  intro hp
  have hgt := (earlyNoPruningCond_fkv_eq_and_gt T hS hne hnp).2
  obtain ⟨hnd', hsub', hgr', hwt', hcrit', hle'⟩ := hp
  have heq' := fkv_eq_of_earlyPruningThreshold T hS hne hnd' hsub' hgr' hwt' hcrit'
  linarith

/-- Suffix maximum property for Algorithm EP (`main.tex:516`): if `l` is ordered by a greedy
order with respect to `P`, then the maximum relative marginal gain w.r.t. `P` over the
remaining suffix `l.drop i` is attained by `l[i]`. -/
theorem relMarginalGain_le_head_drop_of_greedy {P : Finset ι} {l : List ι}
    (hl : inst.IsGreedyListAt P l) {i : ℕ} (hi : i < l.length) {c : ι} (hc : c ∈ l.drop i) :
    inst.relMarginalGain c P ≤ inst.relMarginalGain l[i] P := by
  obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hc
  rw [List.getElem_drop] at hEq
  rw [← hEq]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · have hij : i < i + j := by omega
    have hj_len : i + j < l.length := by
      have := List.length_drop (i := i) (l := l)
      omega
    have hpw := isGreedyList_iff.mp (inst.isGreedyListAt_iff.mp hl)
    have hpair := List.pairwise_iff_getElem.mp hpw i (i + j) hi hj_len hij
    simpa only [SKMInstance.relMarginalGain_eq_div] using hpair

end EarlyPruning

/-! ## Section 3.3: Candidate Reduction and Theorem 2 (`th13`, `main.tex:523-575`) -/

section CandidateReduction

/-- Reduction set `R^k(S) := {c ∈ C(S) | f(c | S) + FKV(S, C(S) \ {c}) ≤ k(S)}`
(Definition 15, `main.tex:527-532`). -/
noncomputable def reductionSet (T : BasicSearchTree inst) (k : Finset ι → ℝ)
    (S : Finset ι) : Finset ι := by
  classical
  exact (T.candidateSet S).filter fun c ↦
    inst.elemMarginalGain c S + inst.fkv S ((T.candidateSet S).erase c) ≤ k S

theorem mem_reductionSet_iff (T : BasicSearchTree inst) (k : Finset ι → ℝ)
    {S : Finset ι} {r : ι} :
    r ∈ reductionSet T k S ↔
      r ∈ T.candidateSet S ∧
        inst.elemMarginalGain r S + inst.fkv S ((T.candidateSet S).erase r) ≤ k S := by
  classical
  change r ∈ (T.candidateSet S).filter (fun c ↦
    inst.elemMarginalGain c S + inst.fkv S ((T.candidateSet S).erase c) ≤ k S) ↔ _
  simp

/-- General form of **Theorem 2 (`th13`, Candidate Reduction, `main.tex:540-554`)** without the
redundant global assumptions `k ≥ 0` and `k ≥ f` (since
`f(S) ≤ f(r | S) + FKV(S, C(S) \ {r}) ≤ k(S)` already follows from `r ∈ R^k(S)`). -/
theorem theorem_candidateReduction_general (T : BasicSearchTree inst) (k : Finset ι → ℝ)
    {S : Finset ι} (hS : inst.IsFeasible S) {r : ι} (hr : r ∈ reductionSet T k S)
    {X : Finset ι} (hXsub : X ⊆ (T.candidateSet S).erase r)
    (hXwt : inst.setWeight X ≤ inst.budget - inst.setWeight (S ∪ {r})) :
    inst.val (S ∪ {r} ∪ X) ≤ k S := by
  obtain ⟨hrC, hrbound⟩ := (mem_reductionSet_iff T k).mp hr
  have hr_not_S : r ∉ S := T.notMem_of_mem_candidateSet hrC
  have hS_sub_SX : S ⊆ S ∪ X := Finset.subset_union_left
  have hwt_X_le : inst.setWeight X ≤ inst.budget - inst.setWeight S := by
    have hEq : S ∪ {r} = insert r S := by ext z; simp
    rw [hEq, inst.setWeight_insert hr_not_S] at hXwt
    linarith [inst.weight_pos r]
  have hfSX : inst.val (S ∪ X) ≤ inst.fkv S ((T.candidateSet S).erase r) :=
    inst.val_union_le_fkv hS hXsub hwt_X_le
  have hdim : inst.elemMarginalGain r (S ∪ X) ≤ inst.elemMarginalGain r S :=
    inst.elemMarginalGain_le_of_subset hS_sub_SX r
  have hEqUnion : S ∪ {r} ∪ X = insert r (S ∪ X) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  rw [hEqUnion]
  rw [inst.elemMarginalGain_eq_sub] at hdim
  linarith

/-- **Theorem 2 (`th13`, Candidate Reduction, `main.tex:540-554`)**:
Let `(I, f, w, B) ∈ ℐ` with a basic search tree `T = (V, A)`, `k : V → ℝ_{≥ 0}` with `k ≥ f`,
`S ∈ V`, and `r ∈ R^k(S)`. Then for any `X ⊆ C(S) \ {r}` with `w(X) ≤ B - w(S ∪ {r})`, we have
`f(S ∪ {r} ∪ X) ≤ k(S)`. -/
theorem theorem_candidateReduction (T : BasicSearchTree inst) (k : Finset ι → ℝ)
    (_hk_nonneg : ∀ V', inst.IsFeasible V' → 0 ≤ k V')
    (_hk_ge : ∀ V', inst.IsFeasible V' → inst.val V' ≤ k V')
    {S : Finset ι} (hS : inst.IsFeasible S) {r : ι} (hr : r ∈ reductionSet T k S)
    {X : Finset ι} (hXsub : X ⊆ (T.candidateSet S).erase r)
    (hXwt : inst.setWeight X ≤ inst.budget - inst.setWeight (S ∪ {r})) :
    inst.val (S ∪ {r} ∪ X) ≤ k S :=
  theorem_candidateReduction_general T k hS hr hXsub hXwt

/-- Descendant corollary of Theorem 2 (`th13`, `main.tex:557`): if `r ∈ R^k(S)`, then every
descendant `D` of `S ∪ {r}` in `T` satisfies `f(D) ≤ k(S)`. -/
theorem theorem_candidateReduction_descendant (T : BasicSearchTree inst) (k : Finset ι → ℝ)
    {S : Finset ι} (hS : inst.IsFeasible S) {r : ι} (hr : r ∈ reductionSet T k S)
    {D : Finset ι} (hdesc : T.IsDescendant (insert r S) D) :
    inst.val D ≤ k S := by
  have hrC : r ∈ T.candidateSet S := ((mem_reductionSet_iff T k).mp hr).1
  have harc : (S, insert r S) ∈ T.arcs := T.mem_candidateSet_iff.mp hrC
  have hSr_feas : inst.IsFeasible (insert r S) := T.feasible_insert_of_mem_candidateSet hrC
  obtain ⟨X, hXsub, hXwt, rfl⟩ := T.isDescendant_spec hSr_feas hdesc
  have hXsub' : X ⊆ (T.candidateSet S).erase r :=
    hXsub.trans (T.candidateSet_insert_subset_erase harc)
  have hEq1 : insert r S = S ∪ {r} := by ext z; simp
  rw [hEq1] at hXwt ⊢
  exact theorem_candidateReduction_general T k hS hr hXsub' hXwt

/-- **Reduction-set inheritance along tree edges** (`main.tex:573`): if `(S, S') ∈ A`,
`k(S) ≤ k(S')`, `r ∈ R^k(S)`, and `r ∈ C(S')`, then `r ∈ R^k(S')`. -/
theorem reductionSet_inherited (T : BasicSearchTree inst) (k : Finset ι → ℝ)
    {S S' : Finset ι} (harc : (S, S') ∈ T.arcs) (hk : k S ≤ k S')
    {r : ι} (hr : r ∈ reductionSet T k S) (hr' : r ∈ T.candidateSet S') :
    r ∈ reductionSet T k S' := by
  obtain ⟨hS, _, x, hxS, rfl⟩ := T.arcs_subset harc
  obtain ⟨hrC, hrbound⟩ := (mem_reductionSet_iff T k).mp hr
  have hxC : x ∈ T.candidateSet S := T.mem_candidateSet_iff.mpr harc
  have hxr : x ≠ r := by
    intro hEq
    subst hEq
    exact T.notMem_of_mem_candidateSet hr' (Finset.mem_insert_self x S)
  have hx_in_erase : x ∈ (T.candidateSet S).erase r := Finset.mem_erase.mpr ⟨hxr, hxC⟩
  have hJ'_sub :
      (T.candidateSet (insert x S)).erase r ⊆ ((T.candidateSet S).erase r).erase x := by
    intro c hc
    obtain ⟨hcr, hc'⟩ := Finset.mem_erase.mp hc
    have hc_er := T.candidateSet_insert_subset_erase harc hc'
    obtain ⟨hcx, hcS⟩ := Finset.mem_erase.mp hc_er
    exact Finset.mem_erase.mpr ⟨hcx, Finset.mem_erase.mpr ⟨hcr, hcS⟩⟩
  have hWx : inst.weight x ≤ inst.budget - inst.setWeight S :=
    T.weight_le_budget_sub_of_mem_candidateSet hxC
  have hcap_eq :
      inst.budget - inst.setWeight S - inst.weight x =
        inst.budget - inst.setWeight (insert x S) := by
    rw [inst.setWeight_insert hxS]; ring
  have hlp := add_fracKnapsackVal_child_le
    (w := inst.weight)
    (v := fun c ↦ inst.elemMarginalGain c S)
    (v' := fun c ↦ inst.elemMarginalGain c (insert x S))
    (W := inst.budget - inst.setWeight S)
    (J := (T.candidateSet S).erase r)
    (J' := (T.candidateSet (insert x S)).erase r)
    hx_in_erase hJ'_sub
    (fun c _ ↦ inst.elemMarginalGain_nonneg c S)
    (fun c _ ↦ inst.elemMarginalGain_le_of_subset (Finset.subset_insert x S) c)
    hWx
  rw [hcap_eq] at hlp
  have hfkv_le : inst.fkv (insert x S) ((T.candidateSet (insert x S)).erase r) ≤
      inst.fkv S ((T.candidateSet S).erase r) := by
    rw [inst.fkv_eq_add_linRelaxVal, inst.fkv_eq_add_linRelaxVal,
      inst.linRelaxVal_eq_fracKnapsackVal, inst.linRelaxVal_eq_fracKnapsackVal]
    have hx_gain := inst.elemMarginalGain_eq_sub x S
    linarith [hlp]
  have hr_gain : inst.elemMarginalGain r (insert x S) ≤ inst.elemMarginalGain r S :=
    inst.elemMarginalGain_le_of_subset (Finset.subset_insert x S) r
  exact (mem_reductionSet_iff T k).mpr ⟨hr', by linarith⟩

/-- **Validity of the reduced pruning test in Candidate Reduction** (Line `4^CR`, `main.tex:574`):
if `∅ ≠ S ∈ V`, `k(S^P) ≤ k(S)`, and `FKV(S, C(S) \ R^k(S^P)) ≤ k(S)`, then every feasible
extension `S ∪ X` (`X ⊆ C(S)`, `w(X) ≤ B - w(S)`) satisfies `f(S ∪ X) ≤ k(S)`. -/
theorem candidateReduction_pruning_sound (T : BasicSearchTree inst) (k : Finset ι → ℝ)
    {S : Finset ι} (hS : inst.IsFeasible S) (hne : S.Nonempty)
    (hk : k (T.parent S hS hne) ≤ k S)
    (hprune : inst.fkv S (T.candidateSet S \ reductionSet T k (T.parent S hS hne)) ≤ k S)
    {X : Finset ι} (hXsub : X ⊆ T.candidateSet S)
    (hXwt : inst.setWeight X ≤ inst.budget - inst.setWeight S) :
    inst.val (S ∪ X) ≤ k S := by
  by_cases hinter : (X ∩ reductionSet T k (T.parent S hS hne)).Nonempty
  · obtain ⟨r, hr⟩ := hinter
    obtain ⟨hrX, hrR⟩ := Finset.mem_inter.mp hr
    have hrC : r ∈ T.candidateSet S := hXsub hrX
    have hrRS : r ∈ reductionSet T k S :=
      reductionSet_inherited T k (T.parent_arc hS hne) hk hrR hrC
    have hr_not_S : r ∉ S := T.notMem_of_mem_candidateSet hrC
    have hX'_sub : X.erase r ⊆ (T.candidateSet S).erase r :=
      Finset.erase_subset_erase r hXsub
    have hX'_wt : inst.setWeight (X.erase r) ≤ inst.budget - inst.setWeight (S ∪ {r}) := by
      have hSr : S ∪ {r} = insert r S := by ext z; simp
      have hXeq : insert r (X.erase r) = X := Finset.insert_erase hrX
      have hXw : inst.weight r + inst.setWeight (X.erase r) = inst.setWeight X := by
        rw [← inst.setWeight_insert (Finset.notMem_erase r X), hXeq]
      rw [hSr, inst.setWeight_insert hr_not_S]
      linarith
    have hEqUnion : S ∪ X = S ∪ {r} ∪ X.erase r := by
      ext z
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      by_cases hzr : z = r
      · subst hzr; simp [hrX]
      · simp [hzr]
    rw [hEqUnion]
    exact theorem_candidateReduction_general T k hS hrRS hX'_sub hX'_wt
  · have hdisj : Disjoint X (reductionSet T k (T.parent S hS hne)) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
    have hXsub' : X ⊆ T.candidateSet S \ reductionSet T k (T.parent S hS hne) :=
      Finset.subset_sdiff.mpr ⟨hXsub, hdisj⟩
    exact (inst.val_union_le_fkv hS hXsub' hXwt).trans hprune

end CandidateReduction

attribute [nolint defsWithUnderscore]
  DecisionFn lazyEvalScheme lazyRelMarginalGain
  SKMInstance.lv SKMInstance.averageDecisionRule SKMInstance.IsLazyGreedyList
  SKMInstance.IsLazyGreedyOrderRel SKMInstance.lazyGreedyList
  EarlyPruningCond EarlyNoPruningCond reductionSet

end Papers.arxiv_2507_16149
