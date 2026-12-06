module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Münch, Stephen Raach, "An Exact
   Solver for Submodular Knapsack Problems", arXiv:2507.16149v1, https://arxiv.org/abs/2507.16149.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2507_16149.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Ring

/-!
# Fractional and Integer Knapsack Relaxations, Greedy Ordering, and Basic Pruning

This module formalizes Section 2.1 of Sabine Münch and Stephen Raach, *An Exact Solver for
Maximizing a Submodular Function Subject to a Knapsack Constraint* (`arXiv:2507.16149v1`,
`main.tex:167-325`).

## Main definitions

- `IsFracFeasible`, `fracKnapsackVal`: the continuous linear relaxation of a linear knapsack
  problem over `[0, 1]^J` with capacity `W` (`main.tex:199-204`).
- `IsGreedyList`, `IsGreedyOrderRel`: greedy orderings by non-increasing ratio `v_x / w_x`
  (Definition 7, `main.tex:225-232`), together with insertion sort `insertDesc` / `sortDesc`.
- `greedyFracSol`, `criticalIndex`: the greedy fractional packing and first capacity-saturating
  index `j*` (`main.tex:206-207`, `462`).
- `SKMInstance.linRelaxVal`, `SKMInstance.fkv`: `l(S, J)` (Definition 5, `def4`,
  `main.tex:199-204`) and the fractional knapsack value `FKV(S, J)` (Definition 6,
  `main.tex:210-215`).
- `SKMInstance.kv`: the 0-1 integer knapsack value `KV(S, J)` (Definition 8,
  `main.tex:279-284`, Problem `prob2`, `main.tex:187-194`).

## Main results

- `greedyFracSol_isGreatest` and `fracKnapsackVal_eq_greedy`: the greedy fractional packing
  attains the exact maximum of the linear relaxation LP (`main.tex:206-207`).
- `fracKnapsackVal_eq_of_prefix_threshold`: prefix-threshold invariance of `fracKnapsackVal`,
  powering Theorem 1 (`th15`) and Early No-Pruning.
- `add_fracKnapsackVal_child_le`: parent-child monotonicity of the fractional relaxation,
  powering reduction-set inheritance (`main.tex:573`).
- `SKMInstance.val_union_le_kv`, `SKMInstance.kv_le_fkv`, `SKMInstance.val_union_le_fkv`:
  the chain `f(S ∪ X) ≤ KV(S, J) ≤ FKV(S, J)` (`main.tex:182-184`, `218`, `286-292`).
-/

public section

namespace Papers.arxiv_2507_16149

/-! ## Descending Insertion Sort and Greedy Orders -/

section Sorting

variable {ι : Type*}

/-- Insert `x` into a list `l` sorted in non-increasing order of `key`. -/
noncomputable def insertDesc (key : ι → ℝ) (x : ι) : List ι → List ι
  | [] => [x]
  | y :: ys =>
    @ite _ (key y ≤ key x) (Classical.propDecidable _) (x :: y :: ys) (y :: insertDesc key x ys)

/-- Sort a list `l` in non-increasing order of `key` via insertion sort. -/
noncomputable def sortDesc (key : ι → ℝ) : List ι → List ι
  | [] => []
  | x :: xs => insertDesc key x (sortDesc key xs)

theorem insertDesc_perm (key : ι → ℝ) (x : ι) (l : List ι) :
    (insertDesc key x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    classical
    unfold insertDesc
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem sortDesc_perm (key : ι → ℝ) (l : List ι) : (sortDesc key l).Perm l := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => exact (insertDesc_perm key x _).trans (ih.cons x)

theorem insertDesc_pairwise (key : ι → ℝ) (x : ι) {l : List ι}
    (hl : l.Pairwise fun a b ↦ key b ≤ key a) :
    (insertDesc key x l).Pairwise fun a b ↦ key b ≤ key a := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    classical
    unfold insertDesc
    split_ifs with hxy
    · rw [List.pairwise_cons] at hl ⊢
      refine ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hz with rfl | hzys
      · exact hxy
      · exact (hl.1 z hzys).trans hxy
    · rw [List.pairwise_cons] at hl ⊢
      refine ⟨fun z hz ↦ ?_, ih hl.2⟩
      have hz' : z ∈ x :: ys := (insertDesc_perm key x ys).subset hz
      rcases List.mem_cons.mp hz' with rfl | hzys
      · exact le_of_not_ge hxy
      · exact hl.1 z hzys

theorem sortDesc_pairwise (key : ι → ℝ) (l : List ι) :
    (sortDesc key l).Pairwise fun a b ↦ key b ≤ key a := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => exact insertDesc_pairwise key x ih

theorem insertDesc_nodup (key : ι → ℝ) {x : ι} {l : List ι} (hx : x ∉ l) (hl : l.Nodup) :
    (insertDesc key x l).Nodup :=
  (insertDesc_perm key x l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hx, hl⟩)

theorem sortDesc_nodup (key : ι → ℝ) {l : List ι} (hl : l.Nodup) :
    (sortDesc key l).Nodup :=
  (sortDesc_perm key l).nodup_iff.mpr hl

/-- Sort a `Finset ι` into a duplicate-free list ordered by non-increasing `key`. -/
noncomputable def finsetSortDesc (key : ι → ℝ) (J : Finset ι) : List ι :=
  sortDesc key J.toList

theorem finsetSortDesc_nodup (key : ι → ℝ) (J : Finset ι) :
    (finsetSortDesc key J).Nodup :=
  sortDesc_nodup key (Finset.nodup_toList J)

theorem finsetSortDesc_toFinset [DecidableEq ι] (key : ι → ℝ) (J : Finset ι) :
    (finsetSortDesc key J).toFinset = J := by
  ext x
  simp only [finsetSortDesc, List.mem_toFinset, (sortDesc_perm key J.toList).mem_iff,
    Finset.mem_toList]

theorem finsetSortDesc_pairwise (key : ι → ℝ) (J : Finset ι) :
    (finsetSortDesc key J).Pairwise fun a b ↦ key b ≤ key a :=
  sortDesc_pairwise key J.toList

end Sorting

/-! ## General Fractional Knapsack LP -/

section FractionalKnapsackBasic

variable {ι : Type*}

/-- Feasibility of a fractional assignment `p : ι → ℝ` on item set `J` with weights `w`
and capacity `W`: `p_x ∈ [0, 1]` for `x ∈ J` and `∑ x ∈ J, p_x w_x ≤ W`
(`main.tex:202`, `378`, `1209`). -/
def IsFracFeasible (w : ι → ℝ) (W : ℝ) (J : Finset ι) (p : ι → ℝ) : Prop :=
  (∀ x ∈ J, 0 ≤ p x ∧ p x ≤ 1) ∧ ∑ x ∈ J, p x * w x ≤ W

theorem isFracFeasible_iff {w : ι → ℝ} {W : ℝ} {J : Finset ι} {p : ι → ℝ} :
    IsFracFeasible w W J p ↔
      (∀ x ∈ J, 0 ≤ p x ∧ p x ≤ 1) ∧ ∑ x ∈ J, p x * w x ≤ W :=
  Iff.rfl

theorem zero_isFracFeasible (w : ι → ℝ) {W : ℝ} (hW : 0 ≤ W) (J : Finset ι) :
    IsFracFeasible w W J (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, by simpa using hW⟩

/-- The set of achievable fractional knapsack objective values on `J`. -/
def fracKnapsackVals (w v : ι → ℝ) (W : ℝ) (J : Finset ι) : Set ℝ :=
  { r : ℝ | ∃ p : ι → ℝ, IsFracFeasible w W J p ∧ r = ∑ x ∈ J, p x * v x }

/-- Optimal value of the fractional knapsack LP
`max { ∑ x ∈ J, p_x v_x | ∑ x ∈ J, p_x w_x ≤ W, p_x ∈ [0, 1] }` (`main.tex:202`). -/
noncomputable def fracKnapsackVal (w v : ι → ℝ) (W : ℝ) (J : Finset ι) : ℝ :=
  sSup (fracKnapsackVals w v W J)

theorem fracKnapsackVals_nonempty (w v : ι → ℝ) {W : ℝ} (hW : 0 ≤ W) (J : Finset ι) :
    (fracKnapsackVals w v W J).Nonempty :=
  ⟨0, fun _ ↦ 0, zero_isFracFeasible w hW J, by simp⟩

theorem fracKnapsackVals_bddAbove (w : ι → ℝ) {v : ι → ℝ} (W : ℝ) {J : Finset ι}
    (hv : ∀ x ∈ J, 0 ≤ v x) :
    BddAbove (fracKnapsackVals w v W J) := by
  refine ⟨∑ x ∈ J, v x, ?_⟩
  rintro r ⟨p, hp, rfl⟩
  refine Finset.sum_le_sum fun x hx ↦ ?_
  calc
    p x * v x ≤ 1 * v x := mul_le_mul_of_nonneg_right (hp.1 x hx).2 (hv x hx)
    _ = v x := one_mul _

theorem sum_le_fracKnapsackVal_of_feasible {w v : ι → ℝ} {W : ℝ} {J : Finset ι}
    (hv : ∀ x ∈ J, 0 ≤ v x) {p : ι → ℝ} (hp : IsFracFeasible w W J p) :
    ∑ x ∈ J, p x * v x ≤ fracKnapsackVal w v W J :=
  le_csSup (fracKnapsackVals_bddAbove w W hv) ⟨p, hp, rfl⟩

theorem fracKnapsackVal_nonneg (w : ι → ℝ) {v : ι → ℝ} {W : ℝ} {J : Finset ι}
    (hW : 0 ≤ W) (hv : ∀ x ∈ J, 0 ≤ v x) :
    0 ≤ fracKnapsackVal w v W J := by
  have h := sum_le_fracKnapsackVal_of_feasible hv (zero_isFracFeasible w hW J)
  simpa using h

theorem fracKnapsackVal_le_of_forall {w v : ι → ℝ} {W : ℝ} {J : Finset ι}
    (hW : 0 ≤ W) {M : ℝ}
    (hM : ∀ p : ι → ℝ, IsFracFeasible w W J p → ∑ x ∈ J, p x * v x ≤ M) :
    fracKnapsackVal w v W J ≤ M := by
  refine csSup_le (fracKnapsackVals_nonempty w v hW J) ?_
  rintro r ⟨p, hp, rfl⟩
  exact hM p hp

@[simp]
theorem fracKnapsackVal_empty (w v : ι → ℝ) {W : ℝ} (hW : 0 ≤ W) :
    fracKnapsackVal w v W ∅ = 0 := by
  apply le_antisymm
  · exact fracKnapsackVal_le_of_forall hW fun _ _ ↦ by simp
  · exact fracKnapsackVal_nonneg w hW (by simp)

/-- Subset monotonicity of `fracKnapsackVal`: enlarging `J` cannot decrease the LP value. -/
theorem fracKnapsackVal_mono_set {w v : ι → ℝ} {W : ℝ} {J₁ J₂ : Finset ι}
    (hW : 0 ≤ W) (hv : ∀ x ∈ J₂, 0 ≤ v x) (hsub : J₁ ⊆ J₂) :
    fracKnapsackVal w v W J₁ ≤ fracKnapsackVal w v W J₂ := by
  classical
  refine fracKnapsackVal_le_of_forall hW fun p hp ↦ ?_
  let q : ι → ℝ := fun x ↦ if x ∈ J₁ then p x else 0
  have hq : IsFracFeasible w W J₂ q := by
    refine ⟨fun x _ ↦ ?_, ?_⟩
    · simp only [q]
      split_ifs with hx
      · exact hp.1 x hx
      · exact ⟨le_rfl, zero_le_one⟩
    · have hsum : ∑ x ∈ J₂, q x * w x = ∑ x ∈ J₁, p x * w x := by
        calc
          ∑ x ∈ J₂, q x * w x = ∑ x ∈ J₂, if x ∈ J₁ then p x * w x else 0 :=
            Finset.sum_congr rfl fun x _ ↦ by simp only [q]; split_ifs <;> simp
          _ = ∑ x ∈ J₁, p x * w x := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      rw [hsum]
      exact hp.2
  have hobj : ∑ x ∈ J₂, q x * v x = ∑ x ∈ J₁, p x * v x := by
    calc
      ∑ x ∈ J₂, q x * v x = ∑ x ∈ J₂, if x ∈ J₁ then p x * v x else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by simp only [q]; split_ifs <;> simp
      _ = ∑ x ∈ J₁, p x * v x := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [← hobj]
  exact sum_le_fracKnapsackVal_of_feasible hv hq

/-- Pointwise value monotonicity of `fracKnapsackVal`: larger coefficients `v₁ ≤ v₂` yield
a larger LP maximum (`main.tex:382`). -/
theorem fracKnapsackVal_mono_val {w v₁ v₂ : ι → ℝ} {W : ℝ} {J : Finset ι}
    (hW : 0 ≤ W) (hv₂ : ∀ x ∈ J, 0 ≤ v₂ x) (hle : ∀ x ∈ J, v₁ x ≤ v₂ x) :
    fracKnapsackVal w v₁ W J ≤ fracKnapsackVal w v₂ W J := by
  refine fracKnapsackVal_le_of_forall hW fun p hp ↦ ?_
  calc
    ∑ x ∈ J, p x * v₁ x ≤ ∑ x ∈ J, p x * v₂ x :=
      Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hle x hx) (hp.1 x hx).1
    _ ≤ fracKnapsackVal w v₂ W J := sum_le_fracKnapsackVal_of_feasible hv₂ hp

/-- Capacity monotonicity of `fracKnapsackVal`. -/
theorem fracKnapsackVal_mono_cap {w v : ι → ℝ} {W₁ W₂ : ℝ} {J : Finset ι}
    (hW₁ : 0 ≤ W₁) (hW : W₁ ≤ W₂) (hv : ∀ x ∈ J, 0 ≤ v x) :
    fracKnapsackVal w v W₁ J ≤ fracKnapsackVal w v W₂ J := by
  refine fracKnapsackVal_le_of_forall hW₁ fun p hp ↦ ?_
  exact sum_le_fracKnapsackVal_of_feasible hv ⟨hp.1, hp.2.trans hW⟩

/-- Any integer subset `X ⊆ J` with total weight `≤ W` has total value `≤ fracKnapsackVal`. -/
theorem sum_le_fracKnapsackVal {w v : ι → ℝ} {W : ℝ} {J X : Finset ι}
    (hv : ∀ x ∈ J, 0 ≤ v x) (hXJ : X ⊆ J) (hwt : ∑ x ∈ X, w x ≤ W) :
    ∑ x ∈ X, v x ≤ fracKnapsackVal w v W J := by
  classical
  let p : ι → ℝ := fun x ↦ if x ∈ X then 1 else 0
  have hp : IsFracFeasible w W J p := by
    refine ⟨fun x _ ↦ ?_, ?_⟩
    · simp only [p]; split_ifs <;> norm_num
    · have hsum : ∑ x ∈ J, p x * w x = ∑ x ∈ X, w x := by
        calc
          ∑ x ∈ J, p x * w x = ∑ x ∈ J, if x ∈ X then w x else 0 :=
            Finset.sum_congr rfl fun x _ ↦ by simp only [p]; split_ifs <;> simp
          _ = ∑ x ∈ X, w x := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hXJ]
      rwa [hsum]
  have hobj : ∑ x ∈ J, p x * v x = ∑ x ∈ X, v x := by
    calc
      ∑ x ∈ J, p x * v x = ∑ x ∈ J, if x ∈ X then v x else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by simp only [p]; split_ifs <;> simp
      _ = ∑ x ∈ X, v x := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hXJ]
  rw [← hobj]
  exact sum_le_fracKnapsackVal_of_feasible hv hp

/-- Parent-child contraction lemma for the fractional knapsack LP: reserving full capacity `w x`
for `x ∈ J` and solving the residual LP on `J' ⊆ J.erase x` with capacities `W - w x` and
smaller values `v' ≤ v` yields at most `fracKnapsackVal w v W J` (`main.tex:573`). -/
theorem add_fracKnapsackVal_child_le [DecidableEq ι] {w v v' : ι → ℝ} {W : ℝ} {J J' : Finset ι}
    {x : ι} (hx : x ∈ J) (hJ' : J' ⊆ J.erase x) (hv : ∀ c ∈ J, 0 ≤ v c)
    (hvle : ∀ c ∈ J', v' c ≤ v c) (hWx : w x ≤ W) :
    v x + fracKnapsackVal w v' (W - w x) J' ≤ fracKnapsackVal w v W J := by
  have hW' : 0 ≤ W - w x := sub_nonneg.mpr hWx
  have hsub_le : fracKnapsackVal w v' (W - w x) J' ≤ fracKnapsackVal w v W J - v x := by
    refine fracKnapsackVal_le_of_forall hW' fun p' hp' ↦ ?_
    let p : ι → ℝ := fun c ↦ if c = x then 1 else if c ∈ J' then p' c else 0
    have hp : IsFracFeasible w W J p := by
      refine ⟨fun c _ ↦ ?_, ?_⟩
      · simp only [p]
        split_ifs with hcx hcJ'
        · exact ⟨zero_le_one, le_rfl⟩
        · exact hp'.1 c hcJ'
        · exact ⟨le_rfl, zero_le_one⟩
      · have hsplit : ∑ c ∈ J, p c * w c = w x + ∑ c ∈ J', p' c * w c := by
          rw [← Finset.add_sum_erase _ _ hx]
          have hpx : p x * w x = w x := by simp [p]
          rw [hpx]
          congr 1
          calc
            ∑ c ∈ J.erase x, p c * w c
                = ∑ c ∈ J.erase x, if c ∈ J' then p' c * w c else 0 := by
                  refine Finset.sum_congr rfl fun c hc ↦ ?_
                  have hne : c ≠ x := (Finset.mem_erase.mp hc).1
                  simp only [p, hne, ↓reduceIte]
                  split_ifs <;> simp
            _ = ∑ c ∈ J', p' c * w c := by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                    Finset.inter_eq_right.mpr hJ']
        linarith [hp'.2]
    have hobj : ∑ c ∈ J, p c * v c = v x + ∑ c ∈ J', p' c * v c := by
      rw [← Finset.add_sum_erase _ _ hx]
      have hpx : p x * v x = v x := by simp [p]
      rw [hpx]
      congr 1
      calc
        ∑ c ∈ J.erase x, p c * v c
            = ∑ c ∈ J.erase x, if c ∈ J' then p' c * v c else 0 := by
              refine Finset.sum_congr rfl fun c hc ↦ ?_
              have hne : c ≠ x := (Finset.mem_erase.mp hc).1
              simp only [p, hne, ↓reduceIte]
              split_ifs <;> simp
        _ = ∑ c ∈ J', p' c * v c := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr hJ']
    have hval_le : ∑ c ∈ J', p' c * v' c ≤ ∑ c ∈ J', p' c * v c :=
      Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left (hvle c hc) (hp'.1 c hc).1
    have hmain := sum_le_fracKnapsackVal_of_feasible hv hp
    linarith
  linarith

/-! ### Greedy Fractional Solution and Critical Index -/

/-- A list `l` is in greedy order with respect to weights `w` and values `v` if ratios
`v_x / w_x` are non-increasing along `l` (Definition 7, `main.tex:225-232`). -/
def IsGreedyList (w v : ι → ℝ) (l : List ι) : Prop :=
  l.Pairwise fun a b ↦ v b / w b ≤ v a / w a

theorem isGreedyList_iff {w v : ι → ℝ} {l : List ι} :
    IsGreedyList w v l ↔ l.Pairwise fun a b ↦ v b / w b ≤ v a / w a :=
  Iff.rfl

/-- Relation form of a greedy order on `C`: `c ≺ d → v_c / w_c ≥ v_d / w_d`
(Definition 7, `main.tex:225-232`). -/
def IsGreedyOrderRel (w v : ι → ℝ) (C : Finset ι) (r : ι → ι → Prop) : Prop :=
  ∀ ⦃c d : ι⦄, c ∈ C → d ∈ C → r c d → v d / w d ≤ v c / w c

/-- First 0-based index `j*` in `l` at which the prefix weight reaches or exceeds `W`
(`main.tex:462`), returning `l.length` if the total weight of `l` is strictly below `W`. -/
noncomputable def criticalIndex (w : ι → ℝ) : ℝ → List ι → ℕ
  | _, [] => 0
  | W, x :: xs =>
    @ite _ (W ≤ w x) (Classical.propDecidable _) 0 (1 + criticalIndex w (W - w x) xs)

@[simp]
theorem criticalIndex_nil (w : ι → ℝ) (W : ℝ) : criticalIndex w W [] = 0 := by
  rfl

theorem criticalIndex_cons (w : ι → ℝ) (W : ℝ) (x : ι) (xs : List ι) :
    criticalIndex w W (x :: xs) =
      @ite _ (W ≤ w x) (Classical.propDecidable _) 0 (1 + criticalIndex w (W - w x) xs) := by
  rfl

theorem criticalIndex_lt_length (w : ι → ℝ) {l : List ι} (hne : l ≠ [])
    {W : ℝ} (hW : W ≤ (l.map w).sum) :
    criticalIndex w W l < l.length := by
  induction l generalizing W with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    classical
    unfold criticalIndex
    split_ifs with hWx
    · simp
    · push Not at hWx
      simp only [List.map_cons, List.sum_cons] at hW
      have hxs_ne : xs ≠ [] := by
        intro hnil
        subst hnil
        simp at hW
        linarith
      have hlt := ih hxs_ne (W := W - w x) (by linarith)
      simp only [List.length_cons]
      omega

theorem criticalIndex_prefix_lt (w : ι → ℝ) {l : List ι} {W : ℝ} (hW : 0 < W)
    (hsum : W ≤ (l.map w).sum) :
    ((l.take (criticalIndex w W l)).map w).sum < W := by
  induction l generalizing W with
  | nil => simp at hsum; linarith
  | cons x xs ih =>
    classical
    unfold criticalIndex
    split_ifs with hWx
    · simpa using hW
    · push Not at hWx
      simp only [List.map_cons, List.sum_cons] at hsum
      have hlt := ih (W := W - w x) (sub_pos.mpr hWx) (by linarith)
      simp only [Nat.add_comm 1, List.take_succ_cons, List.map_cons, List.sum_cons]
      linarith

theorem criticalIndex_prefix_ge (w : ι → ℝ) {l : List ι} (hne : l ≠ [])
    {W : ℝ} (hsum : W ≤ (l.map w).sum) :
    W ≤ ((l.take (criticalIndex w W l + 1)).map w).sum := by
  induction l generalizing W with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    classical
    unfold criticalIndex
    split_ifs with hWx
    · simpa using hWx
    · push Not at hWx
      simp only [List.map_cons, List.sum_cons] at hsum
      have hxs_ne : xs ≠ [] := by
        intro hnil; subst hnil; simp at hsum; linarith
      have hge := ih hxs_ne (W := W - w x) (by linarith)
      have hidx : 1 + criticalIndex w (W - w x) xs + 1 =
          (criticalIndex w (W - w x) xs + 1) + 1 := by omega
      rw [hidx, List.take_succ_cons, List.map_cons, List.sum_cons]
      linarith

/-- Characterization of `criticalIndex` as the exact minimum index `j < l.length` whose
prefix weight `∑ t ≤ j, w l[t]` is at least `W` (`main.tex:462`). -/
theorem criticalIndex_isMin (w : ι → ℝ) {l : List ι} (hw : ∀ x ∈ l, 0 < w x)
    {W : ℝ} (hW : 0 < W) (hsum : W ≤ (l.map w).sum) {j : ℕ}
    (hj : W ≤ ((l.take (j + 1)).map w).sum) :
    criticalIndex w W l ≤ j := by
  by_contra hgt
  push Not at hgt
  have hlt_len : criticalIndex w W l < l.length :=
    criticalIndex_lt_length w (by intro hnil; subst hnil; simp at hsum; linarith) hsum
  have hsub_take : l.take (j + 1) <+: l.take (criticalIndex w W l) := by
    refine List.prefix_iff_eq_take.mpr ?_
    rw [List.take_take, List.length_take]
    congr 1
    omega
  obtain ⟨rest, hrest⟩ := hsub_take
  have hrest_nonneg : 0 ≤ (rest.map w).sum := by
    refine List.sum_nonneg fun r hr ↦ ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    have hzt : z ∈ l.take (criticalIndex w W l) := by
      rw [← hrest]; exact List.mem_append_right _ hz
    exact (hw z (List.mem_of_mem_take hzt)).le
  have hsum_eq :
      ((l.take (criticalIndex w W l)).map w).sum =
        ((l.take (j + 1)).map w).sum + (rest.map w).sum := by
    rw [← hrest, List.map_append, List.sum_append]
  have hlt := criticalIndex_prefix_lt w hW hsum
  linarith

end FractionalKnapsackBasic

section FractionalKnapsackGreedy

variable {ι : Type*} [DecidableEq ι]

/-- The greedy fractional packing along an ordered list `l` with capacity `rem`
(`main.tex:206-207`). -/
noncomputable def greedyFracSol (w : ι → ℝ) : ℝ → List ι → ι → ℝ
  | _, [], _ => 0
  | rem, x :: xs, y =>
    if y = x then min 1 (max 0 (rem / w x))
    else greedyFracSol w (max 0 (rem - w x)) xs y

@[simp]
theorem greedyFracSol_nil (w : ι → ℝ) (rem : ℝ) (y : ι) : greedyFracSol w rem [] y = 0 := by
  rfl

theorem greedyFracSol_cons (w : ι → ℝ) (rem : ℝ) (x : ι) (xs : List ι) (y : ι) :
    greedyFracSol w rem (x :: xs) y =
      if y = x then min 1 (max 0 (rem / w x))
      else greedyFracSol w (max 0 (rem - w x)) xs y := by
  rfl

theorem greedyFracSol_bounds (w : ι → ℝ) (rem : ℝ) (l : List ι) (y : ι) :
    0 ≤ greedyFracSol w rem l y ∧ greedyFracSol w rem l y ≤ 1 := by
  induction l generalizing rem with
  | nil => simp [greedyFracSol]
  | cons x xs ih =>
    unfold greedyFracSol
    split_ifs
    · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    · exact ih _

theorem greedyFracSol_eq_zero_of_notMem (w : ι → ℝ) (rem : ℝ) {l : List ι} {y : ι}
    (hy : y ∉ l) : greedyFracSol w rem l y = 0 := by
  induction l generalizing rem with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hy
    unfold greedyFracSol
    simp only [hy.1, ↓reduceIte]
    exact ih _ hy.2

theorem greedyFracSol_zero_cap (w : ι → ℝ) {l : List ι} (hw : ∀ x ∈ l, 0 < w x)
    {rem : ℝ} (hrem : rem ≤ 0) (y : ι) :
    greedyFracSol w rem l y = 0 := by
  induction l generalizing rem with
  | nil => rfl
  | cons x xs ih =>
    have hwx : 0 < w x := hw x (List.mem_cons_self ..)
    unfold greedyFracSol
    split_ifs
    · have hdiv : rem / w x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hrem hwx.le
      rw [max_eq_left hdiv, min_eq_right zero_le_one]
    · have hsub : max 0 (rem - w x) = 0 := max_eq_left (by linarith)
      rw [hsub]
      exact ih (fun z hz ↦ hw z (List.mem_cons_of_mem x hz)) le_rfl

theorem greedyFracSol_eq_one_of_sum_le (w : ι → ℝ) {l : List ι} (hl : l.Nodup)
    (hw : ∀ x ∈ l, 0 < w x) {rem : ℝ} (hsum : (l.map w).sum ≤ rem) {y : ι} (hy : y ∈ l) :
    greedyFracSol w rem l y = 1 := by
  induction l generalizing rem with
  | nil => cases hy
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons] at hsum
    have hwx : 0 < w x := hw x (List.mem_cons_self ..)
    have hxs_nonneg : 0 ≤ (xs.map w).sum :=
      List.sum_nonneg fun r hr ↦ by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
        exact (hw z (List.mem_cons_of_mem x hz)).le
    have hwx_le : w x ≤ rem := by linarith
    unfold greedyFracSol
    rcases List.mem_cons.mp hy with rfl | hyxs
    · simp only [↓reduceIte]
      have h1 : 1 ≤ rem / w y := (one_le_div hwx).mpr hwx_le
      rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]
    · have hne : y ≠ x := fun hEq ↦ hl.1 (hEq ▸ hyxs)
      simp only [hne, ↓reduceIte, max_eq_right (sub_nonneg.mpr hwx_le)]
      exact ih hl.2 (fun z hz ↦ hw z (List.mem_cons_of_mem x hz)) (by linarith) hyxs

theorem greedyFracSol_weight_sum (w : ι → ℝ) {l : List ι} (hl : l.Nodup)
    (hw : ∀ x ∈ l, 0 < w x) {rem : ℝ} (hrem : 0 ≤ rem) :
    ∑ x ∈ l.toFinset, greedyFracSol w rem l x * w x = min rem (∑ x ∈ l.toFinset, w x) := by
  induction l generalizing rem with
  | nil => simp [hrem]
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    have hwx : 0 < w x := hw x (List.mem_cons_self ..)
    have hx_not : x ∉ xs.toFinset := by simpa using hl.1
    have hw_xs : ∀ z ∈ xs, 0 < w z := fun z hz ↦ hw z (List.mem_cons_of_mem x hz)
    have hxs_nonneg : 0 ≤ ∑ z ∈ xs.toFinset, w z :=
      Finset.sum_nonneg fun z hz ↦ (hw_xs z (List.mem_toFinset.mp hz)).le
    rw [List.toFinset_cons, Finset.sum_insert hx_not, Finset.sum_insert hx_not]
    have hhead : greedyFracSol w rem (x :: xs) x * w x = min (w x) rem := by
      simp only [greedyFracSol, ↓reduceIte]
      have hdiv0 : 0 ≤ rem / w x := div_nonneg hrem hwx.le
      rw [max_eq_right hdiv0]
      by_cases hle : w x ≤ rem
      · have h1 : 1 ≤ rem / w x := (one_le_div hwx).mpr hle
        rw [min_eq_left h1, one_mul, min_eq_left hle]
      · push Not at hle
        have h1 : rem / w x ≤ 1 := (div_le_one hwx).mpr hle.le
        rw [min_eq_right h1, div_mul_cancel₀ _ hwx.ne', min_eq_right hle.le]
    have htail :
        ∑ z ∈ xs.toFinset, greedyFracSol w rem (x :: xs) z * w z =
          ∑ z ∈ xs.toFinset, greedyFracSol w (max 0 (rem - w x)) xs z * w z := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hne : z ≠ x := fun hEq ↦ hx_not (hEq ▸ hz)
      simp only [greedyFracSol, hne, ↓reduceIte]
    rw [hhead, htail, ih hl.2 hw_xs (le_max_left _ _)]
    by_cases hle : w x ≤ rem
    · rw [min_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]
      by_cases hrem2 : rem ≤ w x + ∑ z ∈ xs.toFinset, w z
      · rw [min_eq_left (by linarith), min_eq_left hrem2]; ring
      · push Not at hrem2
        rw [min_eq_right (by linarith), min_eq_right hrem2.le]
    · push Not at hle
      rw [min_eq_right hle.le, max_eq_left (by linarith), min_eq_left hxs_nonneg, add_zero,
        min_eq_left (by linarith)]

theorem greedyFracSol_eq_one_of_lt_criticalIndex (w : ι → ℝ) {l : List ι} (hl : l.Nodup)
    (hw : ∀ x ∈ l, 0 < w x) {W : ℝ} {i : ℕ} (hi : i < l.length)
    (hilt : i < criticalIndex w W l) :
    greedyFracSol w W l l[i] = 1 := by
  induction l generalizing W i with
  | nil => simp at hi
  | cons x xs ih =>
    classical
    rw [List.nodup_cons] at hl
    unfold criticalIndex at hilt
    split_ifs at hilt with hWx
    · omega
    · push Not at hWx
      have hwx : 0 < w x := hw x (List.mem_cons_self ..)
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, greedyFracSol, ↓reduceIte]
        have h1 : 1 ≤ W / w x := (one_le_div hwx).mpr hWx.le
        rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]
      | succ k =>
        have hk : k < xs.length := by simpa using hi
        simp only [List.getElem_cons_succ]
        have hne : xs[k] ≠ x := fun hEq ↦ hl.1 (hEq ▸ List.getElem_mem hk)
        unfold greedyFracSol
        simp only [hne, ↓reduceIte, max_eq_right (sub_nonneg.mpr hWx.le)]
        exact ih hl.2 (fun z hz ↦ hw z (List.mem_cons_of_mem x hz)) hk (by omega)

theorem greedyFracSol_eq_zero_of_gt_criticalIndex (w : ι → ℝ) {l : List ι} (hl : l.Nodup)
    (hw : ∀ x ∈ l, 0 < w x) {W : ℝ} {i : ℕ} (hi : i < l.length)
    (higt : criticalIndex w W l < i) :
    greedyFracSol w W l l[i] = 0 := by
  induction l generalizing W i with
  | nil => simp at hi
  | cons x xs ih =>
    classical
    rw [List.nodup_cons] at hl
    unfold criticalIndex at higt
    split_ifs at higt with hWx
    · cases i with
      | zero => omega
      | succ k =>
        have hk : k < xs.length := by simpa using hi
        simp only [List.getElem_cons_succ]
        have hne : xs[k] ≠ x := fun hEq ↦ hl.1 (hEq ▸ List.getElem_mem hk)
        unfold greedyFracSol
        simp only [hne, ↓reduceIte, max_eq_left (sub_nonpos.mpr hWx)]
        exact greedyFracSol_zero_cap w (fun z hz ↦ hw z (List.mem_cons_of_mem x hz)) le_rfl _
    · push Not at hWx
      cases i with
      | zero => omega
      | succ k =>
        have hk : k < xs.length := by simpa using hi
        simp only [List.getElem_cons_succ]
        have hne : xs[k] ≠ x := fun hEq ↦ hl.1 (hEq ▸ List.getElem_mem hk)
        unfold greedyFracSol
        simp only [hne, ↓reduceIte, max_eq_right (sub_nonneg.mpr hWx.le)]
        exact ih hl.2 (fun z hz ↦ hw z (List.mem_cons_of_mem x hz)) hk (by omega)

/-- Core linear-programming duality lemma for fractional knapsack: if `l` is a duplicate-free
greedy-ordered prefix of `J` whose weight reaches `W > 0`, and every element in `J \ l.toFinset`
has ratio at most `v l[j*] / w l[j*]`, then `greedyFracSol w W l` maximizes the fractional
knapsack objective over ALL feasible assignments on `J` (`main.tex:206-207`, `471-475`). -/
theorem sum_le_greedyFracSol_of_threshold {w v : ι → ℝ} {W : ℝ} {J : Finset ι} {l : List ι}
    (hW : 0 < W) (hw : ∀ x ∈ J, 0 < w x) (hv : ∀ x ∈ J, 0 ≤ v x)
    (hl_nodup : l.Nodup) (hl_sub : l.toFinset ⊆ J) (hl_greedy : IsGreedyList w v l)
    (hl_wt : W ≤ ∑ x ∈ l.toFinset, w x)
    (hcrit : ∀ (hj : criticalIndex w W l < l.length) (c : ι), c ∈ J \ l.toFinset →
      v c / w c ≤ v l[criticalIndex w W l] / w l[criticalIndex w W l])
    {p : ι → ℝ} (hp : IsFracFeasible w W J p) :
    ∑ x ∈ J, p x * v x ≤ ∑ x ∈ l.toFinset, greedyFracSol w W l x * v x := by
  have hl_sum_eq : (l.map w).sum = ∑ x ∈ l.toFinset, w x := by
    rw [List.sum_toFinset _ hl_nodup]
  have hl_ne : l ≠ [] := by
    intro hnil; subst hnil; simp at hl_wt; linarith
  have hj_lt : criticalIndex w W l < l.length :=
    criticalIndex_lt_length w hl_ne (hl_sum_eq ▸ hl_wt)
  set jStar := criticalIndex w W l
  set cStar := l[jStar]
  have hcStar_J : cStar ∈ J := hl_sub (List.mem_toFinset.mpr (List.getElem_mem hj_lt))
  set lam := v cStar / w cStar
  have hlam_nonneg : 0 ≤ lam := div_nonneg (hv cStar hcStar_J) (hw cStar hcStar_J).le
  set pStar := greedyFracSol w W l
  have hw_l : ∀ x ∈ l, 0 < w x := fun x hx ↦ hw x (hl_sub (List.mem_toFinset.mpr hx))
  have hpStar_wt_l : ∑ x ∈ l.toFinset, pStar x * w x = W := by
    rw [greedyFracSol_weight_sum w hl_nodup hw_l hW.le, min_eq_left hl_wt]
  have hpStar_wt_J : ∑ x ∈ J, pStar x * w x = W := by
    rw [← Finset.sum_subset hl_sub]
    · exact hpStar_wt_l
    · intro x _ hxnot
      simp only [pStar]
      rw [greedyFracSol_eq_zero_of_notMem w W (by simpa using hxnot), zero_mul]
  have hpStar_val_J : ∑ x ∈ J, pStar x * v x = ∑ x ∈ l.toFinset, pStar x * v x := by
    symm
    refine Finset.sum_subset hl_sub fun x _ hxnot ↦ ?_
    simp only [pStar]
    rw [greedyFracSol_eq_zero_of_notMem w W (by simpa using hxnot), zero_mul]
  have hpointwise : ∀ x ∈ J, (p x - pStar x) * (v x - lam * w x) ≤ 0 := by
    intro x hxJ
    have hwx : 0 < w x := hw x hxJ
    by_cases hxl : x ∈ l.toFinset
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxl)
      rcases lt_trichotomy i jStar with hlt | rfl | hgt
      · have hp1 : pStar l[i] = 1 :=
          greedyFracSol_eq_one_of_lt_criticalIndex w hl_nodup hw_l hi hlt
        have hratio : lam ≤ v l[i] / w l[i] :=
          List.pairwise_iff_getElem.mp hl_greedy i jStar hi hj_lt hlt
        have hdiff_v : 0 ≤ v l[i] - lam * w l[i] := by
          have := (le_div_iff₀ hwx).mp hratio
          linarith
        have hdiff_p : p l[i] - pStar l[i] ≤ 0 := by linarith [(hp.1 l[i] hxJ).2]
        exact mul_nonpos_of_nonpos_of_nonneg hdiff_p hdiff_v
      · have hzero : v cStar - lam * w cStar = 0 := by
          simp only [lam]
          rw [div_mul_cancel₀ _ hwx.ne', sub_self]
        rw [hzero, mul_zero]
      · have hp0 : pStar l[i] = 0 :=
          greedyFracSol_eq_zero_of_gt_criticalIndex w hl_nodup hw_l hi hgt
        have hratio : v l[i] / w l[i] ≤ lam :=
          List.pairwise_iff_getElem.mp hl_greedy jStar i hj_lt hi hgt
        have hdiff_v : v l[i] - lam * w l[i] ≤ 0 := by
          have := (div_le_iff₀ hwx).mp hratio
          linarith
        have hdiff_p : 0 ≤ p l[i] - pStar l[i] := by linarith [(hp.1 l[i] hxJ).1]
        exact mul_nonpos_of_nonneg_of_nonpos hdiff_p hdiff_v
    · have hp0 : pStar x = 0 := greedyFracSol_eq_zero_of_notMem w W (by simpa using hxl)
      have hratio : v x / w x ≤ lam := hcrit hj_lt x (Finset.mem_sdiff.mpr ⟨hxJ, hxl⟩)
      have hdiff_v : v x - lam * w x ≤ 0 := by
        have := (div_le_iff₀ hwx).mp hratio
        linarith
      have hdiff_p : 0 ≤ p x - pStar x := by linarith [(hp.1 x hxJ).1]
      exact mul_nonpos_of_nonneg_of_nonpos hdiff_p hdiff_v
  have hsum_le : ∑ x ∈ J, (p x - pStar x) * (v x - lam * w x) ≤ 0 :=
    Finset.sum_nonpos hpointwise
  have hexpand :
      ∑ x ∈ J, (p x - pStar x) * (v x - lam * w x) =
        (∑ x ∈ J, p x * v x - ∑ x ∈ J, pStar x * v x) -
          lam * (∑ x ∈ J, p x * w x - ∑ x ∈ J, pStar x * w x) := by
    have h1 : ∀ x ∈ J,
        (p x - pStar x) * (v x - lam * w x) =
          (p x * v x - pStar x * v x) - lam * (p x * w x - pStar x * w x) := by
      intro x _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hexpand, hpStar_wt_J, hpStar_val_J] at hsum_le
  have hcap_nonpos : lam * (∑ x ∈ J, p x * w x - W) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam_nonneg (sub_nonpos.mpr hp.2)
  linarith

/-- **Optimality of the Greedy Algorithm for the Fractional Knapsack LP** (`main.tex:206-207`):
along any duplicate-free greedy ordering `l` of `J`, `greedyFracSol w W l` attains the exact
maximum of `fracKnapsackVals w v W J`. -/
theorem greedyFracSol_isGreatest {w v : ι → ℝ} {W : ℝ} {J : Finset ι} {l : List ι}
    (hW : 0 ≤ W) (hw : ∀ x ∈ J, 0 < w x) (hv : ∀ x ∈ J, 0 ≤ v x)
    (hl_nodup : l.Nodup) (hl_fin : l.toFinset = J) (hl_greedy : IsGreedyList w v l) :
    IsGreatest (fracKnapsackVals w v W J) (∑ x ∈ J, greedyFracSol w W l x * v x) := by
  have hw_l : ∀ x ∈ l, 0 < w x := fun x hx ↦ hw x (hl_fin ▸ List.mem_toFinset.mpr hx)
  have hfeas : IsFracFeasible w W J (greedyFracSol w W l) := by
    refine ⟨fun x _ ↦ greedyFracSol_bounds w W l x, ?_⟩
    rw [← hl_fin, greedyFracSol_weight_sum w hl_nodup hw_l hW]
    exact min_le_left _ _
  refine ⟨⟨greedyFracSol w W l, hfeas, rfl⟩, ?_⟩
  rintro r ⟨p, hp, rfl⟩
  by_cases hW0 : W = 0
  · subst hW0
    have hp0 : ∀ x ∈ J, p x = 0 := by
      intro x hx
      have hterm_nonneg : ∀ y ∈ J, 0 ≤ p y * w y :=
        fun y hy ↦ mul_nonneg (hp.1 y hy).1 (hw y hy).le
      have hsum0 : ∑ y ∈ J, p y * w y = 0 :=
        le_antisymm hp.2 (Finset.sum_nonneg hterm_nonneg)
      have hpxw : p x * w x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0 x hx
      exact (mul_eq_zero.mp hpxw).resolve_right (hw x hx).ne'
    have hlhs : ∑ x ∈ J, p x * v x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [hp0 x hx, zero_mul]
    have hrhs : ∑ x ∈ J, greedyFracSol w 0 l x * v x = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [greedyFracSol_zero_cap w hw_l le_rfl x, zero_mul]
    linarith
  · have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
    by_cases hwt : W ≤ ∑ x ∈ l.toFinset, w x
    · have h := sum_le_greedyFracSol_of_threshold hWpos hw hv hl_nodup hl_fin.subset hl_greedy hwt
        (fun _ c hc ↦ by simp [hl_fin] at hc) hp
      rwa [hl_fin] at h
    · push Not at hwt
      have hsum_le : (l.map w).sum ≤ W := by
        have hEq : (l.map w).sum = ∑ x ∈ l.toFinset, w x := by
          rw [List.sum_toFinset _ hl_nodup]
        linarith
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hxl : x ∈ l := List.mem_toFinset.mp (hl_fin.symm ▸ hx)
      rw [greedyFracSol_eq_one_of_sum_le w hl_nodup hw_l hsum_le hxl, one_mul]
      calc
        p x * v x ≤ 1 * v x := mul_le_mul_of_nonneg_right (hp.1 x hx).2 (hv x hx)
        _ = v x := one_mul _

/-- Closed-form equality: `fracKnapsackVal w v W J` equals the objective of `greedyFracSol`
along any greedy ordering `l` of `J` (`main.tex:206-207`). -/
theorem fracKnapsackVal_eq_greedy {w v : ι → ℝ} {W : ℝ} {J : Finset ι} {l : List ι}
    (hW : 0 ≤ W) (hw : ∀ x ∈ J, 0 < w x) (hv : ∀ x ∈ J, 0 ≤ v x)
    (hl_nodup : l.Nodup) (hl_fin : l.toFinset = J) (hl_greedy : IsGreedyList w v l) :
    fracKnapsackVal w v W J = ∑ x ∈ J, greedyFracSol w W l x * v x :=
  (greedyFracSol_isGreatest hW hw hv hl_nodup hl_fin hl_greedy).csSup_eq

/-- **Prefix-Threshold Invariance of the Fractional Knapsack LP** (`main.tex:475`):
if `l` is a greedy-ordered duplicate-free subset of `J` of total weight `≥ W > 0`, and every
item in `J \ l.toFinset` has ratio `v c / w c ≤ v l[j*] / w l[j*]` at the critical index `j*`,
then `fracKnapsackVal w v W l.toFinset = fracKnapsackVal w v W J`. -/
theorem fracKnapsackVal_eq_of_prefix_threshold {w v : ι → ℝ} {W : ℝ} {J : Finset ι} {l : List ι}
    (hW : 0 < W) (hw : ∀ x ∈ J, 0 < w x) (hv : ∀ x ∈ J, 0 ≤ v x)
    (hl_nodup : l.Nodup) (hl_sub : l.toFinset ⊆ J) (hl_greedy : IsGreedyList w v l)
    (hl_wt : W ≤ ∑ x ∈ l.toFinset, w x)
    (hcrit : ∀ (hj : criticalIndex w W l < l.length) (c : ι), c ∈ J \ l.toFinset →
      v c / w c ≤ v l[criticalIndex w W l] / w l[criticalIndex w W l]) :
    fracKnapsackVal w v W l.toFinset = fracKnapsackVal w v W J := by
  apply le_antisymm
  · exact fracKnapsackVal_mono_set hW.le hv hl_sub
  · rw [fracKnapsackVal_eq_greedy hW.le (fun x hx ↦ hw x (hl_sub hx))
      (fun x hx ↦ hv x (hl_sub hx)) hl_nodup rfl hl_greedy]
    exact fracKnapsackVal_le_of_forall hW.le fun p hp ↦
      sum_le_greedyFracSol_of_threshold hW hw hv hl_nodup hl_sub hl_greedy hl_wt hcrit hp

end FractionalKnapsackGreedy

/-- The fractional knapsack maximum is always attained by a feasible fractional assignment. -/
theorem fracKnapsackVal_isGreatest {ι : Type*} {w v : ι → ℝ} {W : ℝ} {J : Finset ι}
    (hW : 0 ≤ W) (hw : ∀ x ∈ J, 0 < w x) (hv : ∀ x ∈ J, 0 ≤ v x) :
    IsGreatest (fracKnapsackVals w v W J) (fracKnapsackVal w v W J) := by
  classical
  let l := finsetSortDesc (fun x ↦ v x / w x) J
  have hl_nd := finsetSortDesc_nodup (fun x ↦ v x / w x) J
  have hl_fin := finsetSortDesc_toFinset (fun x ↦ v x / w x) J
  have hl_gr : IsGreedyList w v l := finsetSortDesc_pairwise (fun x ↦ v x / w x) J
  have hmax := greedyFracSol_isGreatest hW hw hv hl_nd hl_fin hl_gr
  rwa [← hmax.csSup_eq] at hmax

/-! ## Fractional and Integer Knapsack Values for SKM Instances (Section 2.1) -/

namespace SKMInstance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (inst : SKMInstance ι)

/-- Linear relaxation value `l(S, J)` of Definition 5 (`def4`, `main.tex:199-204`). -/
noncomputable def linRelaxVal (S J : Finset ι) : ℝ :=
  fracKnapsackVal inst.weight (fun x ↦ inst.elemMarginalGain x S)
    (inst.budget - inst.setWeight S) J

theorem linRelaxVal_eq_fracKnapsackVal (S J : Finset ι) :
    inst.linRelaxVal S J =
      fracKnapsackVal inst.weight (fun x ↦ inst.elemMarginalGain x S)
        (inst.budget - inst.setWeight S) J := by
  rfl

/-- Fractional knapsack value `FKV(S, J) := f(S) + l(S, J)` of Definition 6
(`main.tex:210-215`). -/
noncomputable def fkv (S J : Finset ι) : ℝ :=
  inst.val S + inst.linRelaxVal S J

/-- Greedy list with respect to `S` (`main.tex:225-232`). -/
def IsGreedyListAt (S : Finset ι) (l : List ι) : Prop :=
  IsGreedyList inst.weight (fun x ↦ inst.elemMarginalGain x S) l

theorem isGreedyListAt_iff {S : Finset ι} {l : List ι} :
    inst.IsGreedyListAt S l ↔ IsGreedyList inst.weight (fun x ↦ inst.elemMarginalGain x S) l :=
  Iff.rfl

/-- Greedy order relation on `C` with respect to `S` (Definition 7, `main.tex:225-232`). -/
def IsGreedyOrderAt (S C : Finset ι) (r : ι → ι → Prop) : Prop :=
  IsGreedyOrderRel inst.weight (fun x ↦ inst.elemMarginalGain x S) C r

/-- Canonical greedy-ordered list of a candidate set `C` with respect to `S`. -/
noncomputable def greedyListAt (S C : Finset ι) : List ι :=
  finsetSortDesc (fun x ↦ inst.relMarginalGain x S) C

theorem greedyListAt_nodup (S C : Finset ι) : (inst.greedyListAt S C).Nodup :=
  finsetSortDesc_nodup _ C

theorem greedyListAt_toFinset (S C : Finset ι) : (inst.greedyListAt S C).toFinset = C :=
  finsetSortDesc_toFinset _ C

theorem greedyListAt_isGreedy (S C : Finset ι) :
    inst.IsGreedyListAt S (inst.greedyListAt S C) := by
  have h := finsetSortDesc_pairwise (fun x ↦ inst.relMarginalGain x S) C
  exact h.imp fun {a b} hab ↦ by simpa [SKMInstance.relMarginalGain_eq_div] using hab

theorem linRelaxVal_nonneg {S : Finset ι} (hS : inst.IsFeasible S) (J : Finset ι) :
    0 ≤ inst.linRelaxVal S J :=
  fracKnapsackVal_nonneg inst.weight (inst.budget_sub_setWeight_nonneg hS)
    fun x _ ↦ inst.elemMarginalGain_nonneg x S

theorem fkv_eq_add_linRelaxVal (S J : Finset ι) :
    inst.fkv S J = inst.val S + inst.linRelaxVal S J := by
  rfl

theorem val_le_fkv {S : Finset ι} (hS : inst.IsFeasible S) (J : Finset ι) :
    inst.val S ≤ inst.fkv S J := by
  simp only [fkv]
  linarith [inst.linRelaxVal_nonneg hS J]

theorem fkv_mono_set {S : Finset ι} (hS : inst.IsFeasible S) {J₁ J₂ : Finset ι} (h : J₁ ⊆ J₂) :
    inst.fkv S J₁ ≤ inst.fkv S J₂ :=
  add_le_add_right
    (fracKnapsackVal_mono_set (inst.budget_sub_setWeight_nonneg hS)
      (fun x _ ↦ inst.elemMarginalGain_nonneg x S) h)
    (inst.val S)

/-- 0-1 integer knapsack feasible subsets `X ⊆ J` with `w(X) ≤ B - w(S)`
(Problem `prob2`, `main.tex:187-194`). -/
noncomputable def intKnapsackSubsets (S J : Finset ι) : Finset (Finset ι) := by
  classical
  exact J.powerset.filter fun X ↦ inst.setWeight X ≤ inst.budget - inst.setWeight S

theorem mem_intKnapsackSubsets_iff {S J X : Finset ι} :
    X ∈ inst.intKnapsackSubsets S J ↔
      X ⊆ J ∧ inst.setWeight X ≤ inst.budget - inst.setWeight S := by
  classical
  simp [intKnapsackSubsets]

theorem empty_mem_intKnapsackSubsets {S : Finset ι} (hS : inst.IsFeasible S) (J : Finset ι) :
    ∅ ∈ inst.intKnapsackSubsets S J :=
  inst.mem_intKnapsackSubsets_iff.mpr
    ⟨Finset.empty_subset J, by simpa using inst.budget_sub_setWeight_nonneg hS⟩

/-- Binary 0-1 knapsack value `KV(S, J)` of Definition 8 (`main.tex:279-284`):
`f(S) + max { ∑ x ∈ J, p_x f(x | S) | ∑ x ∈ J, p_x w_x ≤ B - w(S), p_x ∈ {0, 1} }`. -/
noncomputable def kv (S J : Finset ι) : ℝ := by
  classical
  exact if hS : inst.IsFeasible S then
    inst.val S +
      (inst.intKnapsackSubsets S J).sup' ⟨∅, inst.empty_mem_intKnapsackSubsets hS J⟩
        fun X ↦ ∑ x ∈ X, inst.elemMarginalGain x S
  else inst.val S

/-- Characterization of `KV(S, J)` matching the binary vector formulation `p_x ∈ {0, 1}` in
Definition 8 (`main.tex:279-284`). -/
theorem kv_eq_binary_sSup {S : Finset ι} (hS : inst.IsFeasible S) (J : Finset ι) :
    inst.kv S J =
      inst.val S +
        sSup { r : ℝ | ∃ p : ι → ℝ,
          (∀ x ∈ J, p x = 0 ∨ p x = 1) ∧
          ∑ x ∈ J, p x * inst.weight x ≤ inst.budget - inst.setWeight S ∧
          r = ∑ x ∈ J, p x * inst.elemMarginalGain x S } := by
  classical
  unfold kv
  simp only [hS, ↓reduceDIte]
  congr 1
  set hne : (inst.intKnapsackSubsets S J).Nonempty := ⟨∅, inst.empty_mem_intKnapsackSubsets hS J⟩
  set M := (inst.intKnapsackSubsets S J).sup' hne fun X ↦ ∑ x ∈ X, inst.elemMarginalGain x S
  set A := { r : ℝ | ∃ p : ι → ℝ,
    (∀ x ∈ J, p x = 0 ∨ p x = 1) ∧
    ∑ x ∈ J, p x * inst.weight x ≤ inst.budget - inst.setWeight S ∧
    r = ∑ x ∈ J, p x * inst.elemMarginalGain x S }
  have hM_mem : M ∈ A := by
    obtain ⟨X, hXmem, hXeq⟩ :=
      Finset.exists_mem_eq_sup' hne (fun X ↦ ∑ x ∈ X, inst.elemMarginalGain x S)
    obtain ⟨hXJ, hXwt⟩ := inst.mem_intKnapsackSubsets_iff.mp hXmem
    refine ⟨fun x ↦ if x ∈ X then 1 else 0, ?_, ?_, ?_⟩
    · intro x _
      dsimp only
      split_ifs <;> simp
    · calc
        ∑ x ∈ J, (if x ∈ X then (1 : ℝ) else 0) * inst.weight x
            = ∑ x ∈ J, if x ∈ X then inst.weight x else 0 :=
              Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
        _ = ∑ x ∈ X, inst.weight x := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hXJ]
        _ = inst.setWeight X := (inst.setWeight_eq_sum X).symm
        _ ≤ inst.budget - inst.setWeight S := hXwt
    · change M = ∑ x ∈ J, (if x ∈ X then (1 : ℝ) else 0) * inst.elemMarginalGain x S
      rw [show M = ∑ x ∈ X, inst.elemMarginalGain x S from hXeq]
      symm
      calc
        ∑ x ∈ J, (if x ∈ X then (1 : ℝ) else 0) * inst.elemMarginalGain x S
            = ∑ x ∈ J, if x ∈ X then inst.elemMarginalGain x S else 0 :=
              Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
        _ = ∑ x ∈ X, inst.elemMarginalGain x S := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hXJ]
  have hM_ub : ∀ r ∈ A, r ≤ M := by
    rintro r ⟨p, hp01, hpwt, rfl⟩
    let X := J.filter fun x ↦ p x = 1
    have hXJ : X ⊆ J := Finset.filter_subset _ _
    have hp_ind : ∀ x ∈ J, p x = if x ∈ X then 1 else 0 := by
      intro x hx
      rcases hp01 x hx with h0 | h1
      · have hnot : x ∉ X := by simp [X, h0]
        simp [h0, hnot]
      · have hmem : x ∈ X := Finset.mem_filter.mpr ⟨hx, h1⟩
        simp [h1, hmem]
    have hXwt : inst.setWeight X ≤ inst.budget - inst.setWeight S := by
      have hEq : ∑ x ∈ J, p x * inst.weight x = inst.setWeight X := by
        calc
          ∑ x ∈ J, p x * inst.weight x
              = ∑ x ∈ J, if x ∈ X then inst.weight x else 0 :=
                Finset.sum_congr rfl fun x hx ↦ by rw [hp_ind x hx]; split_ifs <;> simp
          _ = ∑ x ∈ X, inst.weight x := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr hXJ]
          _ = inst.setWeight X := (inst.setWeight_eq_sum X).symm
      rwa [← hEq]
    have hXval : ∑ x ∈ J, p x * inst.elemMarginalGain x S = ∑ x ∈ X, inst.elemMarginalGain x S := by
      calc
        ∑ x ∈ J, p x * inst.elemMarginalGain x S
            = ∑ x ∈ J, if x ∈ X then inst.elemMarginalGain x S else 0 :=
              Finset.sum_congr rfl fun x hx ↦ by rw [hp_ind x hx]; split_ifs <;> simp
        _ = ∑ x ∈ X, inst.elemMarginalGain x S := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hXJ]
    rw [hXval]
    exact Finset.le_sup' (fun X ↦ ∑ x ∈ X, inst.elemMarginalGain x S)
      (inst.mem_intKnapsackSubsets_iff.mpr ⟨hXJ, hXwt⟩)
  exact (IsGreatest.csSup_eq ⟨hM_mem, hM_ub⟩).symm

/-- Upper-bound characterization of `KV(S, J)`: if every feasible subset `X ⊆ J` with
`w(X) ≤ B - w(S)` satisfies `f(S) + ∑ x ∈ X, f(x | S) ≤ M`, then `KV(S, J) ≤ M`. -/
theorem kv_le_of_forall {S J : Finset ι} (hS : inst.IsFeasible S) {M : ℝ}
    (hM : ∀ X : Finset ι, X ⊆ J → inst.setWeight X ≤ inst.budget - inst.setWeight S →
      inst.val S + ∑ x ∈ X, inst.elemMarginalGain x S ≤ M) :
    inst.kv S J ≤ M := by
  classical
  unfold kv
  simp only [hS, ↓reduceDIte]
  have hsup :
      (inst.intKnapsackSubsets S J).sup' ⟨∅, inst.empty_mem_intKnapsackSubsets hS J⟩
        (fun X ↦ ∑ x ∈ X, inst.elemMarginalGain x S) ≤ M - inst.val S := by
    refine Finset.sup'_le _ _ fun X hXmem ↦ ?_
    obtain ⟨hXJ, hXwt⟩ := inst.mem_intKnapsackSubsets_iff.mp hXmem
    linarith [hM X hXJ hXwt]
  linarith

/-- `f(S ∪ X) ≤ KV(S, J)` for any `X ⊆ J` with `w(X) ≤ B - w(S)` (`main.tex:182-184`, `286`). -/
theorem val_union_le_kv {S J X : Finset ι} (hS : inst.IsFeasible S)
    (hXJ : X ⊆ J) (hwt : inst.setWeight X ≤ inst.budget - inst.setWeight S) :
    inst.val (S ∪ X) ≤ inst.kv S J := by
  classical
  unfold kv
  simp only [hS, ↓reduceDIte]
  have hsub := inst.val_union_le_add_sum_marginalGain S X
  have hle :
      ∑ x ∈ X, inst.elemMarginalGain x S ≤
        (inst.intKnapsackSubsets S J).sup' ⟨∅, inst.empty_mem_intKnapsackSubsets hS J⟩
          fun Y ↦ ∑ y ∈ Y, inst.elemMarginalGain y S :=
    Finset.le_sup' (fun Y ↦ ∑ y ∈ Y, inst.elemMarginalGain y S)
      (inst.mem_intKnapsackSubsets_iff.mpr ⟨hXJ, hwt⟩)
  linarith

/-- The 0-1 integer knapsack bound is at least as tight as the fractional knapsack bound:
`KV(S, J) ≤ FKV(S, J)` (`main.tex:286-292`). -/
theorem kv_le_fkv {S : Finset ι} (hS : inst.IsFeasible S) (J : Finset ι) :
    inst.kv S J ≤ inst.fkv S J := by
  classical
  unfold kv fkv linRelaxVal
  simp only [hS, ↓reduceDIte]
  refine add_le_add_right ?_ (inst.val S)
  refine Finset.sup'_le _ _ fun X hXmem ↦ ?_
  obtain ⟨hXJ, hXwt⟩ := inst.mem_intKnapsackSubsets_iff.mp hXmem
  rw [inst.setWeight_eq_sum] at hXwt
  exact sum_le_fracKnapsackVal (fun x _ ↦ inst.elemMarginalGain_nonneg x S) hXJ hXwt

/-- Pruning validity for `FKV` (`main.tex:218`): for any `X ⊆ J` with `w(X) ≤ B - w(S)`,
`f(S ∪ X) ≤ FKV(S, J)`. -/
theorem val_union_le_fkv {S J X : Finset ι} (hS : inst.IsFeasible S)
    (hXJ : X ⊆ J) (hwt : inst.setWeight X ≤ inst.budget - inst.setWeight S) :
    inst.val (S ∪ X) ≤ inst.fkv S J :=
  (inst.val_union_le_kv hS hXJ hwt).trans (inst.kv_le_fkv hS J)

/-- Pruning test soundness for `FKV` (`in2`, `main.tex:169-171`, `218`): if `FKV(S, C(S)) ≤ s*`,
then every descendant `D` of `S` in `T` satisfies `f(D) ≤ s*`. -/
theorem pruning_sound_of_fkv_le {T : BasicSearchTree inst} {S : Finset ι} {sStar : ℝ}
    (hS : inst.IsFeasible S) (hprune : inst.fkv S (T.candidateSet S) ≤ sStar)
    {D : Finset ι} (hdesc : T.IsDescendant S D) :
    inst.val D ≤ sStar := by
  obtain ⟨X, hXsub, hXwt, rfl⟩ := T.isDescendant_spec hS hdesc
  exact (inst.val_union_le_fkv hS hXsub hXwt).trans hprune

/-- Pruning test soundness for `KV` (Algorithm 1+, `main.tex:294-296`): if `KV(S, C(S)) ≤ s*`,
then every descendant `D` of `S` in `T` satisfies `f(D) ≤ s*`. -/
theorem pruning_sound_of_kv_le {T : BasicSearchTree inst} {S : Finset ι} {sStar : ℝ}
    (hS : inst.IsFeasible S) (hprune : inst.kv S (T.candidateSet S) ≤ sStar)
    {D : Finset ι} (hdesc : T.IsDescendant S D) :
    inst.val D ≤ sStar := by
  obtain ⟨X, hXsub, hXwt, rfl⟩ := T.isDescendant_spec hS hdesc
  exact (inst.val_union_le_kv hS hXsub hXwt).trans hprune

end SKMInstance

attribute [nolint defsWithUnderscore]
  insertDesc sortDesc finsetSortDesc IsFracFeasible fracKnapsackVals fracKnapsackVal
  IsGreedyList IsGreedyOrderRel criticalIndex greedyFracSol
  SKMInstance.linRelaxVal SKMInstance.fkv SKMInstance.IsGreedyListAt
  SKMInstance.IsGreedyOrderAt SKMInstance.greedyListAt SKMInstance.intKnapsackSubsets
  SKMInstance.kv

end Papers.arxiv_2507_16149
