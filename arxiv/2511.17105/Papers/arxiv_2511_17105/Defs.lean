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

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Structural Properties of UJSSP

This module formalizes Section 1 (Introduction) and Algorithm 1 (`alg:ga`) of
"The Unreliable Job Selection and Sequencing Problem" (`arXiv:2511.17105`) by Alessandro Agnetis,
Roel Leus, Emmeline Perneel, and Ilaria Salvadori.

## Main definitions

* `UJSSPInstance`: a finite instance of the Unreliable Job Selection and Sequencing Problem with
  success probabilities `π_j ∈ [0, 1]`, rewards `r_j ≥ 0`, and selection costs `c_j ≥ 0`.
* `seqReward`, `seqNetProfit`: expected reward `R(S, σ)` (Eq. `eq:exprofit`) and expected net
  profit `z(S, σ)` (Eq. `eq:netprofit`) of a job sequence `σ`.
* `zRatio`, `UJSSPInstance.IsZOrdered`: the `Z`-index `Z_j = π_j r_j / (1 - π_j)` (Eq. `eq:zrule`)
  and its division-free cross-multiplied ordering predicate.
* `subsetProd`, `subsetCost`, `subsetReward`, `subsetNetProfit`, `IsOptimalSubset`: canonical
  `Z`-ordered subset evaluation `R(S)` and `z(S)`.
* `IsGreedyTrace`, `IsGreedyOutput`, `greedyAlgorithm`: specification (under arbitrary tie-breaking)
  and canonical realization of Algorithm 1 (`alg:ga`).

## Main results

* `seqReward_eq_sum`: closed-form sum formula (Eq. `eq:exprofit`).
* `seqReward_le_subsetReward`, `seqNetProfit_le_subsetNetProfit`: optimality of the `Z`-ordering
  (Eq. `eq:zrule`, Kadane 1969 / Mitten 1960).
* `subsetReward_union_of_lt`, `subsetReward_marginalGain`: downward-recursive decomposition and
  explicit marginal-gain formula for `R(S)`.
* `subsetReward_mono`, `subsetReward_isSubmodular`, `subsetNetProfit_isSubmodular`: monotonicity
  and submodularity of `R(S)` and `z(S)` via `Cslib.Algorithms.Lean.Submodular.IsSubmodular`.
-/

public section

namespace Papers.arxiv_2511_17105

open Finset Cslib.Algorithms.Lean.Submodular

/-- An instance of the Unreliable Job Selection and Sequencing Problem (UJSSP) with `n` jobs.
Job `j` has success probability `prob j ∈ [0, 1]`, reward `reward j ≥ 0` upon successful
completion, and selection cost `cost j ≥ 0` incurred whenever job `j` is selected. -/
@[ext]
structure UJSSPInstance (n : ℕ) where
  /-- Success probability `π_j ∈ [0, 1]` of job `j`. -/
  prob : Fin n → ℝ
  /-- Reward `r_j ≥ 0` obtained if job `j` completes successfully. -/
  reward : Fin n → ℝ
  /-- Selection cost `c_j ≥ 0` paid whenever job `j` is selected. -/
  cost : Fin n → ℝ
  /-- Success probabilities are non-negative. -/
  prob_nonneg : ∀ j, 0 ≤ prob j
  /-- Success probabilities are at most `1`. -/
  prob_le_one : ∀ j, prob j ≤ 1
  /-- Rewards are non-negative. -/
  reward_nonneg : ∀ j, 0 ≤ reward j
  /-- Costs are non-negative. -/
  cost_nonneg : ∀ j, 0 ≤ cost j

namespace UJSSPInstance

variable {n : ℕ} (inst : UJSSPInstance n)

/-- The failure probability `1 - π_j` is non-negative. -/
theorem one_sub_prob_nonneg (j : Fin n) : 0 ≤ 1 - inst.prob j :=
  sub_nonneg.mpr (inst.prob_le_one j)

/-- The one-job expected reward `π_j * r_j` is non-negative. -/
theorem prob_mul_reward_nonneg (j : Fin n) : 0 ≤ inst.prob j * inst.reward j :=
  mul_nonneg (inst.prob_nonneg j) (inst.reward_nonneg j)

/-- The `Z`-index `Z_j = π_j r_j / (1 - π_j)` from Eq. (`eq:zrule`). -/
noncomputable def zRatio (j : Fin n) : ℝ :=
  inst.prob j * inst.reward j / (1 - inst.prob j)

/-- Explicit formula for `zRatio`. -/
theorem zRatio_eq (j : Fin n) :
    inst.zRatio j = inst.prob j * inst.reward j / (1 - inst.prob j) := by
  simp [zRatio]

/-- The `Z`-index is non-negative. -/
theorem zRatio_nonneg (j : Fin n) : 0 ≤ inst.zRatio j :=
  div_nonneg (inst.prob_mul_reward_nonneg j) (inst.one_sub_prob_nonneg j)

/-- Division-free `Z`-ordering condition: jobs are indexed in non-increasing order of `Z_j`,
stated cross-multiplied as `π_j r_j (1 - π_i) ≤ π_i r_i (1 - π_j)` for all `i ≤ j`, which agrees
with `Antitone inst.zRatio` whenever `π_j < 1` and also accommodates `π_j = 1`. -/
def IsZOrdered : Prop :=
  ∀ ⦃i j : Fin n⦄, i ≤ j →
    inst.prob j * inst.reward j * (1 - inst.prob i) ≤
      inst.prob i * inst.reward i * (1 - inst.prob j)

/-- Characterization of `IsZOrdered`. -/
theorem isZOrdered_iff :
    inst.IsZOrdered ↔
      ∀ ⦃i j : Fin n⦄, i ≤ j →
        inst.prob j * inst.reward j * (1 - inst.prob i) ≤
          inst.prob i * inst.reward i * (1 - inst.prob j) := by
  simp [IsZOrdered]

/-- When all success probabilities are strictly less than `1`, `IsZOrdered` is equivalent to
`Antitone inst.zRatio`. -/
theorem isZOrdered_iff_antitone_zRatio (hlt : ∀ j, inst.prob j < 1) :
    inst.IsZOrdered ↔ Antitone inst.zRatio := by
  constructor
  · intro h i j hij
    have hi : 0 < 1 - inst.prob i := sub_pos.mpr (hlt i)
    have hj : 0 < 1 - inst.prob j := sub_pos.mpr (hlt j)
    simpa only [zRatio, div_le_div_iff₀ hj hi] using h hij
  · intro h i j hij
    have hi : 0 < 1 - inst.prob i := sub_pos.mpr (hlt i)
    have hj : 0 < 1 - inst.prob j := sub_pos.mpr (hlt j)
    have hle := h hij
    rwa [zRatio, zRatio, div_le_div_iff₀ hj hi] at hle

end UJSSPInstance

/-! ## Sequence Evaluation and Optimality of the Z-Ordering -/

section Sequence

variable {n : ℕ} (inst : UJSSPInstance n)

/-- Expected reward `R(S, σ)` of processing a sequence `σ` of jobs (Eq. `eq:exprofit`). -/
def seqReward : List (Fin n) → ℝ
  | [] => 0
  | j :: σ => inst.prob j * (inst.reward j + seqReward σ)

@[simp]
theorem seqReward_nil : seqReward inst [] = 0 := by
  simp [seqReward]

@[simp]
theorem seqReward_cons (j : Fin n) (σ : List (Fin n)) :
    seqReward inst (j :: σ) = inst.prob j * (inst.reward j + seqReward inst σ) := by
  simp [seqReward]

theorem seqReward_singleton (j : Fin n) :
    seqReward inst [j] = inst.prob j * inst.reward j := by
  simp [seqReward]

/-- Expected reward of a sequence is non-negative. -/
theorem seqReward_nonneg (σ : List (Fin n)) : 0 ≤ seqReward inst σ := by
  induction σ with
  | nil => simp
  | cons j σ ih =>
    simp only [seqReward_cons]
    exact mul_nonneg (inst.prob_nonneg j) (add_nonneg (inst.reward_nonneg j) ih)

/-- Downward-recursive split of `seqReward` over list concatenation. -/
theorem seqReward_append (σ τ : List (Fin n)) :
    seqReward inst (σ ++ τ) = seqReward inst σ + (σ.map inst.prob).prod * seqReward inst τ := by
  induction σ with
  | nil => simp
  | cons j σ ih =>
    simp only [List.cons_append, seqReward_cons, ih, List.map_cons, List.prod_cons]
    ring

/-- Closed-form sum formula for `seqReward` matching Eq. (`eq:exprofit`):
`R(S, σ) = ∑_{k=0}^{|σ|-1} r_{σ(k)} ∏_{i=0}^{k} π_{σ(i)}`. -/
theorem seqReward_eq_sum (σ : List (Fin n)) :
    seqReward inst σ =
      ∑ k : Fin σ.length,
        inst.reward σ[k] * ∏ i : Fin (k.val + 1), inst.prob (σ[i.val]'(by omega)) := by
  induction σ with
  | nil => simp
  | cons j σ ih =>
    rw [seqReward_cons, ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    congr 1
    · change inst.prob j * inst.reward j =
        inst.reward j * ∏ i : Fin 1, inst.prob ((j :: σ)[i.val]'(by simp))
      rw [Fin.prod_univ_one]
      simp [mul_comm]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hprod :
          (∏ i : Fin ((k.succ : Fin (σ.length + 1)).val + 1),
              inst.prob ((j :: σ)[i.val]'(by
                have hi := i.isLt
                have hk := k.isLt
                simp only [List.length_cons, Fin.val_succ] at hi ⊢
                omega))) =
            inst.prob j * ∏ i : Fin (k.val + 1), inst.prob (σ[i.val]'(by omega)) := by
        change (∏ i : Fin ((k.val + 1) + 1),
            inst.prob ((j :: σ)[i.val]'(by simp; omega))) = _
        rw [Fin.prod_univ_succ]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [hprod]
      have hrew : (j :: σ)[k.succ] = σ[k] := by
        simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
      rw [hrew]
      ring

/-- Expected net profit `z(S, σ) = R(S, σ) - ∑_{j ∈ σ} c_j` (Eq. `eq:netprofit`). -/
def seqNetProfit (σ : List (Fin n)) : ℝ :=
  seqReward inst σ - (σ.map inst.cost).sum

/-- Explicit formula `z(S, σ) = R(S, σ) - ∑_{j ∈ σ} c_j`. -/
theorem seqNetProfit_eq (σ : List (Fin n)) :
    seqNetProfit inst σ = seqReward inst σ - (σ.map inst.cost).sum := by
  simp [seqNetProfit]

@[simp]
theorem seqNetProfit_nil : seqNetProfit inst [] = 0 := by
  simp [seqNetProfit]

@[simp]
theorem seqNetProfit_singleton (j : Fin n) :
    seqNetProfit inst [j] = inst.prob j * inst.reward j - inst.cost j := by
  simp [seqNetProfit]

/-- Adjacent interchange lemma: swapping an adjacent inverted pair `(b, a)` with `a ≤ b`
cannot decrease `seqReward` when the instance is `Z`-ordered. -/
theorem seqReward_swap_adj (hz : inst.IsZOrdered) (l₁ l₂ : List (Fin n)) {a b : Fin n}
    (hab : a ≤ b) :
    seqReward inst (l₁ ++ b :: a :: l₂) ≤ seqReward inst (l₁ ++ a :: b :: l₂) := by
  rw [seqReward_append, seqReward_append]
  have hprod : 0 ≤ (l₁.map inst.prob).prod :=
    List.prod_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      exact inst.prob_nonneg j
  have hdiff :
      seqReward inst (b :: a :: l₂) ≤ seqReward inst (a :: b :: l₂) := by
    simp only [seqReward_cons]
    have hkey := hz hab
    linarith
  nlinarith

/-- Number of inversions in a list of `Fin n`. -/
private def invCount : List (Fin n) → ℕ
  | [] => 0
  | a :: l => (l.filter (· < a)).length + invCount l

private theorem invCount_append (l₁ l₂ : List (Fin n)) :
    invCount (l₁ ++ l₂) =
      invCount l₁ + invCount l₂ + (l₁.map fun a => (l₂.filter (· < a)).length).sum := by
  induction l₁ with
  | nil => simp [invCount]
  | cons a l₁ ih =>
    simp only [List.cons_append, invCount, List.filter_append, List.length_append,
      List.map_cons, List.sum_cons, ih]
    omega

private theorem invCount_swap_adj_lt (l₁ l₂ : List (Fin n)) {a b : Fin n} (hab : a < b) :
    invCount (l₁ ++ a :: b :: l₂) < invCount (l₁ ++ b :: a :: l₂) := by
  rw [invCount_append, invCount_append]
  have hmap :
      (l₁.map fun x => ((a :: b :: l₂).filter (· < x)).length) =
        (l₁.map fun x => ((b :: a :: l₂).filter (· < x)).length) := by
    refine List.map_congr_left fun x _ => ?_
    simp only [List.filter_cons]
    by_cases hax : a < x <;> by_cases hbx : b < x <;> simp [hax, hbx]
  rw [hmap]
  simp only [invCount, List.filter_cons, decide_eq_true_eq, hab, ↓reduceIte,
    show ¬ b < a from not_lt.mpr hab.le, List.length_cons]
  omega

private theorem exists_adj_inversion {σ : List (Fin n)} (h : ¬ σ.Pairwise (· ≤ ·)) :
    ∃ l₁ b a l₂, σ = l₁ ++ b :: a :: l₂ ∧ a < b := by
  induction σ with
  | nil => exact absurd List.Pairwise.nil h
  | cons x l ih =>
    by_cases hl : l.Pairwise (· ≤ ·)
    · cases l with
      | nil => exact absurd (List.pairwise_singleton _ _) h
      | cons y l' =>
        by_cases hxy : x ≤ y
        · exfalso
          apply h
          refine List.pairwise_cons.mpr ⟨?_, hl⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hxy
          · exact hxy.trans ((List.pairwise_cons.mp hl).1 z hz')
        · exact ⟨[], x, y, l', rfl, lt_of_not_ge hxy⟩
    · obtain ⟨l₁, b, a, l₂, rfl, hab⟩ := ih hl
      exact ⟨x :: l₁, b, a, l₂, rfl, hab⟩

end Sequence

/-! ## Canonical Z-Ordered Subset Functions -/

section Subset

variable {n : ℕ} (inst : UJSSPInstance n)

/-- Canonical `Z`-ordered sequence of the jobs in `S`, listed in increasing index order. -/
def subsetSeq (S : Finset (Fin n)) : List (Fin n) :=
  S.sort (· ≤ ·)

@[simp]
theorem subsetSeq_empty : subsetSeq (∅ : Finset (Fin n)) = [] := by
  simp [subsetSeq]

@[simp]
theorem subsetSeq_singleton (j : Fin n) : subsetSeq ({j} : Finset (Fin n)) = [j] := by
  simp [subsetSeq]

theorem subsetSeq_nodup (S : Finset (Fin n)) : (subsetSeq S).Nodup :=
  S.sort_nodup (· ≤ ·)

theorem subsetSeq_pairwise_lt (S : Finset (Fin n)) : (subsetSeq S).Pairwise (· < ·) := by
  have hle : (subsetSeq S).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (subsetSeq S).Nodup := subsetSeq_nodup S
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have hne : (subsetSeq S)[i] ≠ (subsetSeq S)[j] := fun heq => by
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact hij.ne (congrArg Fin.val this)
  exact lt_of_le_of_ne (hle i j hi hj hij) hne

theorem mem_subsetSeq {S : Finset (Fin n)} {j : Fin n} : j ∈ subsetSeq S ↔ j ∈ S :=
  S.mem_sort (· ≤ ·)

theorem toFinset_subsetSeq (S : Finset (Fin n)) : (subsetSeq S).toFinset = S := by
  ext j
  simp [mem_subsetSeq]

theorem length_subsetSeq (S : Finset (Fin n)) : (subsetSeq S).length = S.card :=
  S.length_sort (· ≤ ·)

theorem subsetSeq_eq_of_pairwise_nodup {σ : List (Fin n)} (hnd : σ.Nodup)
    (hsort : σ.Pairwise (· ≤ ·)) : σ = subsetSeq σ.toFinset := by
  have hlt : σ.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hsort ⊢
    intro i j hi hj hij
    have hle := hsort i j hi hj hij
    have hne : σ[i] ≠ σ[j] := fun heq => by
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      exact hij.ne (congrArg Fin.val this)
    exact lt_of_le_of_ne hle hne
  have hperm : σ.Perm (subsetSeq σ.toFinset) :=
    (List.perm_ext_iff_of_nodup hnd (subsetSeq_nodup _)).mpr fun x => by
      simp [mem_subsetSeq]
  exact hperm.eq_of_pairwise' hlt (subsetSeq_pairwise_lt _)

/-- Canonical `Z`-ordered sequence of a disjoint union `A ∪ B` with `A < B` is `subsetSeq A ++
subsetSeq B`. -/
theorem subsetSeq_union_of_lt {A B : Finset (Fin n)} (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    subsetSeq (A ∪ B) = subsetSeq A ++ subsetSeq B := by
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
    (hAB x hxA x hxB).ne rfl
  have hnd : (subsetSeq A ++ subsetSeq B).Nodup := by
    rw [List.nodup_append]
    refine ⟨subsetSeq_nodup A, subsetSeq_nodup B, fun x hxA y hyB hxy => ?_⟩
    subst hxy
    exact Finset.disjoint_left.mp hdisj (mem_subsetSeq.mp hxA) (mem_subsetSeq.mp hyB)
  have hpair : (subsetSeq A ++ subsetSeq B).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨(subsetSeq_pairwise_lt A).imp le_of_lt, (subsetSeq_pairwise_lt B).imp le_of_lt,
      fun a ha b hb => (hAB a (mem_subsetSeq.mp ha) b (mem_subsetSeq.mp hb)).le⟩
  have hfin : (subsetSeq A ++ subsetSeq B).toFinset = A ∪ B := by
    ext x
    simp [mem_subsetSeq]
  simpa only [hfin] using (subsetSeq_eq_of_pairwise_nodup hnd hpair).symm

/-- Joint success probability `ρ(S) = ∏_{j ∈ S} π_j` of all jobs in `S`. -/
def subsetProd (S : Finset (Fin n)) : ℝ :=
  ∏ j ∈ S, inst.prob j

/-- Total selection cost `c(S) = ∑_{j ∈ S} c_j` of all jobs in `S`. -/
def subsetCost (S : Finset (Fin n)) : ℝ :=
  ∑ j ∈ S, inst.cost j

/-- Expected reward `R(S) = R(S, σ_Z)` of subset `S` under the canonical `Z`-ordering. -/
def subsetReward (S : Finset (Fin n)) : ℝ :=
  seqReward inst (subsetSeq S)

/-- Expected net profit `z(S) = R(S) - c(S)` of subset `S` under the canonical `Z`-ordering. -/
def subsetNetProfit (S : Finset (Fin n)) : ℝ :=
  subsetReward inst S - subsetCost inst S

/-- A subset `S` is optimal for UJSSP if it maximizes `subsetNetProfit` over all subsets. -/
def IsOptimalSubset (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), subsetNetProfit inst T ≤ subsetNetProfit inst S

/-- Explicit product formula for `subsetProd`. -/
theorem subsetProd_eq_prod (S : Finset (Fin n)) :
    subsetProd inst S = ∏ j ∈ S, inst.prob j := by
  simp [subsetProd]

/-- Explicit sum formula for `subsetCost`. -/
theorem subsetCost_eq_sum (S : Finset (Fin n)) :
    subsetCost inst S = ∑ j ∈ S, inst.cost j := by
  simp [subsetCost]

/-- Explicit sequence formula for `subsetReward`. -/
theorem subsetReward_eq_seqReward (S : Finset (Fin n)) :
    subsetReward inst S = seqReward inst (subsetSeq S) := by
  simp [subsetReward]

/-- Explicit decomposition `z(S) = R(S) - c(S)`. -/
theorem subsetNetProfit_eq (S : Finset (Fin n)) :
    subsetNetProfit inst S = subsetReward inst S - subsetCost inst S := by
  simp [subsetNetProfit]

/-- Characterization of `IsOptimalSubset`. -/
theorem isOptimalSubset_iff (S : Finset (Fin n)) :
    IsOptimalSubset inst S ↔
      ∀ T : Finset (Fin n), subsetNetProfit inst T ≤ subsetNetProfit inst S := by
  simp [IsOptimalSubset]

/-- The `k`-th element of `subsetSeq S` has exactly `k` elements of `S` strictly below it. -/
theorem card_filter_lt_getElem_subsetSeq {S : Finset (Fin n)} {k : ℕ}
    (hk : k < (subsetSeq S).length) :
    (S.filter (· < (subsetSeq S)[k]'hk)).card = k := by
  have hlt_pair := subsetSeq_pairwise_lt S
  rw [List.pairwise_iff_getElem] at hlt_pair
  have hbij : (Finset.range k).card = (S.filter (· < (subsetSeq S)[k]'hk)).card := by
    refine Finset.card_bij
      (fun m hm => (subsetSeq S)[m]'((Finset.mem_range.mp hm).trans hk)) ?_ ?_ ?_
    · intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      exact Finset.mem_filter.mpr
        ⟨mem_subsetSeq.mp (List.getElem_mem (hmk.trans hk)), hlt_pair m k (hmk.trans hk) hk hmk⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : m₁ < (subsetSeq S).length := (Finset.mem_range.mp hm₁).trans hk
      have h2 : m₂ < (subsetSeq S).length := (Finset.mem_range.mp hm₂).trans hk
      have hinj := List.nodup_iff_injective_getElem.mp (subsetSeq_nodup S)
      exact congrArg Fin.val (hinj (a₁ := ⟨m₁, h1⟩) (a₂ := ⟨m₂, h2⟩) heq)
    · intro y hy
      have hymem : y ∈ subsetSeq S := mem_subsetSeq.mpr (Finset.mem_filter.mp hy).1
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hymem
      have hyk : (subsetSeq S)[m]'hm < (subsetSeq S)[k]'hk := (Finset.mem_filter.mp hy).2
      have hmk : m < k := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
        · exact hyk.ne rfl
        · exact (hyk.trans (hlt_pair k m hk hm hgt)).ne rfl
      exact ⟨m, Finset.mem_range.mpr hmk, rfl⟩
  simpa using hbij.symm

/-- Looking up an element `i ∈ S` by its rank `|S_{< i}|` in `subsetSeq S` recovers `i`. -/
theorem getElem_subsetSeq_card_filter_lt {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (hlt : (S.filter (· < i)).card < (subsetSeq S).length) :
    (subsetSeq S)[(S.filter (· < i)).card]'hlt = i := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_subsetSeq.mpr hi)
  simp only [card_filter_lt_getElem_subsetSeq hk]

@[simp]
theorem subsetProd_empty : subsetProd inst ∅ = 1 := by
  simp [subsetProd]

@[simp]
theorem subsetProd_singleton (j : Fin n) : subsetProd inst {j} = inst.prob j := by
  simp [subsetProd]

theorem subsetProd_insert {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    subsetProd inst (insert j S) = inst.prob j * subsetProd inst S :=
  Finset.prod_insert hj

theorem subsetProd_union {A B : Finset (Fin n)} (h : Disjoint A B) :
    subsetProd inst (A ∪ B) = subsetProd inst A * subsetProd inst B :=
  Finset.prod_union h

theorem subsetProd_nonneg (S : Finset (Fin n)) : 0 ≤ subsetProd inst S :=
  Finset.prod_nonneg fun j _ => inst.prob_nonneg j

theorem subsetProd_le_one (S : Finset (Fin n)) : subsetProd inst S ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [subsetProd_insert inst hj]
    nlinarith [inst.prob_nonneg j, inst.prob_le_one j, subsetProd_nonneg inst S, ih]

theorem subsetProd_anti : Antitone (subsetProd inst) := by
  intro A B hAB
  rw [subsetProd, subsetProd, ← Finset.prod_sdiff hAB]
  exact mul_le_of_le_one_left (subsetProd_nonneg inst A) (subsetProd_le_one inst (B \ A))

theorem map_prob_prod_subsetSeq (S : Finset (Fin n)) :
    ((subsetSeq S).map inst.prob).prod = subsetProd inst S := by
  rw [subsetProd, ← Finset.prod_map_toList]
  have hperm : (subsetSeq S).Perm S.toList :=
    (List.perm_ext_iff_of_nodup (subsetSeq_nodup S) S.nodup_toList).mpr fun x => by
      simp [mem_subsetSeq]
  exact (hperm.map inst.prob).prod_eq

theorem map_cost_sum_subsetSeq (S : Finset (Fin n)) :
    ((subsetSeq S).map inst.cost).sum = subsetCost inst S := by
  rw [subsetCost, ← Finset.sum_map_toList]
  have hperm : (subsetSeq S).Perm S.toList :=
    (List.perm_ext_iff_of_nodup (subsetSeq_nodup S) S.nodup_toList).mpr fun x => by
      simp [mem_subsetSeq]
  exact (hperm.map inst.cost).sum_eq

@[simp]
theorem subsetCost_empty : subsetCost inst ∅ = 0 := by
  simp [subsetCost]

@[simp]
theorem subsetCost_singleton (j : Fin n) : subsetCost inst {j} = inst.cost j := by
  simp [subsetCost]

theorem subsetCost_insert {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    subsetCost inst (insert j S) = inst.cost j + subsetCost inst S :=
  Finset.sum_insert hj

theorem subsetCost_union {A B : Finset (Fin n)} (h : Disjoint A B) :
    subsetCost inst (A ∪ B) = subsetCost inst A + subsetCost inst B :=
  Finset.sum_union h

theorem subsetCost_nonneg (S : Finset (Fin n)) : 0 ≤ subsetCost inst S :=
  Finset.sum_nonneg fun j _ => inst.cost_nonneg j

@[simp]
theorem subsetReward_empty : subsetReward inst ∅ = 0 := by
  simp [subsetReward]

@[simp]
theorem subsetReward_singleton (j : Fin n) :
    subsetReward inst {j} = inst.prob j * inst.reward j := by
  simp [subsetReward]

theorem subsetReward_nonneg (S : Finset (Fin n)) : 0 ≤ subsetReward inst S :=
  seqReward_nonneg inst (subsetSeq S)

@[simp]
theorem subsetNetProfit_empty : subsetNetProfit inst ∅ = 0 := by
  simp [subsetNetProfit]

@[simp]
theorem subsetNetProfit_singleton (j : Fin n) :
    subsetNetProfit inst {j} = inst.prob j * inst.reward j - inst.cost j := by
  simp [subsetNetProfit]

theorem seqNetProfit_subsetSeq (S : Finset (Fin n)) :
    seqNetProfit inst (subsetSeq S) = subsetNetProfit inst S := by
  rw [seqNetProfit, subsetNetProfit, subsetReward, map_cost_sum_subsetSeq]

/-- **Optimality of the `Z`-ordering (Section 1, Eq. `eq:zrule`)**: for any `Z`-ordered UJSSP
instance and any duplicate-free sequence `σ`, its expected reward is at most the canonical
`Z`-ordered expected reward of its job set. -/
theorem seqReward_le_subsetReward (hz : inst.IsZOrdered) {σ : List (Fin n)} (hnd : σ.Nodup) :
    seqReward inst σ ≤ subsetReward inst σ.toFinset := by
  suffices h : ∀ k (τ : List (Fin n)), invCount τ = k → τ.Nodup →
      seqReward inst τ ≤ subsetReward inst τ.toFinset from h (invCount σ) σ rfl hnd
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro τ hk hndτ
    by_cases hsort : τ.Pairwise (· ≤ ·)
    · rw [subsetReward, ← subsetSeq_eq_of_pairwise_nodup hndτ hsort]
    · obtain ⟨l₁, b, a, l₂, rfl, hab⟩ := exists_adj_inversion hsort
      let τ' := l₁ ++ a :: b :: l₂
      have hlt : invCount τ' < k := hk ▸ invCount_swap_adj_lt l₁ l₂ hab
      have hperm : τ'.Perm (l₁ ++ b :: a :: l₂) :=
        List.Perm.append_left l₁ (List.Perm.swap b a l₂)
      have hnd' : τ'.Nodup := (hperm.nodup_iff).mpr hndτ
      have hfin : τ'.toFinset = (l₁ ++ b :: a :: l₂).toFinset := by
        ext x
        simpa only [List.mem_toFinset] using hperm.mem_iff
      calc
        seqReward inst (l₁ ++ b :: a :: l₂)
            ≤ seqReward inst τ' := seqReward_swap_adj inst hz l₁ l₂ hab.le
        _ ≤ subsetReward inst τ'.toFinset := ih (invCount τ') hlt τ' rfl hnd'
        _ = subsetReward inst (l₁ ++ b :: a :: l₂).toFinset := by rw [hfin]

/-- **Net-profit optimality of the `Z`-ordering**: for any `Z`-ordered instance and duplicate-free
sequence `σ`, `z(S, σ) ≤ z(S, σ_Z)`. -/
theorem seqNetProfit_le_subsetNetProfit (hz : inst.IsZOrdered) {σ : List (Fin n)} (hnd : σ.Nodup) :
    seqNetProfit inst σ ≤ subsetNetProfit inst σ.toFinset := by
  have hperm : σ.Perm (subsetSeq σ.toFinset) :=
    (List.perm_ext_iff_of_nodup hnd (subsetSeq_nodup _)).mpr fun x => by
      simp [mem_subsetSeq]
  have hcost : (σ.map inst.cost).sum = subsetCost inst σ.toFinset := by
    rw [← map_cost_sum_subsetSeq inst σ.toFinset]
    exact (hperm.map inst.cost).sum_eq
  rw [seqNetProfit, subsetNetProfit, hcost]
  linarith [seqReward_le_subsetReward inst hz hnd]

/-- Downward-recursive decomposition of `subsetReward`: when every job in `A` precedes every job
in `B`, `R(A ∪ B) = R(A) + ρ(A) * R(B)`. -/
theorem subsetReward_union_of_lt {A B : Finset (Fin n)} (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    subsetReward inst (A ∪ B) = subsetReward inst A + subsetProd inst A * subsetReward inst B := by
  rw [subsetReward, subsetSeq_union_of_lt hAB, seqReward_append, map_prob_prod_subsetSeq]
  rfl

/-- Prepending a job strictly preceding all elements of `S`. -/
theorem subsetReward_insert_lt {j : Fin n} {S : Finset (Fin n)} (h : ∀ s ∈ S, j < s) :
    subsetReward inst (insert j S) = inst.prob j * (inst.reward j + subsetReward inst S) := by
  rw [← Finset.singleton_union,
    subsetReward_union_of_lt inst (fun a ha b hb => by
      rw [Finset.mem_singleton.mp ha]; exact h b hb),
    subsetReward_singleton, subsetProd_singleton]
  ring

/-- Appending a job strictly following all elements of `S`. -/
theorem subsetReward_insert_gt {j : Fin n} {S : Finset (Fin n)} (h : ∀ s ∈ S, s < j) :
    subsetReward inst (insert j S) =
      subsetReward inst S + subsetProd inst S * (inst.prob j * inst.reward j) := by
  rw [Finset.insert_eq, Finset.union_comm,
    subsetReward_union_of_lt inst (fun a ha b hb => by
      rw [Finset.mem_singleton.mp hb]; exact h a ha),
    subsetReward_singleton]

/-- Splitting a subset `S` around a threshold index `j` (with `j ∉ S`) via `< j` and `> j`. -/
theorem subsetReward_split_notMem {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    subsetReward inst S =
      subsetReward inst (S.filter (· < j)) +
        subsetProd inst (S.filter (· < j)) * subsetReward inst (S.filter (j < ·)) := by
  have hunion : S = S.filter (· < j) ∪ S.filter (j < ·) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x j with hlt | rfl | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact absurd hx hj
      · exact Or.inr ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  conv_lhs => rw [hunion]
  exact subsetReward_union_of_lt inst fun a ha b hb =>
    (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2

/-- Splitting `insert j S` around `j` when `j ∉ S`. -/
theorem subsetReward_insert_split {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    subsetReward inst (insert j S) =
      subsetReward inst (S.filter (· < j)) +
        subsetProd inst (S.filter (· < j)) *
          (inst.prob j * (inst.reward j + subsetReward inst (S.filter (j < ·)))) := by
  have hunion : insert j S = S.filter (· < j) ∪ insert j (S.filter (j < ·)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · rcases lt_trichotomy x j with hlt | rfl | hgt
        · exact Or.inl ⟨hx, hlt⟩
        · exact absurd hx hj
        · exact Or.inr (Or.inr ⟨hx, hgt⟩)
    · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
      · exact Or.inr hx
      · exact Or.inl rfl
      · exact Or.inr hx
  rw [hunion, subsetReward_union_of_lt inst (fun a ha b hb => by
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (Finset.mem_filter.mp ha).2
    · exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb').2),
    subsetReward_insert_lt inst (fun s hs => (Finset.mem_filter.mp hs).2)]

/-- Explicit marginal gain formula for adding `j ∉ S` to `S`:
`R(S ∪ {j}) - R(S) = ρ(S_{< j}) * (π_j r_j - (1 - π_j) R(S_{> j}))`. -/
theorem subsetReward_marginalGain {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    marginalGain (subsetReward inst) S j =
      subsetProd inst (S.filter (· < j)) *
        (inst.prob j * inst.reward j -
          (1 - inst.prob j) * subsetReward inst (S.filter (j < ·))) := by
  rw [marginalGain, subsetReward_insert_split inst hj, subsetReward_split_notMem inst hj]
  ring

/-- Closed-form Finset sum formula for `subsetReward`:
`R(S) = ∑_{j ∈ S} π_j r_j ∏_{i ∈ S, i < j} π_i`. -/
theorem subsetReward_eq_sum_lt (S : Finset (Fin n)) :
    subsetReward inst S =
      ∑ j ∈ S, inst.prob j * inst.reward j * ∏ i ∈ S.filter (· < j), inst.prob i := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · let m := S.min' hS
      have hm : m ∈ S := S.min'_mem hS
      let S' := S.erase m
      have hlt : ∀ s ∈ S', m < s := fun s hs =>
        lt_of_le_of_ne (S.min'_le s (Finset.mem_of_mem_erase hs)) (Finset.ne_of_mem_erase hs).symm
      have hS_eq : S = insert m S' := (Finset.insert_erase hm).symm
      have hcard : S' ⊂ S := Finset.erase_ssubset hm
      rw [hS_eq, subsetReward_insert_lt inst hlt, ih S' hcard,
        Finset.sum_insert (Finset.notMem_erase m S)]
      have hfilt_m : (insert m S').filter (· < m) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and,
          not_lt]
        rintro (rfl | hx)
        · exact le_rfl
        · exact (hlt x hx).le
      rw [hfilt_m, Finset.prod_empty, mul_one, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      have hms : m < s := hlt s hs
      have hfilt_s : (insert m S').filter (· < s) = insert m (S'.filter (· < s)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxs⟩
        · rintro (rfl | ⟨hx, hxs⟩)
          · exact ⟨Or.inl rfl, hms⟩
          · exact ⟨Or.inr hx, hxs⟩
      rw [hfilt_s, Finset.prod_insert (by simp [S'])]
      ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- Closed-form Finset sum formula using `≤ j`:
`R(S) = ∑_{j ∈ S} r_j ∏_{i ∈ S, i ≤ j} π_i`. -/
theorem subsetReward_eq_sum_le (S : Finset (Fin n)) :
    subsetReward inst S =
      ∑ j ∈ S, inst.reward j * ∏ i ∈ S.filter (· ≤ j), inst.prob i := by
  rw [subsetReward_eq_sum_lt]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hfilt : S.filter (· ≤ j) = insert j (S.filter (· < j)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hle⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hlt⟩
    · rintro (rfl | ⟨hx, hlt⟩)
      · exact ⟨hj, le_rfl⟩
      · exact ⟨hx, hlt.le⟩
  rw [hfilt, Finset.prod_insert (by simp [Finset.mem_filter])]
  ring

/-- Key telescoping upper bound on suffix expected reward: if `inst` is `Z`-ordered and every job
in `S` follows `j`, then `(1 - π_j) * R(S) ≤ π_j * r_j * (1 - ρ(S))`. -/
theorem one_sub_prob_mul_subsetReward_le (hz : inst.IsZOrdered) {j : Fin n} {S : Finset (Fin n)}
    (hS : ∀ s ∈ S, j < s) :
    (1 - inst.prob j) * subsetReward inst S ≤
      inst.prob j * inst.reward j * (1 - subsetProd inst S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · let m := S.min' hne
      have hm : m ∈ S := S.min'_mem hne
      let S' := S.erase m
      have hlt : ∀ s ∈ S', m < s := fun s hs =>
        lt_of_le_of_ne (S.min'_le s (Finset.mem_of_mem_erase hs)) (Finset.ne_of_mem_erase hs).symm
      have hS' : ∀ s ∈ S', j < s := fun s hs => hS s (Finset.mem_of_mem_erase hs)
      have hjm : j ≤ m := (hS m hm).le
      have hS_eq : S = insert m S' := (Finset.insert_erase hm).symm
      have hih := ih S' (Finset.erase_ssubset hm) hS'
      have hz_jm := hz hjm
      have hpm : 0 ≤ inst.prob m := inst.prob_nonneg m
      rw [hS_eq, subsetReward_insert_lt inst hlt, subsetProd_insert inst (Finset.notMem_erase m S)]
      nlinarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- **Monotonicity of expected reward**: adding jobs never decreases `R(S)` under `Z`-ordering. -/
theorem subsetReward_mono (hz : inst.IsZOrdered) : Monotone (subsetReward inst) := by
  intro A B hAB
  have hdiff : ∀ (T : Finset (Fin n)), subsetReward inst A ≤ subsetReward inst (A ∪ T) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      rw [Finset.union_insert]
      by_cases hmem : j ∈ A ∪ T
      · rwa [Finset.insert_eq_of_mem hmem]
      · have hmg := subsetReward_marginalGain inst hmem
        have hbd := one_sub_prob_mul_subsetReward_le inst hz (j := j)
          (S := (A ∪ T).filter (j < ·)) (fun s hs => (Finset.mem_filter.mp hs).2)
        have hprod1 : 0 ≤ subsetProd inst ((A ∪ T).filter (j < ·)) :=
          subsetProd_nonneg inst _
        have hprod2 : 0 ≤ subsetProd inst ((A ∪ T).filter (· < j)) :=
          subsetProd_nonneg inst _
        have hwr : 0 ≤ inst.prob j * inst.reward j := inst.prob_mul_reward_nonneg j
        have hpos : 0 ≤ marginalGain (subsetReward inst) (A ∪ T) j := by
          rw [hmg]
          exact mul_nonneg hprod2 (by nlinarith)
        rw [marginalGain] at hpos
        linarith
  simpa only [Finset.union_eq_right.mpr hAB] using hdiff B

/-- **Submodularity of expected reward** (Chade & Smith 2006): `R(S)` is submodular on `Finset
(Fin n)` in the sense of `Cslib.Algorithms.Lean.Submodular.IsSubmodular`. -/
theorem subsetReward_isSubmodular (hz : inst.IsZOrdered) :
    IsSubmodular (subsetReward inst) := by
  rw [isSubmodular_iff_marginalGain_le]
  intro A B j hAB hjB
  have hjA : j ∉ A := fun h => hjB (hAB h)
  rw [subsetReward_marginalGain inst hjB, subsetReward_marginalGain inst hjA]
  have hlt_sub : A.filter (· < j) ⊆ B.filter (· < j) := Finset.filter_subset_filter _ hAB
  have hgt_sub : A.filter (j < ·) ⊆ B.filter (j < ·) := Finset.filter_subset_filter _ hAB
  have hprod_le : subsetProd inst (B.filter (· < j)) ≤ subsetProd inst (A.filter (· < j)) :=
    subsetProd_anti inst hlt_sub
  have hrew_le : subsetReward inst (A.filter (j < ·)) ≤ subsetReward inst (B.filter (j < ·)) :=
    subsetReward_mono inst hz hgt_sub
  have hbdB := one_sub_prob_mul_subsetReward_le inst hz (j := j)
    (S := B.filter (j < ·)) (fun s hs => (Finset.mem_filter.mp hs).2)
  have hB_nonneg :
      0 ≤ inst.prob j * inst.reward j -
        (1 - inst.prob j) * subsetReward inst (B.filter (j < ·)) := by
    have := inst.prob_mul_reward_nonneg j
    have := subsetProd_nonneg inst (B.filter (j < ·))
    nlinarith
  have hterm_le :
      inst.prob j * inst.reward j -
          (1 - inst.prob j) * subsetReward inst (B.filter (j < ·)) ≤
        inst.prob j * inst.reward j -
          (1 - inst.prob j) * subsetReward inst (A.filter (j < ·)) := by
    have := inst.one_sub_prob_nonneg j
    nlinarith
  exact mul_le_mul hprod_le hterm_le hB_nonneg (subsetProd_nonneg inst _)

/-- **Submodularity of expected net profit** `z(S) = R(S) - c(S)`. -/
theorem subsetNetProfit_isSubmodular (hz : inst.IsZOrdered) :
    IsSubmodular (subsetNetProfit inst) := by
  have hneg : IsSubmodular (modularSum (fun j => -inst.cost j)) :=
    isSubmodular_modularSum _
  have heq : subsetNetProfit inst =
      fun S => subsetReward inst S + modularSum (fun j => -inst.cost j) S := by
    ext S
    simp [subsetNetProfit, subsetCost, modularSum, sub_eq_add_neg]
  rw [heq]
  exact (subsetReward_isSubmodular inst hz).add hneg

end Subset

/-! ## Algorithm 1 (`alg:ga`): Greedy Algorithm for UJSSP and SSP -/

section Greedy

variable {n : ℕ}

/-- A single greedy improvement step for an arbitrary set objective `z : Finset (Fin n) → ℝ`:
`k ∉ S` strictly improves `z` and maximizes `z (insert j S)` over all `j ∉ S`. -/
def IsGreedyStep (z : Finset (Fin n) → ℝ) (S : Finset (Fin n)) (k : Fin n) : Prop :=
  k ∉ S ∧ z S < z (insert k S) ∧ ∀ j ∉ S, z (insert j S) ≤ z (insert k S)

/-- Stopping condition of Algorithm 1 (`alg:ga`): no unselected job strictly improves `z`. -/
def IsGreedyTerminal (z : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ j ∉ S, z (insert j S) ≤ z S

/-- A finite trace `S₀, S₁, …, S_m` produced by Algorithm 1 (`alg:ga`) under any tie-breaking
choice: `S₀ = ∅`, each consecutive pair performs a greedy step, and `S_m` is terminal. -/
inductive IsGreedyReachable (z : Finset (Fin n) → ℝ) : Finset (Fin n) → Prop
  | empty : IsGreedyReachable z ∅
  | step {S : Finset (Fin n)} {k : Fin n} :
      IsGreedyReachable z S → IsGreedyStep z S k → IsGreedyReachable z (insert k S)

/-- A subset `S` is a valid output of Algorithm 1 (`alg:ga`) under some tie-breaking rule. -/
def IsGreedyOutput (z : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : Prop :=
  IsGreedyReachable z S ∧ IsGreedyTerminal z S

/-- Characterization of `IsGreedyStep`. -/
theorem isGreedyStep_iff {z : Finset (Fin n) → ℝ} {S : Finset (Fin n)} {k : Fin n} :
    IsGreedyStep z S k ↔
      k ∉ S ∧ z S < z (insert k S) ∧ ∀ j ∉ S, z (insert j S) ≤ z (insert k S) := by
  simp [IsGreedyStep]

/-- Characterization of `IsGreedyTerminal`. -/
theorem isGreedyTerminal_iff {z : Finset (Fin n) → ℝ} {S : Finset (Fin n)} :
    IsGreedyTerminal z S ↔ ∀ j ∉ S, z (insert j S) ≤ z S := by
  simp [IsGreedyTerminal]

/-- Characterization of `IsGreedyOutput`. -/
theorem isGreedyOutput_iff {z : Finset (Fin n) → ℝ} {S : Finset (Fin n)} :
    IsGreedyOutput z S ↔ IsGreedyReachable z S ∧ IsGreedyTerminal z S := by
  simp [IsGreedyOutput]

/-- Helper fold step for selecting a greedy candidate maximizing `z (insert j S)`. -/
private noncomputable def greedyStepOp (z : Finset (Fin n) → ℝ) (S : Finset (Fin n))
    (best : Option (Fin n)) (j : Fin n) : Option (Fin n) :=
  match best with
  | none => if z S < z (insert j S) then some j else none
  | some b => if z (insert b S) < z (insert j S) then some j else some b

/-- Canonical deterministic argmax over unselected elements, breaking ties by smallest index. -/
noncomputable def greedyBestCandidate (z : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    Option (Fin n) :=
  ((Finset.univ \ S).sort (· ≤ ·)).foldl (greedyStepOp z S) none

private theorem greedyStepOp_foldl_some_ne_none {z : Finset (Fin n) → ℝ} {S : Finset (Fin n)}
    (b : Fin n) (t : List (Fin n)) :
    t.foldl (greedyStepOp z S) (some b) ≠ none := by
  induction t generalizing b with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, greedyStepOp]
    split_ifs
    · exact ih x
    · exact ih b

private theorem greedyBestCandidate_foldl_none {z : Finset (Fin n) → ℝ} {S : Finset (Fin n)}
    {l : List (Fin n)} (h : l.foldl (greedyStepOp z S) none = none) :
    ∀ j ∈ l, z (insert j S) ≤ z S := by
  induction l with
  | nil => intro j hj; cases hj
  | cons a l ih =>
    simp only [List.foldl_cons, greedyStepOp] at h
    by_cases ha : z S < z (insert a S)
    · simp only [ha, ↓reduceIte] at h
      exact absurd h (greedyStepOp_foldl_some_ne_none a l)
    · simp only [ha, ↓reduceIte] at h
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hjl
      · exact not_lt.mp ha
      · exact ih h j hjl

private theorem greedyBestCandidate_foldl_some {z : Finset (Fin n) → ℝ} {S : Finset (Fin n)}
    {l : List (Fin n)} {k : Fin n} :
    ∀ {init : Option (Fin n)},
      (∀ b, init = some b → b ∉ S ∧ z S < z (insert b S)) →
      l.foldl (greedyStepOp z S) init = some k →
      (∀ j ∈ l, j ∉ S) →
      k ∉ S ∧ z S < z (insert k S) ∧
        (∀ b, init = some b → z (insert b S) ≤ z (insert k S)) ∧
        (∀ j ∈ l, z (insert j S) ≤ z (insert k S)) := by
  induction l with
  | nil =>
    intro init hinit heq _
    simp only [List.foldl_nil] at heq
    obtain ⟨hkS, hklt⟩ := hinit k heq
    refine ⟨hkS, hklt, fun b hb => ?_, fun j hj => by cases hj⟩
    rw [heq] at hb
    cases hb
    exact le_rfl
  | cons a l ih =>
    intro init hinit heq hl
    simp only [List.foldl_cons] at heq
    have haS : a ∉ S := hl a (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j ∉ S := fun j hj => hl j (List.mem_cons_of_mem a hj)
    cases init with
    | none =>
      simp only [greedyStepOp] at heq
      by_cases ha : z S < z (insert a S)
      · simp only [ha, ↓reduceIte] at heq
        obtain ⟨hkS, hklt, hka, hkl⟩ :=
          ih (init := some a) (fun b hb => by cases hb; exact ⟨haS, ha⟩) heq hl'
        refine ⟨hkS, hklt, (fun _ hb => by cases hb), fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hjl
        · exact hka j rfl
        · exact hkl j hjl
      · simp only [ha, ↓reduceIte] at heq
        obtain ⟨hkS, hklt, _, hkl⟩ :=
          ih (init := none) (fun _ hb => by cases hb) heq hl'
        refine ⟨hkS, hklt, (fun _ hb => by cases hb), fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hjl
        · exact (not_lt.mp ha).trans hklt.le
        · exact hkl j hjl
    | some b =>
      simp only [greedyStepOp] at heq
      obtain ⟨hbS, hblt⟩ := hinit b rfl
      by_cases hab : z (insert b S) < z (insert a S)
      · simp only [hab, ↓reduceIte] at heq
        obtain ⟨hkS, hklt, hka, hkl⟩ :=
          ih (init := some a) (fun c hc => by cases hc; exact ⟨haS, hblt.trans hab⟩) heq hl'
        refine ⟨hkS, hklt, fun c hc => ?_, fun j hj => ?_⟩
        · cases hc
          exact hab.le.trans (hka a rfl)
        · rcases List.mem_cons.mp hj with rfl | hjl
          · exact hka j rfl
          · exact hkl j hjl
      · simp only [hab, ↓reduceIte] at heq
        obtain ⟨hkS, hklt, hkb, hkl⟩ :=
          ih (init := some b) (fun c hc => by cases hc; exact ⟨hbS, hblt⟩) heq hl'
        refine ⟨hkS, hklt, fun c hc => ?_, fun j hj => ?_⟩
        · cases hc
          exact hkb b rfl
        · rcases List.mem_cons.mp hj with rfl | hjl
          · exact (not_lt.mp hab).trans (hkb b rfl)
          · exact hkl j hjl

theorem greedyBestCandidate_eq_none_iff {z : Finset (Fin n) → ℝ} {S : Finset (Fin n)} :
    greedyBestCandidate z S = none → IsGreedyTerminal z S := by
  intro h j hj
  rw [greedyBestCandidate] at h
  apply greedyBestCandidate_foldl_none h
  rw [Finset.mem_sort (· ≤ ·)]
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩

theorem greedyBestCandidate_eq_some {z : Finset (Fin n) → ℝ} {S : Finset (Fin n)} {k : Fin n}
    (h : greedyBestCandidate z S = some k) : IsGreedyStep z S k := by
  rw [greedyBestCandidate] at h
  have hl : ∀ j ∈ (Finset.univ \ S).sort (· ≤ ·), j ∉ S := fun j hj =>
    (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp hj)).2
  obtain ⟨hkS, hklt, _, hmax⟩ :=
    greedyBestCandidate_foldl_some (init := none) (fun _ hb => by cases hb) h hl
  refine ⟨hkS, hklt, fun j hj => hmax j ?_⟩
  rw [Finset.mem_sort (· ≤ ·)]
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩

/-- Bounded fuel loop realizing Algorithm 1 (`alg:ga`). -/
noncomputable def greedyLoop (z : Finset (Fin n) → ℝ) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | fuel + 1, S =>
    match greedyBestCandidate z S with
    | none => S
    | some k => greedyLoop z fuel (insert k S)

/-- Deterministic realization of Algorithm 1 (`alg:ga`) starting from `S₀ = ∅`. -/
noncomputable def greedyAlgorithm (z : Finset (Fin n) → ℝ) : Finset (Fin n) :=
  greedyLoop z n ∅

private theorem greedyLoop_isGreedyOutput (z : Finset (Fin n) → ℝ) :
    ∀ fuel (S : Finset (Fin n)),
      n - S.card ≤ fuel → IsGreedyReachable z S → IsGreedyOutput z (greedyLoop z fuel S) := by
  intro fuel
  induction fuel with
  | zero =>
    intro S hle hreach
    have hcard : S.card = n := le_antisymm (S.card_le_univ.trans_eq (Fintype.card_fin n)) (by omega)
    have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    refine ⟨hreach, fun j hj => absurd (hS ▸ Finset.mem_univ j) hj⟩
  | succ fuel ih =>
    intro S hle hreach
    simp only [greedyLoop]
    cases hcand : greedyBestCandidate z S with
    | none => exact ⟨hreach, greedyBestCandidate_eq_none_iff hcand⟩
    | some k =>
      have hstep := greedyBestCandidate_eq_some hcand
      have hcard' : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem hstep.1
      have hle' : n - (insert k S).card ≤ fuel := by omega
      exact ih (insert k S) hle' (IsGreedyReachable.step hreach hstep)

/-- The canonical deterministic greedy algorithm always produces a valid `IsGreedyOutput`. -/
theorem greedyAlgorithm_isGreedyOutput (z : Finset (Fin n) → ℝ) :
    IsGreedyOutput z (greedyAlgorithm z) :=
  greedyLoop_isGreedyOutput z n ∅ (by simp) IsGreedyReachable.empty

end Greedy

end Papers.arxiv_2511_17105
