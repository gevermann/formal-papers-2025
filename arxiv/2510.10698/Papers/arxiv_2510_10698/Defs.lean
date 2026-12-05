module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin,
   "Improved Weighted Maximin Share Guarantees for Indivisible Chores", arXiv:2510.10698,
   https://arxiv.org/abs/2510.10698. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Asymmetric Indivisible Chore Division (`arXiv:2510.10698`)

This module defines the weighted chore division model from Section 3 (Preliminaries) and Section 5
(Definition `def:best`) of Masoud Seddighin and Saeed Seddighin, *Improved Weighted Maximin Share
Guarantees for Indivisible Chores* (`arXiv:2510.10698`), building directly on the upstream
indivisible-item carriers `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` and
`Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation`.

## Main definitions

* `Papers.arxiv_2510_10698.Entitlements`: positive agent entitlements `w : Fin n → ℝ` summing
  to `1`, together with `uniform`, `relabel`, `maxVal`, `minVal`, `IsSorted`, and `IsDivisible`.
* `Papers.arxiv_2510_10698.mms`: unweighted maximin share value `MMS_i` (Equation `eq:1`).
* `Papers.arxiv_2510_10698.wmms`: weighted maximin share value `WMMS_i` (Equation `eq:2`).
* `Papers.arxiv_2510_10698.IsAlphaWMMS`: predicate for a complete `α`-`WMMS` chore assignment.
* `Papers.arxiv_2510_10698.IsSortedChores`: identical-ordering (sorted chores) predicate.
* `Papers.arxiv_2510_10698.bestApprox`: optimal approximation factor `ℱ(w)` (Definition
  `def:best`), proved to equal `1` for `n = 1` and for equal entitlements when `n = 2`.
* Additive bundle-cost helpers `bundleVal_union_of_disjoint`, `bundleVal_biUnion`, and
  `bundleVal_mono` for `AdditiveValuation`.
-/

public section

namespace Papers.arxiv_2510_10698

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Entitlement vectors -/

/-- A vector of strictly positive agent entitlements summing to `1`. -/
@[ext]
structure Entitlements (n : ℕ) where
  /-- Entitlement `w_i` of agent `i`. -/
  val : Fin n → ℝ
  /-- Every agent has strictly positive entitlement (`0 < w_i`). -/
  pos : ∀ i : Fin n, 0 < val i
  /-- Entitlements sum to `1`. -/
  sum_eq_one : ∑ i : Fin n, val i = 1

namespace Entitlements

variable {n : ℕ}

/-- Every entitlement vector has at least one agent (`0 < n`). -/
theorem n_pos (w : Entitlements n) : 0 < n := by
  by_contra h
  have hn : n = 0 := Nat.eq_zero_of_not_pos h
  subst hn
  have := w.sum_eq_one
  simp at this

/-- Every entitlement is nonnegative. -/
theorem nonneg (w : Entitlements n) (i : Fin n) : 0 ≤ w.val i :=
  (w.pos i).le

/-- Every entitlement is nonzero. -/
theorem ne_zero (w : Entitlements n) (i : Fin n) : w.val i ≠ 0 :=
  (w.pos i).ne'

/-- Every entitlement is at most `1`. -/
theorem val_le_one (w : Entitlements n) (i : Fin n) : w.val i ≤ 1 := by
  calc
    w.val i ≤ ∑ j : Fin n, w.val j :=
      Finset.single_le_sum (fun j _ ↦ w.nonneg j) (Finset.mem_univ i)
    _ = 1 := w.sum_eq_one

/-- `Finset.univ : Finset (Fin n)` is nonempty whenever an entitlement vector exists. -/
theorem univ_nonempty (w : Entitlements n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, w.n_pos⟩, Finset.mem_univ _⟩

/-- Uniform entitlements `w_i = 1 / n` for `n > 0`. -/
noncomputable def uniform (n : ℕ) (hn : 0 < n) : Entitlements n where
  val _ := (1 : ℝ) / n
  pos _ := div_pos one_pos (Nat.cast_pos.2 hn)
  sum_eq_one := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp [Finset.sum_const, nsmul_eq_mul, hn']

@[simp] theorem uniform_val (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (uniform n hn).val i = 1 / n := by rfl

/-- Permute an entitlement vector by an agent permutation `σ`. -/
def relabel (w : Entitlements n) (σ : Equiv.Perm (Fin n)) : Entitlements n where
  val i := w.val (σ i)
  pos i := w.pos (σ i)
  sum_eq_one := by
    rw [Equiv.sum_comp σ w.val, w.sum_eq_one]

@[simp] theorem relabel_val (w : Entitlements n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (w.relabel σ).val i = w.val (σ i) := by rfl

/-- Entitlements are nondecreasing: `w_0 ≤ w_1 ≤ … ≤ w_{n-1}`. -/
def IsSorted (w : Entitlements n) : Prop :=
  Monotone w.val

theorem isSorted_iff {w : Entitlements n} : w.IsSorted ↔ Monotone w.val := Iff.rfl

/-- An entitlement vector is entitlement-divisible when `max (w_i / w_j) (w_j / w_i)` is an integer
for every pair of agents `i, j`. -/
def IsDivisible (w : Entitlements n) : Prop :=
  ∀ i j : Fin n, ∃ k : ℕ, max (w.val i / w.val j) (w.val j / w.val i) = (k : ℝ)

theorem isDivisible_iff {w : Entitlements n} :
    w.IsDivisible ↔
      ∀ i j : Fin n, ∃ k : ℕ, max (w.val i / w.val j) (w.val j / w.val i) = (k : ℝ) :=
  Iff.rfl

/-- If `w` is sorted and divisible, then for `i ≤ j` the ratio `w_j / w_i` is a positive natural
number. -/
theorem exists_nat_ratio_of_sorted_divisible {w : Entitlements n} (hsort : w.IsSorted)
    (hdiv : w.IsDivisible) {i j : Fin n} (hij : i ≤ j) :
    ∃ k : ℕ, 0 < k ∧ w.val j / w.val i = (k : ℝ) := by
  obtain ⟨k, hk⟩ := hdiv j i
  have hle : w.val i ≤ w.val j := hsort hij
  have h1 : 1 ≤ w.val j / w.val i := (one_le_div (w.pos i)).2 hle
  have h2 : w.val i / w.val j ≤ 1 := (div_le_one (w.pos j)).2 hle
  have hmax : max (w.val j / w.val i) (w.val i / w.val j) = w.val j / w.val i :=
    max_eq_left (h2.trans h1)
  rw [hmax] at hk
  refine ⟨k, ?_, hk⟩
  by_contra hk0
  have : k = 0 := Nat.eq_zero_of_not_pos hk0
  subst this
  have hpos : 0 < w.val j / w.val i := div_pos (w.pos j) (w.pos i)
  linarith

/-- Maximum entitlement `max_i w_i`. -/
noncomputable def maxVal (w : Entitlements n) : ℝ :=
  Finset.univ.sup' w.univ_nonempty w.val

/-- Minimum entitlement `min_i w_i`. -/
noncomputable def minVal (w : Entitlements n) : ℝ :=
  Finset.univ.inf' w.univ_nonempty w.val

theorem le_maxVal (w : Entitlements n) (i : Fin n) : w.val i ≤ w.maxVal :=
  Finset.le_sup' w.val (Finset.mem_univ i)

theorem exists_val_eq_maxVal (w : Entitlements n) : ∃ i : Fin n, w.val i = w.maxVal := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' w.univ_nonempty w.val
  exact ⟨i, hi.symm⟩

theorem minVal_le (w : Entitlements n) (i : Fin n) : w.minVal ≤ w.val i :=
  Finset.inf'_le w.val (Finset.mem_univ i)

theorem exists_val_eq_minVal (w : Entitlements n) : ∃ i : Fin n, w.val i = w.minVal := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' w.univ_nonempty w.val
  exact ⟨i, hi.symm⟩

theorem minVal_pos (w : Entitlements n) : 0 < w.minVal := by
  obtain ⟨i, hi⟩ := w.exists_val_eq_minVal
  exact hi ▸ w.pos i

theorem maxVal_pos (w : Entitlements n) : 0 < w.maxVal := by
  obtain ⟨i, hi⟩ := w.exists_val_eq_maxVal
  exact hi ▸ w.pos i

theorem minVal_le_maxVal (w : Entitlements n) : w.minVal ≤ w.maxVal := by
  obtain ⟨i, _⟩ := w.univ_nonempty
  exact (w.minVal_le i).trans (w.le_maxVal i)

theorem maxVal_eq_last_of_sorted {w : Entitlements n} (hsort : w.IsSorted) :
    w.maxVal = w.val ⟨n - 1, Nat.sub_lt w.n_pos Nat.one_pos⟩ := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := w.exists_val_eq_maxVal
    rw [← hi]
    exact hsort (Nat.le_sub_one_of_lt i.isLt)
  · exact w.le_maxVal _

theorem minVal_eq_zero_of_sorted {w : Entitlements n} (hsort : w.IsSorted) :
    w.minVal = w.val ⟨0, w.n_pos⟩ := by
  apply le_antisymm
  · exact w.minVal_le _
  · obtain ⟨i, hi⟩ := w.exists_val_eq_minVal
    rw [← hi]
    exact hsort (Nat.zero_le i.val)

end Entitlements

/-! ### Complete allocation helpers -/

/-- When `0 < n`, the finset of complete allocations `BundleAllocation.completeAllocations n m` is
nonempty. -/
theorem completeAllocations_nonempty {n m : ℕ} (hn : 0 < n) :
    (BundleAllocation.completeAllocations n m).Nonempty := by
  refine ⟨BundleAllocation.ofAssignment (fun _ ↦ ⟨0, hn⟩), ?_⟩
  exact BundleAllocation.mem_completeAllocations_iff.2 (BundleAllocation.isComplete_ofAssignment _)

/-- Push a bundle allocation forward along a permutation of chores `π`. -/
def permuteChoresAlloc {n m : ℕ} (A : BundleAllocation n m) (π : Equiv.Perm (Fin m)) :
    BundleAllocation n m where
  bundle i := (A.bundle i).image π
  pairwiseDisjoint i j hij := by
    refine Finset.disjoint_left.2 fun g hgi hgj ↦ ?_
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.1 hgi
    obtain ⟨g₂, hg₂, heq⟩ := Finset.mem_image.1 hgj
    have h12 : g₂ = g₁ := π.injective heq
    rw [h12] at hg₂
    exact Finset.disjoint_left.1 (A.pairwiseDisjoint hij) hg₁ hg₂

@[simp] theorem permuteChoresAlloc_bundle {n m : ℕ} (A : BundleAllocation n m)
    (π : Equiv.Perm (Fin m)) (i : Fin n) :
    (permuteChoresAlloc A π).bundle i = (A.bundle i).image π := by rfl

theorem mem_permuteChoresAlloc_bundle {n m : ℕ} (A : BundleAllocation n m)
    (π : Equiv.Perm (Fin m)) (i : Fin n) (g : Fin m) :
    g ∈ (permuteChoresAlloc A π).bundle i ↔ π.symm g ∈ A.bundle i := by
  simp only [permuteChoresAlloc, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hx
    exact ⟨π.symm g, hx, by simp⟩

theorem isComplete_permuteChoresAlloc {n m : ℕ} {A : BundleAllocation n m}
    (π : Equiv.Perm (Fin m)) (hA : A.IsComplete) :
    (permuteChoresAlloc A π).IsComplete := fun g ↦ by
  obtain ⟨i, hi⟩ := hA (π.symm g)
  exact ⟨i, (mem_permuteChoresAlloc_bundle A π i g).2 hi⟩

/-- For any complete allocation, the sum of an agent's bundle costs equals the total cost of all
chores. -/
theorem sum_bundleVal_eq_univ {n m : ℕ} (V : AdditiveValuation n m ℝ)
    {A : BundleAllocation n m} (hA : A.IsComplete) (i : Fin n) :
    ∑ j : Fin n, V.bundleVal i (A.bundle j) = V.bundleVal i Finset.univ := by
  simp only [AdditiveValuation.bundleVal]
  rw [← Finset.sum_biUnion (fun x _ y _ hxy ↦ A.pairwiseDisjoint hxy)]
  have hall : Finset.univ.biUnion A.bundle = Finset.univ := by
    simpa [BundleAllocation.allocatedGoods] using
      BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hA
  rw [hall]

/-- For disjoint bundles `S` and `T`, additive bundle cost splits as a sum. -/
theorem bundleVal_union_of_disjoint {n m : ℕ} (V : AdditiveValuation n m ℝ) (i : Fin n)
    {S T : Finset (Fin m)} (hdisj : Disjoint S T) :
    V.bundleVal i (S ∪ T) = V.bundleVal i S + V.bundleVal i T :=
  Finset.sum_union hdisj

/-- Additive bundle cost over a pairwise disjoint indexed union of subsets. -/
theorem bundleVal_biUnion {n m : ℕ} {ι : Type*} (V : AdditiveValuation n m ℝ) (i : Fin n)
    (s : Finset ι) (f : ι → Finset (Fin m))
    (hdisj : Set.PairwiseDisjoint (s : Set ι) f) :
    V.bundleVal i (s.biUnion f) = ∑ x ∈ s, V.bundleVal i (f x) :=
  Finset.sum_biUnion hdisj

/-- Monotonicity of additive bundle cost with respect to subset inclusion. -/
theorem bundleVal_mono {n m : ℕ} (V : AdditiveValuation n m ℝ) (i : Fin n)
    {S T : Finset (Fin m)} (hST : S ⊆ T) :
    V.bundleVal i S ≤ V.bundleVal i T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun g _ _ ↦ V.weight_nonneg i g

/-- Bundle cost of a complement `T \ S` when `S ⊆ T`. -/
theorem bundleVal_sdiff {n m : ℕ} (V : AdditiveValuation n m ℝ) (i : Fin n)
    {S T : Finset (Fin m)} (hST : S ⊆ T) :
    V.bundleVal i (T \ S) = V.bundleVal i T - V.bundleVal i S := by
  have h := bundleVal_union_of_disjoint V i (Finset.sdiff_disjoint (s := S) (t := T))
  rw [Finset.sdiff_union_of_subset hST] at h
  linarith

/-- Bundle cost of a subset is at most its cardinality times a uniform upper bound on items. -/
theorem bundleVal_le_card_mul {n m : ℕ} (V : AdditiveValuation n m ℝ) (i : Fin n)
    (S : Finset (Fin m)) {c : ℝ} (hc : ∀ g ∈ S, V.weight i g ≤ c) :
    V.bundleVal i S ≤ (S.card : ℝ) * c := by
  calc
    V.bundleVal i S = ∑ g ∈ S, V.weight i g := rfl
    _ ≤ ∑ _g ∈ S, c := Finset.sum_le_sum hc
    _ = (S.card : ℝ) * c := by simp

/-- Bundle cost of a subset is at least its cardinality times a uniform lower bound on items. -/
theorem card_mul_le_bundleVal {n m : ℕ} (V : AdditiveValuation n m ℝ) (i : Fin n)
    (S : Finset (Fin m)) {c : ℝ} (hc : ∀ g ∈ S, c ≤ V.weight i g) :
    (S.card : ℝ) * c ≤ V.bundleVal i S := by
  calc
    (S.card : ℝ) * c = ∑ _g ∈ S, c := by simp
    _ ≤ ∑ g ∈ S, V.weight i g := Finset.sum_le_sum hc
    _ = V.bundleVal i S := rfl

/-! ### Maximin Share (`MMS`) and Weighted Maximin Share (`WMMS`) -/

/-- The maximum bundle cost of allocation `A` to agent `i`: `max_j V_i(A_j)`. -/
noncomputable def maxBundleCost {n m : ℕ} (hn : 0 < n) (V : AdditiveValuation n m ℝ)
    (i : Fin n) (A : BundleAllocation n m) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ V.bundleVal i (A.bundle j))

/-- The unweighted maximin share value `MMS_i` of agent `i` (Equation `eq:1`):
`MMS_i = min_{A ∈ Π(M)} max_{j ∈ N} V_i(A_j)`. -/
noncomputable def mms {n m : ℕ} (hn : 0 < n) (V : AdditiveValuation n m ℝ) (i : Fin n) : ℝ :=
  (BundleAllocation.completeAllocations n m).inf' (completeAllocations_nonempty hn)
    (fun A ↦ maxBundleCost hn V i A)

/-- The weighted maximum bundle cost of allocation `A` to agent `i`:
`max_j V_i(A_j) * (w_i / w_j)`. -/
noncomputable def maxWeightedBundleCost {n m : ℕ} (w : Entitlements n)
    (V : AdditiveValuation n m ℝ) (i : Fin n) (A : BundleAllocation n m) : ℝ :=
  Finset.univ.sup' w.univ_nonempty (fun j ↦ V.bundleVal i (A.bundle j) * (w.val i / w.val j))

/-- The weighted maximin share value `WMMS_i` of agent `i` (Equation `eq:2`):
`WMMS_i = min_{A ∈ Π(M)} max_{j ∈ N} V_i(A_j) * (w_i / w_j)`. -/
noncomputable def wmms {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ)
    (i : Fin n) : ℝ :=
  (BundleAllocation.completeAllocations n m).inf' (completeAllocations_nonempty w.n_pos)
    (fun A ↦ maxWeightedBundleCost w V i A)

/-- An allocation `A` is an `α`-`WMMS` assignment if it is complete and every agent `i` receives a
bundle of cost at most `α * WMMS_i`. -/
def IsAlphaWMMS {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ) (α : ℝ)
    (A : BundleAllocation n m) : Prop :=
  A.IsComplete ∧ ∀ i : Fin n, V.bundleVal i (A.bundle i) ≤ α * wmms w V i

theorem isAlphaWMMS_iff {n m : ℕ} {w : Entitlements n} {V : AdditiveValuation n m ℝ} {α : ℝ}
    {A : BundleAllocation n m} :
    IsAlphaWMMS w V α A ↔
      A.IsComplete ∧ ∀ i : Fin n, V.bundleVal i (A.bundle i) ≤ α * wmms w V i :=
  Iff.rfl

theorem IsAlphaWMMS.isComplete {n m : ℕ} {w : Entitlements n} {V : AdditiveValuation n m ℝ}
    {α : ℝ} {A : BundleAllocation n m} (h : IsAlphaWMMS w V α A) : A.IsComplete :=
  h.1

theorem IsAlphaWMMS.cost_le {n m : ℕ} {w : Entitlements n} {V : AdditiveValuation n m ℝ}
    {α : ℝ} {A : BundleAllocation n m} (h : IsAlphaWMMS w V α A) (i : Fin n) :
    V.bundleVal i (A.bundle i) ≤ α * wmms w V i :=
  h.2 i

/-- The sorted chores (identical-orderings) setting: `V_i({b_0}) ≤ V_i({b_1}) ≤ … ≤ V_i({b_{m-1}})`
for every agent `i`. -/
def IsSortedChores {n m : ℕ} (V : AdditiveValuation n m ℝ) : Prop :=
  ∀ i : Fin n, Monotone (V.weight i)

theorem isSortedChores_iff {n m : ℕ} {V : AdditiveValuation n m ℝ} :
    IsSortedChores V ↔ ∀ i : Fin n, Monotone (V.weight i) :=
  Iff.rfl

/-! ### Semantic API for `mms` and `wmms` -/

theorem maxBundleCost_nonneg {n m : ℕ} (hn : 0 < n) (V : AdditiveValuation n m ℝ)
    (i : Fin n) (A : BundleAllocation n m) : 0 ≤ maxBundleCost hn V i A :=
  (V.bundleVal_nonneg i (A.bundle ⟨0, hn⟩)).trans
    (Finset.le_sup' (fun j ↦ V.bundleVal i (A.bundle j)) (Finset.mem_univ ⟨0, hn⟩))

theorem bundleVal_le_maxBundleCost {n m : ℕ} (hn : 0 < n) (V : AdditiveValuation n m ℝ)
    (i : Fin n) (A : BundleAllocation n m) (j : Fin n) :
    V.bundleVal i (A.bundle j) ≤ maxBundleCost hn V i A :=
  Finset.le_sup' (fun j ↦ V.bundleVal i (A.bundle j)) (Finset.mem_univ j)

theorem maxBundleCost_le_iff {n m : ℕ} (hn : 0 < n) (V : AdditiveValuation n m ℝ)
    (i : Fin n) (A : BundleAllocation n m) {c : ℝ} :
    maxBundleCost hn V i A ≤ c ↔ ∀ j : Fin n, V.bundleVal i (A.bundle j) ≤ c := by
  constructor
  · intro h j
    exact (bundleVal_le_maxBundleCost hn V i A j).trans h
  · intro h
    exact Finset.sup'_le _ _ fun j _ ↦ h j

theorem mms_le_of_isComplete {n m : ℕ} (hn : 0 < n) (V : AdditiveValuation n m ℝ)
    (i : Fin n) {A : BundleAllocation n m} (hA : A.IsComplete) :
    mms hn V i ≤ maxBundleCost hn V i A :=
  Finset.inf'_le (fun B ↦ maxBundleCost hn V i B)
    (BundleAllocation.mem_completeAllocations_iff.2 hA)

theorem exists_isComplete_mms_eq {n m : ℕ} (hn : 0 < n) (V : AdditiveValuation n m ℝ)
    (i : Fin n) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧ maxBundleCost hn V i A = mms hn V i := by
  obtain ⟨A, hAmem, hAeq⟩ :=
    Finset.exists_mem_eq_inf' (completeAllocations_nonempty hn) (fun B ↦ maxBundleCost hn V i B)
  exact ⟨A, BundleAllocation.mem_completeAllocations_iff.1 hAmem, hAeq.symm⟩

theorem mms_nonneg {n m : ℕ} (hn : 0 < n) (V : AdditiveValuation n m ℝ) (i : Fin n) :
    0 ≤ mms hn V i := by
  obtain ⟨A, _, hAeq⟩ := exists_isComplete_mms_eq hn V i
  rw [← hAeq]
  exact maxBundleCost_nonneg hn V i A

theorem maxWeightedBundleCost_nonneg {n m : ℕ} (w : Entitlements n)
    (V : AdditiveValuation n m ℝ) (i : Fin n) (A : BundleAllocation n m) :
    0 ≤ maxWeightedBundleCost w V i A := by
  have h0 : 0 ≤ V.bundleVal i (A.bundle i) * (w.val i / w.val i) :=
    mul_nonneg (V.bundleVal_nonneg i _) (div_nonneg (w.nonneg i) (w.nonneg i))
  exact h0.trans (Finset.le_sup' (fun j ↦ V.bundleVal i (A.bundle j) * (w.val i / w.val j))
    (Finset.mem_univ i))

theorem weighted_bundleVal_le_maxWeightedBundleCost {n m : ℕ} (w : Entitlements n)
    (V : AdditiveValuation n m ℝ) (i : Fin n) (A : BundleAllocation n m) (j : Fin n) :
    V.bundleVal i (A.bundle j) * (w.val i / w.val j) ≤ maxWeightedBundleCost w V i A :=
  Finset.le_sup' (fun j ↦ V.bundleVal i (A.bundle j) * (w.val i / w.val j)) (Finset.mem_univ j)

theorem maxWeightedBundleCost_le_iff {n m : ℕ} (w : Entitlements n)
    (V : AdditiveValuation n m ℝ) (i : Fin n) (A : BundleAllocation n m) {c : ℝ} :
    maxWeightedBundleCost w V i A ≤ c ↔
      ∀ j : Fin n, V.bundleVal i (A.bundle j) * (w.val i / w.val j) ≤ c := by
  constructor
  · intro h j
    exact (weighted_bundleVal_le_maxWeightedBundleCost w V i A j).trans h
  · intro h
    exact Finset.sup'_le _ _ fun j _ ↦ h j

theorem wmms_le_of_isComplete {n m : ℕ} (w : Entitlements n)
    (V : AdditiveValuation n m ℝ) (i : Fin n) {A : BundleAllocation n m} (hA : A.IsComplete) :
    wmms w V i ≤ maxWeightedBundleCost w V i A :=
  Finset.inf'_le (fun B ↦ maxWeightedBundleCost w V i B)
    (BundleAllocation.mem_completeAllocations_iff.2 hA)

theorem exists_isComplete_wmms_eq {n m : ℕ} (w : Entitlements n)
    (V : AdditiveValuation n m ℝ) (i : Fin n) :
    ∃ A : BundleAllocation n m,
      A.IsComplete ∧ maxWeightedBundleCost w V i A = wmms w V i := by
  obtain ⟨A, hAmem, hAeq⟩ :=
    Finset.exists_mem_eq_inf' (completeAllocations_nonempty w.n_pos)
      (fun B ↦ maxWeightedBundleCost w V i B)
  exact ⟨A, BundleAllocation.mem_completeAllocations_iff.1 hAmem, hAeq.symm⟩

theorem exists_isComplete_bundleVal_le_wmms {n m : ℕ} (w : Entitlements n)
    (V : AdditiveValuation n m ℝ) (i : Fin n) :
    ∃ A : BundleAllocation n m, A.IsComplete ∧
      ∀ j : Fin n, V.bundleVal i (A.bundle j) ≤ wmms w V i * (w.val j / w.val i) := by
  obtain ⟨A, hA, hAeq⟩ := exists_isComplete_wmms_eq w V i
  refine ⟨A, hA, fun j ↦ ?_⟩
  have hle : V.bundleVal i (A.bundle j) * (w.val i / w.val j) ≤ wmms w V i := by
    rw [← hAeq]
    exact weighted_bundleVal_le_maxWeightedBundleCost w V i A j
  have hwi : 0 < w.val i := w.pos i
  have hwj : 0 < w.val j := w.pos j
  calc
    V.bundleVal i (A.bundle j)
        = (V.bundleVal i (A.bundle j) * (w.val i / w.val j)) * (w.val j / w.val i) := by
          field_simp
    _ ≤ wmms w V i * (w.val j / w.val i) :=
        mul_le_mul_of_nonneg_right hle (div_nonneg hwj.le hwi.le)

theorem wmms_nonneg {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ) (i : Fin n) :
    0 ≤ wmms w V i := by
  obtain ⟨A, _, hAeq⟩ := exists_isComplete_wmms_eq w V i
  rw [← hAeq]
  exact maxWeightedBundleCost_nonneg w V i A

/-- Equations `eq:1` and `eq:2` coincide for uniform entitlements `w_i = 1 / n`. -/
theorem wmms_uniform_eq_mms {n m : ℕ} (hn : 0 < n) (V : AdditiveValuation n m ℝ) (i : Fin n) :
    wmms (Entitlements.uniform n hn) V i = mms hn V i := by
  have hne : (1 / (n : ℝ)) ≠ 0 := div_ne_zero one_ne_zero (Nat.cast_ne_zero.2 hn.ne')
  have hcost : ∀ A : BundleAllocation n m,
      maxWeightedBundleCost (Entitlements.uniform n hn) V i A = maxBundleCost hn V i A := by
    intro A
    simp only [maxWeightedBundleCost, maxBundleCost]
    refine Finset.sup'_congr _ rfl fun j _ ↦ ?_
    rw [Entitlements.uniform_val, Entitlements.uniform_val, div_self hne, mul_one]
  simp only [wmms, mms]
  exact Finset.inf'_congr _ rfl fun A _ ↦ hcost A

/-- Total cost of all chores to agent `i` is bounded by `wmms w V i / w_i`. -/
theorem bundleVal_univ_le_wmms_div {n m : ℕ} (w : Entitlements n)
    (V : AdditiveValuation n m ℝ) (i : Fin n) :
    V.bundleVal i Finset.univ ≤ wmms w V i / w.val i := by
  obtain ⟨A, hA, hAb⟩ := exists_isComplete_bundleVal_le_wmms w V i
  calc
    V.bundleVal i Finset.univ = ∑ j : Fin n, V.bundleVal i (A.bundle j) :=
      (sum_bundleVal_eq_univ V hA i).symm
    _ ≤ ∑ j : Fin n, wmms w V i * (w.val j / w.val i) :=
      Finset.sum_le_sum fun j _ ↦ hAb j
    _ = (wmms w V i / w.val i) * ∑ j : Fin n, w.val j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ = wmms w V i / w.val i := by rw [w.sum_eq_one, mul_one]

/-- When `wmms w V i = w_i`, the total cost of all chores to agent `i` is at most `1`. -/
theorem bundleVal_univ_le_one_of_wmms_eq {n m : ℕ} {w : Entitlements n}
    {V : AdditiveValuation n m ℝ} {i : Fin n} (h : wmms w V i = w.val i) :
    V.bundleVal i Finset.univ ≤ 1 := by
  have hle := bundleVal_univ_le_wmms_div w V i
  rw [h, div_self (w.ne_zero i)] at hle
  exact hle

/-- Every single chore has cost at most `wmms w V i * (w.maxVal / w_i)`. -/
theorem weight_le_wmms_mul_maxVal_div {n m : ℕ} (w : Entitlements n)
    (V : AdditiveValuation n m ℝ) (i : Fin n) (g : Fin m) :
    V.weight i g ≤ wmms w V i * (w.maxVal / w.val i) := by
  obtain ⟨A, hA, hAb⟩ := exists_isComplete_bundleVal_le_wmms w V i
  obtain ⟨j, hj⟩ := hA g
  calc
    V.weight i g = V.bundleVal i {g} := (V.bundleVal_singleton i g).symm
    _ ≤ V.bundleVal i (A.bundle j) := bundleVal_mono V i (Finset.singleton_subset_iff.2 hj)
    _ ≤ wmms w V i * (w.val j / w.val i) := hAb j
    _ ≤ wmms w V i * (w.maxVal / w.val i) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (w.le_maxVal j) (w.nonneg i))
        (wmms_nonneg w V i)

/-- `wmms w V i = 0` holds iff agent `i` assigns zero cost to every chore. -/
theorem wmms_eq_zero_iff {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ)
    (i : Fin n) :
    wmms w V i = 0 ↔ ∀ g : Fin m, V.weight i g = 0 := by
  constructor
  · intro h0 g
    have hle := weight_le_wmms_mul_maxVal_div w V i g
    rw [h0, zero_mul] at hle
    exact le_antisymm hle (V.weight_nonneg i g)
  · intro hzero
    apply le_antisymm _ (wmms_nonneg w V i)
    let A0 := BundleAllocation.ofAssignment (fun _ : Fin m ↦ (⟨0, w.n_pos⟩ : Fin n))
    have hcomp : A0.IsComplete := BundleAllocation.isComplete_ofAssignment _
    refine (wmms_le_of_isComplete w V i hcomp).trans ?_
    rw [maxWeightedBundleCost_le_iff]
    intro j
    have hb : V.bundleVal i (A0.bundle j) = 0 := by
      simp [AdditiveValuation.bundleVal, hzero]
    rw [hb, zero_mul]

/-- If some agent has `wmms w V i = 0`, then a `0`-`WMMS` (hence `α`-`WMMS` for any `α ≥ 0`)
assignment exists by assigning all chores to that agent. -/
theorem exists_isAlphaWMMS_of_wmms_eq_zero {n m : ℕ} {w : Entitlements n}
    {V : AdditiveValuation n m ℝ} {α : ℝ} (hα : 0 ≤ α) {i₀ : Fin n}
    (h0 : wmms w V i₀ = 0) :
    ∃ A : BundleAllocation n m, IsAlphaWMMS w V α A := by
  refine ⟨BundleAllocation.ofAssignment (fun _ ↦ i₀),
    BundleAllocation.isComplete_ofAssignment _, fun i ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi
    have hzero := (wmms_eq_zero_iff w V i).1 h0
    have hb : V.bundleVal i ((BundleAllocation.ofAssignment (fun _ : Fin m ↦ i)).bundle i) = 0 := by
      simp [AdditiveValuation.bundleVal, hzero]
    rw [hb, h0, mul_zero]
  · have hemp : (BundleAllocation.ofAssignment (fun _ : Fin m ↦ i₀)).bundle i = ∅ := by
      ext g
      simp [Ne.symm hi]
    rw [hemp, V.bundleVal_empty]
    exact mul_nonneg hα (wmms_nonneg w V i)

/-- Scale each agent `i`'s cost function by a nonnegative scalar `c i ≥ 0`. -/
def scaleValuation {n m : ℕ} (V : AdditiveValuation n m ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) : AdditiveValuation n m ℝ where
  weight i g := c i * V.weight i g
  weight_nonneg i g := mul_nonneg (hc i) (V.weight_nonneg i g)

@[simp] theorem scaleValuation_weight {n m : ℕ} (V : AdditiveValuation n m ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (i : Fin n) (g : Fin m) :
    (scaleValuation V c hc).weight i g = c i * V.weight i g := by rfl

theorem scaleValuation_bundleVal {n m : ℕ} (V : AdditiveValuation n m ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (i : Fin n) (S : Finset (Fin m)) :
    (scaleValuation V c hc).bundleVal i S = c i * V.bundleVal i S := by
  simp [AdditiveValuation.bundleVal, scaleValuation, Finset.mul_sum]

theorem wmms_scaleValuation {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (i : Fin n) :
    wmms w (scaleValuation V c hc) i = c i * wmms w V i := by
  have hcost : ∀ A : BundleAllocation n m,
      maxWeightedBundleCost w (scaleValuation V c hc) i A =
        c i * maxWeightedBundleCost w V i A := by
    intro A
    apply le_antisymm
    · rw [maxWeightedBundleCost_le_iff]
      intro j
      rw [scaleValuation_bundleVal, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (weighted_bundleVal_le_maxWeightedBundleCost w V i A j) (hc i)
    · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' w.univ_nonempty
        (fun k ↦ V.bundleVal i (A.bundle k) * (w.val i / w.val k))
      rw [maxWeightedBundleCost, hj, ← mul_assoc, ← scaleValuation_bundleVal V c hc i (A.bundle j)]
      exact weighted_bundleVal_le_maxWeightedBundleCost w (scaleValuation V c hc) i A j
  apply le_antisymm
  · obtain ⟨A, hA, hAeq⟩ := exists_isComplete_wmms_eq w V i
    calc
      wmms w (scaleValuation V c hc) i
          ≤ maxWeightedBundleCost w (scaleValuation V c hc) i A :=
            wmms_le_of_isComplete w (scaleValuation V c hc) i hA
      _ = c i * maxWeightedBundleCost w V i A := hcost A
      _ = c i * wmms w V i := by rw [hAeq]
  · obtain ⟨A, hA, hAeq⟩ := exists_isComplete_wmms_eq w (scaleValuation V c hc) i
    rw [← hAeq, hcost A]
    exact mul_le_mul_of_nonneg_left (wmms_le_of_isComplete w V i hA) (hc i)

/-- Relabel agents in an additive valuation by `σ : Equiv.Perm (Fin n)`. -/
def relabelValuation {n m : ℕ} (V : AdditiveValuation n m ℝ) (σ : Equiv.Perm (Fin n)) :
    AdditiveValuation n m ℝ where
  weight i g := V.weight (σ i) g
  weight_nonneg i g := V.weight_nonneg (σ i) g

theorem relabelValuation_bundleVal {n m : ℕ} (V : AdditiveValuation n m ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (S : Finset (Fin m)) :
    (relabelValuation V σ).bundleVal i S = V.bundleVal (σ i) S := by rfl

theorem wmms_relabel {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    wmms (w.relabel σ) (relabelValuation V σ) i = wmms w V (σ i) := by
  have hcost : ∀ A : BundleAllocation n m,
      maxWeightedBundleCost (w.relabel σ) (relabelValuation V σ) i A =
        maxWeightedBundleCost w V (σ i) (A.relabel σ.symm) := by
    intro A
    apply le_antisymm
    · rw [maxWeightedBundleCost_le_iff]
      intro j
      have h := weighted_bundleVal_le_maxWeightedBundleCost w V (σ i) (A.relabel σ.symm) (σ j)
      simpa [relabelValuation_bundleVal] using h
    · rw [maxWeightedBundleCost_le_iff]
      intro j
      have h := weighted_bundleVal_le_maxWeightedBundleCost (w.relabel σ)
        (relabelValuation V σ) i A (σ.symm j)
      simpa [relabelValuation_bundleVal] using h
  apply le_antisymm
  · obtain ⟨A, hA, hAeq⟩ := exists_isComplete_wmms_eq w V (σ i)
    have hcomp : (A.relabel σ).IsComplete := (BundleAllocation.isComplete_relabel σ).2 hA
    have h1 := wmms_le_of_isComplete (w.relabel σ) (relabelValuation V σ) i hcomp
    rw [hcost (A.relabel σ)] at h1
    have hback : (A.relabel σ).relabel σ.symm = A := by
      ext j g
      simp
    rw [hback, hAeq] at h1
    exact h1
  · obtain ⟨A, hA, hAeq⟩ := exists_isComplete_wmms_eq (w.relabel σ) (relabelValuation V σ) i
    rw [← hAeq, hcost A]
    exact wmms_le_of_isComplete w V (σ i) ((BundleAllocation.isComplete_relabel σ.symm).2 hA)

/-- Permute each agent `i`'s chore costs independently by a permutation `π i : Equiv.Perm (Fin m)`.
-/
def permuteChoresValuation {n m : ℕ} (V : AdditiveValuation n m ℝ)
    (π : Fin n → Equiv.Perm (Fin m)) : AdditiveValuation n m ℝ where
  weight i g := V.weight i (π i g)
  weight_nonneg i g := V.weight_nonneg i (π i g)

@[simp] theorem permuteChoresValuation_weight {n m : ℕ} (V : AdditiveValuation n m ℝ)
    (π : Fin n → Equiv.Perm (Fin m)) (i : Fin n) (g : Fin m) :
    (permuteChoresValuation V π).weight i g = V.weight i (π i g) := by rfl

theorem permuteChoresValuation_bundleVal {n m : ℕ} (V : AdditiveValuation n m ℝ)
    (π : Fin n → Equiv.Perm (Fin m)) (i : Fin n) (S : Finset (Fin m)) :
    (permuteChoresValuation V π).bundleVal i S = V.bundleVal i (S.image (π i)) := by
  simp only [AdditiveValuation.bundleVal, permuteChoresValuation]
  rw [Finset.sum_image (fun x _ y _ hxy ↦ (π i).injective hxy)]

theorem wmms_permuteChoresValuation {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ)
    (π : Fin n → Equiv.Perm (Fin m)) (i : Fin n) :
    wmms w (permuteChoresValuation V π) i = wmms w V i := by
  have hcost : ∀ A : BundleAllocation n m,
      maxWeightedBundleCost w (permuteChoresValuation V π) i A =
        maxWeightedBundleCost w V i (permuteChoresAlloc A (π i)) := by
    intro A
    simp only [maxWeightedBundleCost]
    refine Finset.sup'_congr _ rfl fun j _ ↦ ?_
    rw [permuteChoresValuation_bundleVal]
    rfl
  apply le_antisymm
  · obtain ⟨A, hA, hAeq⟩ := exists_isComplete_wmms_eq w V i
    have hcomp := isComplete_permuteChoresAlloc (π i).symm hA
    have h1 := wmms_le_of_isComplete w (permuteChoresValuation V π) i hcomp
    rw [hcost] at h1
    have hback : permuteChoresAlloc (permuteChoresAlloc A (π i).symm) (π i) = A := by
      ext j g
      simp
    rw [hback, hAeq] at h1
    exact h1
  · obtain ⟨A, hA, hAeq⟩ := exists_isComplete_wmms_eq w (permuteChoresValuation V π) i
    rw [← hAeq, hcost A]
    exact wmms_le_of_isComplete w V i (isComplete_permuteChoresAlloc (π i) hA)

/-! ### Optimal approximation factor `bestApprox` (Definition `def:best`) -/

/-- Set of valid universal `α`-`WMMS` approximation ratios for a fixed entitlement vector `w`. -/
def AchievableFactors {n : ℕ} (w : Entitlements n) : Set ℝ :=
  { α : ℝ | ∀ (m : ℕ) (V : AdditiveValuation n m ℝ),
      ∃ A : BundleAllocation n m, IsAlphaWMMS w V α A }

theorem mem_achievableFactors_iff {n : ℕ} {w : Entitlements n} {α : ℝ} :
    α ∈ AchievableFactors w ↔
      ∀ (m : ℕ) (V : AdditiveValuation n m ℝ),
        ∃ A : BundleAllocation n m, IsAlphaWMMS w V α A :=
  Iff.rfl

/-- Definition `def:best`: `bestApprox w` (`ℱ(w)`) is the infimum (proved to be a minimum) of all
approximation factors `α` guaranteeing an `α`-`WMMS` assignment for every chore division instance
with entitlement vector `w`. -/
noncomputable def bestApprox {n : ℕ} (w : Entitlements n) : ℝ :=
  sInf (AchievableFactors w)

/-- Every achievable approximation factor is at least `1` (witnessed by a single chore of unit cost
to all agents). -/
theorem one_le_of_mem_achievableFactors {n : ℕ} {w : Entitlements n} {α : ℝ}
    (hα : α ∈ AchievableFactors w) : 1 ≤ α := by
  let V : AdditiveValuation n 1 ℝ :=
    { weight := fun _ _ ↦ 1
      weight_nonneg := fun _ _ ↦ zero_le_one }
  obtain ⟨A, hA, hAbound⟩ := hα 1 V
  obtain ⟨i₀, hi₀⟩ := hA ⟨0, Nat.one_pos⟩
  have hbun : A.bundle i₀ = Finset.univ := by
    ext g
    simp only [Finset.mem_univ, iff_true]
    exact Subsingleton.elim g ⟨0, Nat.one_pos⟩ ▸ hi₀
  have hcost : V.bundleVal i₀ (A.bundle i₀) = 1 := by
    simp [hbun, AdditiveValuation.bundleVal, V]
  obtain ⟨jmax, hjmax⟩ := w.exists_val_eq_maxVal
  let Amax := BundleAllocation.ofAssignment (fun _ : Fin 1 ↦ jmax)
  have hAmax_comp : Amax.IsComplete := BundleAllocation.isComplete_ofAssignment _
  have hwmms_le : wmms w V i₀ ≤ w.val i₀ / w.maxVal := by
    refine (wmms_le_of_isComplete w V i₀ hAmax_comp).trans ?_
    rw [maxWeightedBundleCost_le_iff]
    intro j
    by_cases hj : j = jmax
    · subst hj
      have hb : Amax.bundle j = Finset.univ := by
        ext g
        simp only [Amax, BundleAllocation.mem_ofAssignment, Finset.mem_univ]
      simp [hb, AdditiveValuation.bundleVal, V, hjmax]
    · have hb : Amax.bundle j = ∅ := by
        ext g
        simp [Amax, Ne.symm hj]
      rw [hb, V.bundleVal_empty, zero_mul]
      exact div_nonneg (w.nonneg i₀) w.maxVal_pos.le
  have hratio_le : w.val i₀ / w.maxVal ≤ 1 := (div_le_one w.maxVal_pos).2 (w.le_maxVal i₀)
  have hwmms_le1 : wmms w V i₀ ≤ 1 := hwmms_le.trans hratio_le
  have hwmms_pos : 0 < wmms w V i₀ := by
    by_contra hle
    push Not at hle
    have h0 : wmms w V i₀ = 0 := le_antisymm hle (wmms_nonneg w V i₀)
    have := (wmms_eq_zero_iff w V i₀).1 h0 ⟨0, Nat.one_pos⟩
    simp [V] at this
  have hbound := hAbound i₀
  rw [hcost] at hbound
  have hα_pos : 0 < α := by
    by_contra hα_le
    push Not at hα_le
    have : α * wmms w V i₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα_le hwmms_pos.le
    linarith
  calc
    (1 : ℝ) ≤ α * wmms w V i₀ := hbound
    _ ≤ α * 1 := mul_le_mul_of_nonneg_left hwmms_le1 hα_pos.le
    _ = α := mul_one α

theorem achievableFactors_bddBelow {n : ℕ} (w : Entitlements n) :
    BddBelow (AchievableFactors w) :=
  ⟨1, fun _ hα ↦ one_le_of_mem_achievableFactors hα⟩

theorem bestApprox_le {n : ℕ} {w : Entitlements n} {α : ℝ}
    (hα : α ∈ AchievableFactors w) : bestApprox w ≤ α :=
  csInf_le (achievableFactors_bddBelow w) hα

theorem one_le_bestApprox {n : ℕ} {w : Entitlements n} (hne : (AchievableFactors w).Nonempty) :
    1 ≤ bestApprox w :=
  le_csInf hne fun _ hα ↦ one_le_of_mem_achievableFactors hα

/-- Because the set of complete allocations for any fixed `(m, V)` is finite, the infimum
`bestApprox w` is actually attained (a minimum) whenever `AchievableFactors w` is nonempty. -/
theorem bestApprox_mem_achievableFactors {n : ℕ} {w : Entitlements n}
    (hne : (AchievableFactors w).Nonempty) :
    bestApprox w ∈ AchievableFactors w := by
  intro m V
  by_contra hno
  push Not at hno
  have hbad : ∀ A ∈ BundleAllocation.completeAllocations n m,
      ∃ i : Fin n, bestApprox w * wmms w V i < V.bundleVal i (A.bundle i) := by
    intro A hAmem
    have hcomp := BundleAllocation.mem_completeAllocations_iff.1 hAmem
    have hnot := hno A
    simp only [IsAlphaWMMS, hcomp, true_and, not_forall, not_le] at hnot
    exact hnot
  classical
  let gap (A : BundleAllocation n m) : ℝ :=
    Finset.univ.sup' w.univ_nonempty (fun i ↦
      if wmms w V i = 0 then (if 0 < V.bundleVal i (A.bundle i) then 1 else 0)
      else (V.bundleVal i (A.bundle i) - bestApprox w * wmms w V i) / wmms w V i)
  have hgap_pos : ∀ A ∈ BundleAllocation.completeAllocations n m, 0 < gap A := by
    intro A hAmem
    obtain ⟨i, hi⟩ := hbad A hAmem
    refine lt_of_lt_of_le ?_ (Finset.le_sup' (f := fun j ↦
      if wmms w V j = 0 then (if 0 < V.bundleVal j (A.bundle j) then 1 else 0)
      else (V.bundleVal j (A.bundle j) - bestApprox w * wmms w V j) / wmms w V j)
      (Finset.mem_univ i))
    by_cases h0 : wmms w V i = 0
    · rw [ite_eq_left h0]
      rw [h0, mul_zero] at hi
      rw [ite_eq_left hi]
      exact zero_lt_one
    · rw [ite_eq_right h0]
      have hpos : 0 < wmms w V i := lt_of_le_of_ne (wmms_nonneg w V i) (Ne.symm h0)
      exact div_pos (sub_pos.2 hi) hpos
  let ε : ℝ := (BundleAllocation.completeAllocations n m).inf'
    (completeAllocations_nonempty w.n_pos) gap
  have hε_pos : 0 < ε := by
    obtain ⟨A, hAmem, hAeq⟩ := Finset.exists_mem_eq_inf'
      (completeAllocations_nonempty w.n_pos) gap
    dsimp only [ε]
    rw [hAeq]
    exact hgap_pos A hAmem
  obtain ⟨α, hαmem, hαlt⟩ := Real.lt_sInf_add_pos hne hε_pos
  obtain ⟨A, hAcomp, hAbound⟩ := hαmem m V
  have hAmem := BundleAllocation.mem_completeAllocations_iff.2 hAcomp
  have hε_le : ε ≤ gap A := Finset.inf'_le gap hAmem
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' w.univ_nonempty (fun j ↦
    if wmms w V j = 0 then (if 0 < V.bundleVal j (A.bundle j) then 1 else 0)
    else (V.bundleVal j (A.bundle j) - bestApprox w * wmms w V j) / wmms w V j)
  have hle_i : ε ≤ if wmms w V i = 0 then (if 0 < V.bundleVal i (A.bundle i) then 1 else 0)
      else (V.bundleVal i (A.bundle i) - bestApprox w * wmms w V i) / wmms w V i := by
    simpa [gap, hi_eq] using hε_le
  have hb := hAbound i
  by_cases h0 : wmms w V i = 0
  · rw [ite_eq_left h0] at hle_i
    rw [h0, mul_zero] at hb
    have hnotpos : ¬ 0 < V.bundleVal i (A.bundle i) := not_lt.2 hb
    rw [ite_eq_right hnotpos] at hle_i
    linarith
  · rw [ite_eq_right h0] at hle_i
    have hpos : 0 < wmms w V i := lt_of_le_of_ne (wmms_nonneg w V i) (Ne.symm h0)
    have h1 : ε * wmms w V i ≤ V.bundleVal i (A.bundle i) - bestApprox w * wmms w V i :=
      (le_div_iff₀ hpos).1 hle_i
    have h2 : (bestApprox w + ε) * wmms w V i ≤ V.bundleVal i (A.bundle i) := by linarith
    have h3 : α * wmms w V i < (bestApprox w + ε) * wmms w V i :=
      mul_lt_mul_of_pos_right hαlt hpos
    linarith

/-- Permuting the entitlement vector preserves `bestApprox`. -/
theorem bestApprox_relabel {n : ℕ} (w : Entitlements n) (σ : Equiv.Perm (Fin n)) :
    bestApprox (w.relabel σ) = bestApprox w := by
  have hset : AchievableFactors (w.relabel σ) = AchievableFactors w := by
    ext α
    constructor
    · intro hα m V
      obtain ⟨A, hA, hAb⟩ := hα m (relabelValuation V σ)
      refine ⟨A.relabel σ.symm, (BundleAllocation.isComplete_relabel σ.symm).2 hA, fun i ↦ ?_⟩
      have h1 := hAb (σ.symm i)
      rw [relabelValuation_bundleVal, wmms_relabel] at h1
      simpa using h1
    · intro hα m V
      obtain ⟨A, hA, hAb⟩ := hα m (relabelValuation V σ.symm)
      refine ⟨A.relabel σ, (BundleAllocation.isComplete_relabel σ).2 hA, fun i ↦ ?_⟩
      have h1 := hAb (σ i)
      have h2 : wmms (w.relabel σ) V i = wmms w (relabelValuation V σ.symm) (σ i) := by
        have := wmms_relabel w (relabelValuation V σ.symm) σ i
        have hV : relabelValuation (relabelValuation V σ.symm) σ = V := by
          cases V
          simp [relabelValuation]
        rw [hV] at this
        exact this
      rw [relabelValuation_bundleVal] at h1
      simpa [h2] using h1
  simp [bestApprox, hset]

/-! ### Elementary base cases: `n = 1` and symmetric `n = 2` -/

/-- For a single agent (`n = 1`), `1`-`WMMS` is always achievable, so `bestApprox w = 1`. -/
theorem bestApprox_one (w : Entitlements 1) : bestApprox w = 1 := by
  have h1 : (1 : ℝ) ∈ AchievableFactors w := by
    intro m V
    let A := BundleAllocation.ofAssignment (fun _ : Fin m ↦ (0 : Fin 1))
    refine ⟨A, BundleAllocation.isComplete_ofAssignment _, fun i ↦ ?_⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [one_mul]
    obtain ⟨B, hB, hBeq⟩ := exists_isComplete_wmms_eq w V 0
    rw [← hBeq]
    have hA0 : A.bundle 0 = Finset.univ := by
      ext g
      simp [A]
    have hB0 : B.bundle 0 = Finset.univ := by
      ext g
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨j, hj⟩ := hB g
      exact Subsingleton.elim j 0 ▸ hj
    have hle := weighted_bundleVal_le_maxWeightedBundleCost w V 0 B 0
    rw [div_self (w.ne_zero 0), mul_one, hB0, ← hA0] at hle
    exact hle
  exact le_antisymm (bestApprox_le h1) (one_le_bestApprox ⟨1, h1⟩)

/-- For two agents with equal entitlements (`w = (1/2, 1/2)`), divide-and-choose guarantees a
`1`-`WMMS` assignment, so `bestApprox (uniform 2) = 1`. -/
theorem bestApprox_two_uniform :
    bestApprox (Entitlements.uniform 2 (by decide)) = 1 := by
  let w := Entitlements.uniform 2 (by decide)
  have h1 : (1 : ℝ) ∈ AchievableFactors w := by
    intro m V
    obtain ⟨A, hA, hAeq⟩ := exists_isComplete_wmms_eq w V 0
    have h00 : V.bundleVal 0 (A.bundle 0) ≤ wmms w V 0 := by
      have h := weighted_bundleVal_le_maxWeightedBundleCost w V 0 A 0
      rw [hAeq, div_self (w.ne_zero 0), mul_one] at h
      exact h
    have h01 : V.bundleVal 0 (A.bundle 1) ≤ wmms w V 0 := by
      have h := weighted_bundleVal_le_maxWeightedBundleCost w V 0 A 1
      have hdiv : w.val 0 / w.val 1 = 1 := by simp [w]
      rw [hAeq, hdiv, mul_one] at h
      exact h
    have hsum1 : V.bundleVal 1 (A.bundle 0) + V.bundleVal 1 (A.bundle 1) ≤ 2 * wmms w V 1 := by
      have htot := bundleVal_univ_le_wmms_div w V 1
      have hsum := sum_bundleVal_eq_univ V hA 1
      rw [Fin.sum_univ_two] at hsum
      have hw1 : w.val 1 = 1 / 2 := by simp [w]
      rw [← hsum, hw1] at htot
      linarith
    by_cases hle : V.bundleVal 1 (A.bundle 1) ≤ V.bundleVal 1 (A.bundle 0)
    · refine ⟨A, hA, fun i ↦ ?_⟩
      fin_cases i
      · simpa using h00
      · simp only [Fin.mk_one, one_mul]
        linarith
    · let A' := A.relabel (Equiv.swap (0 : Fin 2) 1)
      refine ⟨A', (BundleAllocation.isComplete_relabel _).2 hA, fun i ↦ ?_⟩
      fin_cases i
      · simpa [A'] using h01
      · simp only [Fin.mk_one, one_mul, A', BundleAllocation.relabel_bundle, Equiv.swap_apply_right]
        linarith
  exact le_antisymm (bestApprox_le h1) (one_le_bestApprox ⟨1, h1⟩)

end Papers.arxiv_2510_10698
