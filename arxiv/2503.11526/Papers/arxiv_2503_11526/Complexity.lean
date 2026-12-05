module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11526.Algorithm
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sum-of-Max Chain Partition: Complexity Analysis, Theorems 1–2, and Witnesses

This module completes the formalization of Ruixi Luo, Taikun Zhu, and Kai Jin,
*Sum-of-Max Chain Partition of a Tree* (`arXiv:2503.11526`), proving:

* **Lemma 3 (`lemma:time_Pm`)**: total `Over-weight` time across the tree is
  `≤ 92 * n * (Nat.log 2 n + 1)` (`O(n log n)`).
* **Lemma 4 (`lemma:time_Ps`)**: total `Update-s-maximal` time across the tree is
  `≤ 64 * n * (Nat.log 2 n + 1)` (`O(n log n)`).
* **Remark 3 (`rem:next`)**: total disjoint-set time (`Over-weight` + `Update-s-maximal`) across
  the tree is `≤ n * (15 * α(n) + 9) ≤ 24 * n * (Nat.log 2 n + 1)` (`O(n α(n)) < O(n log n)`),
  using `CslibFrontier.DataStructure.DisjointSet.Tarjan`.
* **Theorem 1 (`thm:alg`)**: `solveSumOfMax` computes the exact optimal Sum-of-Max Chain Partition
  cost (Problem 1) in `≤ 212 * n * (Nat.log 2 n + 1)` steps and `O(n log n)` asymptotically.
* **Theorem 2 (`thm:generalization`)**: `solveGeneralized` (for ordered-group ranks) and
  `solveGeneralizedLinearOrder` (for an arbitrary `[LinearOrder R]` via `O(n log n)` rank
  compression using `Cslib.Algorithms.Lean.TimeM.mergeSort`) compute the exact optimal
  Sum-of-Dominant Chain Partition cost (Problem 2) in `≤ 216 * n * (Nat.log 2 n + 1)` steps and
  `O(n log n)` asymptotically.
* **Non-degenerate intended-domain joint-hypothesis witness**: a branching 5-vertex tree with
  non-uniform positive weights, non-monotone costs with ties, and distinct ranks witnessing all
  hypotheses of Theorems 1–2 and triggering both `Over-weight` window exits and `Update-s-maximal`
  rank-maximality losses.

## Main definitions

* `solveSumOfMax`: executable `O(n log n)` solver for Problem 1 (Theorem 1).
* `RankIdx`, `assignRanks`, `compressRanks`: universe-polymorphic `O(n log n)` rank compression via
  `Cslib.Algorithms.Lean.TimeM.mergeSort`.
* `solveGeneralized`, `solveGeneralizedLinearOrder`: executable `O(n log n)` solvers for Problem 2
  (Theorem 2).
* `witnessTree`, `witnessRepr`, `witnessW`, `witnessS`, `witnessRk`: non-degenerate branching
  5-vertex witness instance.

## Main results

* `lemma_time_overWeight` (`lemma:time_Pm`), `lemma_time_updateMaximal` (`lemma:time_Ps`),
  `remark_disjointSet_time` (`rem:next`).
* `thm_sumOfMax_chain_partition` (`thm:alg`), `thm_sumOfMax_isBigO`.
* `thm_generalized_chain_partition`, `thm_generalized_chain_partition_linearOrder`
  (`thm:generalization`), `thm_generalized_isBigO`.
* `nondegenerate_joint_witness`.

## References

* Ruixi Luo, Taikun Zhu, Kai Jin, *Sum-of-Max Chain Partition of a Tree*, `arXiv:2503.11526`.
-/

public section

namespace Papers.arxiv_2503_11526

open Cslib.Algorithms.Lean
open Cslib.DataStructure.DisjointSet
open BinomialHeap DisjointSetRep

/-! ### Global subtree counts at the root -/

section GlobalCounts

variable {n : ℕ} {T : SimpleGraph (Fin n)}

/-- The cardinality of the rooted subtree at `r` equals `n`. -/
theorem subtreeFinset_root_card (hT : T.IsTree) (r : Fin n) :
    (subtreeFinset hT r r).card = n := by
  rw [subtreeFinset_root, Finset.card_univ, Fintype.card_fin]

/-- Total edge count across the rooted tree `(T, r)` is at most `n`. -/
theorem subtreeEdgeCount_root_le (hT : T.IsTree) (r : Fin n) :
    subtreeEdgeCount hT r r ≤ n := by
  calc subtreeEdgeCount hT r r ≤ (subtreeFinset hT r r).card := subtreeEdgeCount_le_card hT r r
    _ = n := subtreeFinset_root_card hT r

private theorem subtreeOWCount_eq_sum (hT : T.IsTree) (r : Fin n)
    {W : Type*} [AddCommMonoid W] [Preorder W] (w : Fin n → W) (w₀ : W) (v : Fin n) :
    subtreeOWCount hT r w w₀ v =
      ∑ u ∈ subtreeFinset hT r v,
        ∑ c ∈ childrenOf hT r u, (window hT r w w₀ c \ window hT r w w₀ u).card := by
  classical
  suffices h : ∀ k (u : Fin n), (subtreeFinset hT r u).card ≤ k →
      subtreeOWCount hT r w w₀ u =
        ∑ x ∈ subtreeFinset hT r u,
          ∑ c ∈ childrenOf hT r x, (window hT r w w₀ c \ window hT r w w₀ x).card from
    h (subtreeFinset hT r v).card v (le_refl _)
  intro k
  induction k with
  | zero =>
    intro u hu
    have hpos : 0 < (subtreeFinset hT r u).card :=
      Finset.card_pos.mpr ⟨u, mem_subtreeFinset.mpr (hT.isAncestor_refl r u)⟩
    omega
  | succ k ih =>
    intro u hu
    rw [subtreeOWCount_eq hT r w w₀ u, subtreeFinset_eq_insert_biUnion_children hT r u]
    have hu_not : u ∉ (childrenOf hT r u).biUnion (subtreeFinset hT r) := by
      rw [Finset.mem_biUnion]
      rintro ⟨c, hc, huc⟩
      exact notMem_subtreeFinset_child (mem_childrenOf.mp hc) huc
    rw [Finset.sum_insert hu_not, Finset.sum_biUnion]
    · congr 1
      refine Finset.sum_congr rfl fun c hc ↦ ih c ?_
      have hlt := subtreeFinset_child_card_lt (mem_childrenOf.mp hc)
      omega
    · intro c₁ hc₁ c₂ hc₂ hne
      exact disjoint_subtreeFinset_of_isChild_ne (mem_childrenOf.mp hc₁) (mem_childrenOf.mp hc₂) hne

private theorem subtreeUMCount_eq_sum (hT : T.IsTree) (r : Fin n)
    {W R : Type*} [AddCommMonoid W] [Preorder W] [LT R]
    (w : Fin n → W) (w₀ : W) (rk : Fin n → R) (v : Fin n) :
    subtreeUMCount hT r w w₀ rk v =
      ∑ u ∈ subtreeFinset hT r v,
        ∑ c ∈ childrenOf hT r u,
          ((winStar hT r w w₀ rk c ∩ window hT r w w₀ u) \ winStar hT r w w₀ rk u).card := by
  classical
  suffices h : ∀ k (u : Fin n), (subtreeFinset hT r u).card ≤ k →
      subtreeUMCount hT r w w₀ rk u =
        ∑ x ∈ subtreeFinset hT r u,
          ∑ c ∈ childrenOf hT r x,
            ((winStar hT r w w₀ rk c ∩ window hT r w w₀ x) \ winStar hT r w w₀ rk x).card from
    h (subtreeFinset hT r v).card v (le_refl _)
  intro k
  induction k with
  | zero =>
    intro u hu
    have hpos : 0 < (subtreeFinset hT r u).card :=
      Finset.card_pos.mpr ⟨u, mem_subtreeFinset.mpr (hT.isAncestor_refl r u)⟩
    omega
  | succ k ih =>
    intro u hu
    rw [subtreeUMCount_eq hT r w w₀ rk u, subtreeFinset_eq_insert_biUnion_children hT r u]
    have hu_not : u ∉ (childrenOf hT r u).biUnion (subtreeFinset hT r) := by
      rw [Finset.mem_biUnion]
      rintro ⟨c, hc, huc⟩
      exact notMem_subtreeFinset_child (mem_childrenOf.mp hc) huc
    rw [Finset.sum_insert hu_not, Finset.sum_biUnion]
    · congr 1
      refine Finset.sum_congr rfl fun c hc ↦ ih c ?_
      have hlt := subtreeFinset_child_card_lt (mem_childrenOf.mp hc)
      omega
    · intro c₁ hc₁ c₂ hc₂ hne
      exact disjoint_subtreeFinset_of_isChild_ne (mem_childrenOf.mp hc₁) (mem_childrenOf.mp hc₂) hne

/-- By Lemma 5(i), the global `Over-weight` eviction count across `T` is at most `n`. -/
theorem subtreeOWCount_root_le (hT : T.IsTree) (r : Fin n)
    {W : Type*} [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W]
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) :
    subtreeOWCount hT r w w₀ r ≤ n := by
  classical
  rw [subtreeOWCount_eq_sum hT r w w₀ r, subtreeFinset_root hT r]
  simpa only [Fintype.card_fin] using sum_card_exitingWindow_le hT r hw0 w₀

/-- By Lemma 5(ii), the global `Update-s-maximal` eviction count across `T` is at most `n`. -/
theorem subtreeUMCount_root_le (hT : T.IsTree) (r : Fin n)
    {W R : Type*} [AddCommMonoid W] [Preorder W] [IsOrderedAddMonoid W] [LT R]
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (rk : Fin n → R) :
    subtreeUMCount hT r w w₀ rk r ≤ n := by
  classical
  rw [subtreeUMCount_eq_sum hT r w w₀ rk r, subtreeFinset_root hT r]
  calc ∑ u : Fin n, ∑ c ∈ childrenOf hT r u,
          ((winStar hT r w w₀ rk c ∩ window hT r w w₀ u) \ winStar hT r w w₀ rk u).card
      ≤ ∑ u : Fin n, ∑ c ∈ childrenOf hT r u,
          (winStar hT r w w₀ rk c \ winStar hT r w w₀ rk u).card := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun c _ ↦ Finset.card_le_card ?_
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨(Finset.mem_inter.mp hx.1).1, hx.2⟩
    _ ≤ Fintype.card (Fin n) := sum_card_losingMaximal_le hT r hw0 w₀ rk
    _ = n := Fintype.card_fin n

end GlobalCounts

/-! ### Lemma 3 (`lemma:time_Pm`), Lemma 4 (`lemma:time_Ps`), and Remark 3 (`rem:next`) -/

section PhaseComplexity

variable {n : ℕ} {W C R : Type*}
  [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
  [AddCommGroup C] [LinearOrder C] [IsOrderedAddMonoid C]
  [AddCommGroup R] [LinearOrder R]

/-- **Lemma 3 (`lemma:time_Pm`, `main.tex:559-561`)**: the total time spent in `Over-weight`
across the entire recursive execution of `computeF` is at most `92 * n * (Nat.log 2 n + 1)`. -/
theorem lemma_time_overWeight {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr) :
    let bd := (computeF w w₀ s rk repr r (AlgState.init (Fin.pos r) W C R)).ret.2
    bd.owHeap + bd.owDs ≤ 92 * n * (Nat.log 2 n + 1) := by
  obtain ⟨_, _, _, htb⟩ := computeF_root_spec hT r hw0 w₀ hw s rk hrepr
  have how := subtreeOWCount_root_le hT r hw0 w₀
  have hed := subtreeEdgeCount_root_le hT r
  have h4 := htb.owHeap_le
  have h5 := htb.owDs_le
  set L := Nat.log 2 n + 1
  have h1 : 80 * subtreeOWCount hT r w w₀ r * L ≤ 80 * n * L :=
    Nat.mul_le_mul_right L (Nat.mul_le_mul_left 80 how)
  have h2 : 4 * subtreeEdgeCount hT r r * L ≤ 4 * n * L :=
    Nat.mul_le_mul_right L (Nat.mul_le_mul_left 4 hed)
  have h3 : 8 * subtreeOWCount hT r w w₀ r * L ≤ 8 * n * L :=
    Nat.mul_le_mul_right L (Nat.mul_le_mul_left 8 how)
  have hsum : 80 * n * L + 4 * n * L + 8 * n * L = 92 * n * L := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  omega

/-- **Lemma 4 (`lemma:time_Ps`, `main.tex:567-569`)**: the total time spent in `Update-s-maximal`
across the entire recursive execution of `computeF` is at most `64 * n * (Nat.log 2 n + 1)`. -/
theorem lemma_time_updateMaximal {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr) :
    let bd := (computeF w w₀ s rk repr r (AlgState.init (Fin.pos r) W C R)).ret.2
    bd.umHeap + bd.umDs ≤ 64 * n * (Nat.log 2 n + 1) := by
  obtain ⟨_, _, _, htb⟩ := computeF_root_spec hT r hw0 w₀ hw s rk hrepr
  have hum := subtreeUMCount_root_le hT r hw0 w₀ rk
  have hcard := subtreeFinset_root_card hT r
  have h3 := htb.umHeap_le
  have h4 := htb.umDs_le
  rw [hcard] at h3
  set L := Nat.log 2 n + 1
  have h1 : 56 * subtreeUMCount hT r w w₀ rk r * L ≤ 56 * n * L :=
    Nat.mul_le_mul_right L (Nat.mul_le_mul_left 56 hum)
  have h2 : 4 * subtreeUMCount hT r w w₀ rk r * L ≤ 4 * n * L :=
    Nat.mul_le_mul_right L (Nat.mul_le_mul_left 4 hum)
  have hsum : 56 * n * L + 4 * n * L + 4 * n * L = 64 * n * L := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  omega

/-- **Remark 3 (`rem:next`, `main.tex:592-600`)**: the total time spent maintaining and querying
`next_*` via the representative-tracking disjoint-set data structure is `O(n α(n))` (explicitly
`≤ n * (15 * α(n) + 9)`), which is bounded by `O(n log n)` (`≤ 24 * n * (Nat.log 2 n + 1)`). -/
theorem remark_disjointSet_time {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr) :
    let bd := (computeF w w₀ s rk repr r (AlgState.init (Fin.pos r) W C R)).ret.2
    bd.owDs + bd.umDs ≤ n * (15 * Nat.inverseAckermann n + 9) ∧
      bd.owDs + bd.umDs ≤ 24 * n * (Nat.log 2 n + 1) := by
  obtain ⟨_, _, _, htb⟩ := computeF_root_spec hT r hw0 w₀ hw s rk hrepr
  have how := subtreeOWCount_root_le hT r hw0 w₀
  have hum := subtreeUMCount_root_le hT r hw0 w₀ rk
  have htar := htb.ds_tarjan_le
  rw [AlgState.ds_init, RepDS.potential_init] at htar
  have h1 : subtreeOWCount hT r w w₀ r * (10 * Nat.inverseAckermann n + 6) ≤
      n * (10 * Nat.inverseAckermann n + 6) := Nat.mul_le_mul_right _ how
  have h2 : subtreeUMCount hT r w w₀ rk r * (5 * Nat.inverseAckermann n + 3) ≤
      n * (5 * Nat.inverseAckermann n + 3) := Nat.mul_le_mul_right _ hum
  have hsum : n * (10 * Nat.inverseAckermann n + 6) + n * (5 * Nat.inverseAckermann n + 3) =
      n * (15 * Nat.inverseAckermann n + 9) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hα : (computeF w w₀ s rk repr r (AlgState.init (Fin.pos r) W C R)).ret.2.owDs +
      (computeF w w₀ s rk repr r (AlgState.init (Fin.pos r) W C R)).ret.2.umDs ≤
      n * (15 * Nat.inverseAckermann n + 9) := by
    omega
  refine ⟨hα, ?_⟩
  have hlog := inverseAckermann_le_log_add_one n
  have hbound : 15 * Nat.inverseAckermann n + 9 ≤ 24 * (Nat.log 2 n + 1) := by omega
  calc (computeF w w₀ s rk repr r (AlgState.init (Fin.pos r) W C R)).ret.2.owDs +
        (computeF w w₀ s rk repr r (AlgState.init (Fin.pos r) W C R)).ret.2.umDs
      ≤ n * (15 * Nat.inverseAckermann n + 9) := hα
    _ ≤ n * (24 * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left n hbound
    _ = 24 * n * (Nat.log 2 n + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm n 24]

/-- Total step count of `computeF` at the root `r` is at most `212 * n * (Nat.log 2 n + 1)`. -/
theorem computeF_root_time_le {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr) :
    (computeF w w₀ s rk repr r (AlgState.init (Fin.pos r) W C R)).time ≤
      212 * n * (Nat.log 2 n + 1) := by
  rw [computeF_time_eq_total, TimeBreakdown.total_eq]
  have how := lemma_time_overWeight hT r hw0 w₀ hw s rk hrepr
  have hum := lemma_time_updateMaximal hT r hw0 w₀ hw s rk hrepr
  obtain ⟨_, _, _, htb⟩ := computeF_root_spec hT r hw0 w₀ hw s rk hrepr
  have hed := subtreeEdgeCount_root_le hT r
  have hcard := subtreeFinset_root_card hT r
  have hm := htb.main_le
  rw [hcard] at hm
  set L := Nat.log 2 n + 1
  have hm1 : 28 * subtreeEdgeCount hT r r * L ≤ 28 * n * L :=
    Nat.mul_le_mul_right L (Nat.mul_le_mul_left 28 hed)
  have hsum : 92 * n * L + 64 * n * L + (28 * n * L + 28 * n * L) = 212 * n * L := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  omega

end PhaseComplexity

/-! ### Asymptotic `Asymptotics.IsBigO` bridge -/

section Asymptotics

/-- Any step-count function bounded by `K * n * (Nat.log 2 n + 1)` is `O(n log n)` as `n → ∞`. -/
theorem isBigO_mul_log_add_one (K : ℕ) (f : ℕ → ℕ)
    (hf : ∀ n, f n ≤ K * n * (Nat.log 2 n + 1)) :
    (fun n : ℕ ↦ (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(K : ℝ) * (2 / Real.log 2), Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n)) hpow
    rwa [Real.log_pow] at h
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_add_one : ((Nat.log 2 n : ℝ) + 1) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    linarith
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := le_trans (le_of_lt hlog2_pos) hlog2_le
  have hfn_le : (f n : ℝ) ≤ (K : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 1) := by
    exact_mod_cast hf n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogn_nonneg)]
  calc (f n : ℝ) ≤ (K : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 1) := hfn_le
    _ ≤ (K : ℝ) * (n : ℝ) * ((2 / Real.log 2) * Real.log (n : ℝ)) := by
      gcongr
    _ = (K : ℝ) * (2 / Real.log 2) * ((n : ℝ) * Real.log (n : ℝ)) := by ring

/-- Any step-count function bounded by `K * n * (α(n) + 1)` is `O(n (α(n) + 1))` as `n → ∞`. -/
theorem isBigO_mul_inverseAckermann (K : ℕ) (f : ℕ → ℕ)
    (hf : ∀ n, f n ≤ K * n * (Nat.inverseAckermann n + 1)) :
    (fun n : ℕ ↦ (f n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * ((Nat.inverseAckermann n : ℝ) + 1)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(K : ℝ), Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hfn : (f n : ℝ) ≤ (K : ℝ) * (n : ℝ) * ((Nat.inverseAckermann n : ℝ) + 1) := by
    exact_mod_cast hf n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  linarith

end Asymptotics

/-! ### Theorem 1 (`thm:alg`): Sum-of-Max Chain Partition in `O(n log n)` Time -/

section Theorem1

variable {n : ℕ} {W C : Type*}
  [AddCommGroup W] [LinearOrder W]
  [AddCommGroup C] [LinearOrder C]

/-- Executable `O(n log n)` algorithm solving the **Sum-of-Max Chain Partition Problem**
(Problem 1, `main.tex:100-105`, Theorem 1 `thm:alg`). -/
def solveSumOfMax (w : Fin n → W) (w₀ : W) (s : Fin n → C)
    (repr : RootedTreeRepr n) (r : Fin n) : TimeM ℕ C :=
  let res := computeF w w₀ s s repr r (AlgState.init (Fin.pos r) W C C)
  ⟨res.ret.1.dp r, res.time⟩

/-- **Theorem 1 (`thm:alg`, `main.tex:575-577`)**: for any rooted tree `(T, hT, r)` on `n`
vertices with nonnegative weights `0 ≤ w_i ≤ w₀` and costs `s_i`, `solveSumOfMax` computes the
exact minimum sum-of-max chain-partition cost `min_P ∑_{C ∈ P} max_{j ∈ C} s_j` in at most
`212 * n * (Nat.log 2 n + 1)` steps. -/
theorem thm_sumOfMax_chain_partition [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr) :
    IsLeast { c : C | ∃ P : ChainPartition hT r w w₀ r, partitionMaxCost s P = c }
        (solveSumOfMax w w₀ s repr r).ret ∧
      (solveSumOfMax w w₀ s repr r).time ≤ 212 * n * (Nat.log 2 n + 1) := by
  have hdp := computeF_dp_eq_dpVal hT r hw0 w₀ hw s s hrepr
  have ht := computeF_root_time_le hT r hw0 w₀ hw s s hrepr
  obtain ⟨hle, ⟨Popt, hPopt⟩⟩ := isLeast_dpVal_max hT r w w₀ hw s r
  refine ⟨⟨?_, ?_⟩, ht⟩
  · exact ⟨Popt, hPopt.trans hdp.symm⟩
  · rintro c ⟨P, rfl⟩
    change (computeF w w₀ s s repr r (AlgState.init (Fin.pos r) W C C)).ret.1.dp r ≤
      partitionMaxCost s P
    rw [hdp]
    exact hle P

/-- Asymptotic `O(n log n)` time complexity of Theorem 1 (`thm:alg`) across any family of
valid `n`-vertex instances. -/
theorem thm_sumOfMax_isBigO [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    (T : ∀ n, SimpleGraph (Fin (n + 1))) (hT : ∀ n, (T n).IsTree)
    (r : ∀ n, Fin (n + 1)) (w : ∀ n, Fin (n + 1) → W) (hw0 : ∀ n j, 0 ≤ w n j)
    (w₀ : ℕ → W) (hw : ∀ n u, w n u ≤ w₀ n) (s : ∀ n, Fin (n + 1) → C)
    (repr : ∀ n, RootedTreeRepr (n + 1)) (hrepr : ∀ n, IsRootedTreeRepr (hT n) (r n) (repr n)) :
    (fun m : ℕ ↦
        ((match m with
          | 0 => 0
          | n + 1 => (solveSumOfMax (w n) (w₀ n) (s n) (repr n) (r n)).time : ℕ) : ℝ))
      =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) * Real.log m) := by
  refine isBigO_mul_log_add_one 212 (fun m ↦ match m with
      | 0 => 0
      | n + 1 => (solveSumOfMax (w n) (w₀ n) (s n) (repr n) (r n)).time) fun m ↦ ?_
  cases m with
  | zero => simp
  | succ n =>
    exact (thm_sumOfMax_chain_partition (hT n) (r n) (hw0 n) (w₀ n) (hw n) (s n) (hrepr n)).2

end Theorem1

/-! ### `O(n log n)` Rank Compression via `Cslib.Algorithms.Lean.TimeM.mergeSort` -/

section RankCompression

/-- Small (`Type 0`) wrapper around `Fin n` ordered by `(rk vertex, vertex)`, enabling
universe-polymorphic `O(n log n)` rank compression via `Cslib.Algorithms.Lean.TimeM.mergeSort`. -/
@[ext]
structure RankIdx {n : ℕ} {R : Type*} (rk : Fin n → R) : Type where
  /-- Vertex index `u : Fin n`. -/
  vertex : Fin n

/-- Lexicographic linear order on `RankIdx rk` comparing `rk a.vertex` first, then `a.vertex`. -/
instance instLinearOrderRankIdx {n : ℕ} {R : Type*} [LinearOrder R] (rk : Fin n → R) :
    LinearOrder (RankIdx rk) where
  le a b := rk a.vertex < rk b.vertex ∨ (rk a.vertex = rk b.vertex ∧ a.vertex ≤ b.vertex)
  lt a b := rk a.vertex < rk b.vertex ∨ (rk a.vertex = rk b.vertex ∧ a.vertex < b.vertex)
  le_refl a := Or.inr ⟨rfl, le_refl _⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨e1, v1⟩ <;> rcases hbc with h2 | ⟨e2, v2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans v1 v2⟩
  le_antisymm a b hab hba := by
    ext
    rcases hab with h1 | ⟨e1, v1⟩
    · rcases hba with h2 | ⟨e2, _⟩
      · exact (lt_asymm h1 h2).elim
      · exact (ne_of_lt h1 e2.symm).elim
    · rcases hba with h2 | ⟨_, v2⟩
      · exact (ne_of_lt h2 e1.symm).elim
      · exact congrArg Fin.val (le_antisymm v1 v2)
  le_total a b := by
    rcases lt_trichotomy (rk a.vertex) (rk b.vertex) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a.vertex b.vertex with hv | hv
      · exact Or.inl (Or.inr ⟨heq, hv⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hv⟩)
    · exact Or.inr (Or.inl hgt)
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (hlt | ⟨heq, hv⟩)
      · refine ⟨Or.inl hlt, ?_⟩
        rintro (hgt | ⟨heq, _⟩)
        · exact lt_asymm hlt hgt
        · exact ne_of_lt hlt heq.symm
      · refine ⟨Or.inr ⟨heq, le_of_lt hv⟩, ?_⟩
        rintro (hgt | ⟨_, hv'⟩)
        · exact ne_of_lt hgt heq.symm
        · exact not_le_of_gt hv hv'
    · rintro ⟨hlt | ⟨heq, hv⟩, hnot⟩
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, lt_of_le_of_ne hv fun hveq ↦
          hnot (Or.inr ⟨heq.symm, hveq ▸ le_refl _⟩)⟩
  toDecidableLE := fun a b ↦ inferInstanceAs
    (Decidable (rk a.vertex < rk b.vertex ∨ (rk a.vertex = rk b.vertex ∧ a.vertex ≤ b.vertex)))

private theorem rk_le_of_rankIdx_le {n : ℕ} {R : Type*} [LinearOrder R] {rk : Fin n → R}
    {a b : RankIdx rk} (h : a ≤ b) : rk a.vertex ≤ rk b.vertex := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Linear pass assigning sequential integer ranks `k, k + 1, ...` to the vertices of a list. -/
def assignRanks {n : ℕ} {R : Type*} {rk : Fin n → R} :
    List (RankIdx rk) → ℤ → (Fin n → ℤ) → TimeM ℕ (Fin n → ℤ)
  | [], _, acc => ⟨acc, 1⟩
  | e :: es, k, acc =>
      let r := assignRanks es (k + 1) (fun u ↦ if u = e.vertex then k else acc u)
      ⟨r.ret, r.time + 1⟩

private theorem assignRanks_spec {n : ℕ} {R : Type*} {rk : Fin n → R} :
    ∀ (l : List (RankIdx rk)) (k : ℤ) (acc : Fin n → ℤ),
      (l.map RankIdx.vertex).Nodup →
      (assignRanks l k acc).time = l.length + 1 ∧
      (∀ u, u ∉ l.map RankIdx.vertex → (assignRanks l k acc).ret u = acc u) ∧
      (∀ (i : ℕ) (hi : i < l.length), (assignRanks l k acc).ret (l[i].vertex) = k + (i : ℤ)) := by
  intro l
  induction l with
  | nil =>
    intro k acc _
    exact ⟨rfl, fun _ _ ↦ rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | cons e es ih =>
    intro k acc hnd
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨he_not, hnd_es⟩ := hnd
    obtain ⟨ht, hout, hin⟩ := ih (k + 1) (fun u ↦ if u = e.vertex then k else acc u) hnd_es
    refine ⟨by simp [assignRanks, ht], ?_, ?_⟩
    · intro u hu
      rw [List.map_cons, List.mem_cons] at hu
      push Not at hu
      simp only [assignRanks]
      rw [hout u hu.2]
      simp [hu.1]
    · intro i hi
      cases i with
      | zero =>
        simp only [assignRanks, List.getElem_cons_zero, Nat.cast_zero, add_zero]
        rw [hout e.vertex he_not]
        simp
      | succ j =>
        simp only [assignRanks, List.getElem_cons_succ]
        rw [hin j (Nat.lt_of_succ_lt_succ hi)]
        push_cast
        omega

/-- Compress an arbitrary `[LinearOrder R]` rank function `rk : Fin n → R` into an order-equivalent
integer rank function `Fin n → ℤ` in `O(n log n)` steps via
`Cslib.Algorithms.Lean.TimeM.mergeSort`. -/
def compressRanks {n : ℕ} {R : Type*} [LinearOrder R] (rk : Fin n → R) : TimeM ℕ (Fin n → ℤ) :=
  let entries : List (RankIdx rk) := (List.finRange n).map fun u ↦ ⟨u⟩
  let rSort := Cslib.Algorithms.Lean.TimeM.mergeSort entries
  let rAssign := assignRanks rSort.ret 0 (fun _ ↦ 0)
  ⟨rAssign.ret, n + rSort.time + rAssign.time⟩

private theorem clog_two_le_log_add_one (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)

/-- Correctness (exact order-isomorphism) and `≤ 4 * n * (Nat.log 2 n + 1)` time bound for
`compressRanks` on any injective rank map into an arbitrary `[LinearOrder R]`. -/
theorem compressRanks_spec {n : ℕ} (hn : 0 < n) {R : Type*} [LinearOrder R]
    {rk : Fin n → R} (hrk : Function.Injective rk) :
    (∀ u v : Fin n, rk u ≤ rk v ↔ (compressRanks rk).ret u ≤ (compressRanks rk).ret v) ∧
      Function.Injective (compressRanks rk).ret ∧
      (compressRanks rk).time ≤ 4 * n * (Nat.log 2 n + 1) := by
  set entries : List (RankIdx rk) := (List.finRange n).map fun u ↦ ⟨u⟩
  set rSort := Cslib.Algorithms.Lean.TimeM.mergeSort entries
  set sorted := rSort.ret
  have hsorted : sorted.Pairwise (· ≤ ·) := Cslib.Algorithms.Lean.TimeM.mergeSort_sorted entries
  have hperm : sorted.Perm entries := Cslib.Algorithms.Lean.TimeM.mergeSort_perm entries
  have hlen : sorted.length = n := by
    rw [hperm.length_eq, List.length_map, List.length_finRange]
  have hmap_entries : entries.map RankIdx.vertex = List.finRange n := by
    simp [entries, List.map_map, Function.comp_def]
  have hmap_perm : (sorted.map RankIdx.vertex).Perm (List.finRange n) := by
    simpa only [hmap_entries] using hperm.map RankIdx.vertex
  have hnd : (sorted.map RankIdx.vertex).Nodup := hmap_perm.nodup_iff.mpr (List.nodup_finRange n)
  obtain ⟨ht_assign, _, hin_assign⟩ := assignRanks_spec sorted 0 (fun _ ↦ 0) hnd
  have hex_pos : ∀ u : Fin n, ∃ (i : ℕ) (hi : i < sorted.length), sorted[i] = ⟨u⟩ := by
    intro u
    have hmem : (⟨u⟩ : RankIdx rk) ∈ sorted :=
      hperm.mem_iff.mpr (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
    exact List.mem_iff_getElem.mp hmem
  have hord : ∀ u v : Fin n, rk u ≤ rk v ↔ (compressRanks rk).ret u ≤ (compressRanks rk).ret v := by
    intro u v
    obtain ⟨i, hi, hsi⟩ := hex_pos u
    obtain ⟨j, hj, hsj⟩ := hex_pos v
    have hru : (compressRanks rk).ret u = (i : ℤ) := by
      have h := hin_assign i hi
      rw [hsi] at h
      simpa only [compressRanks, zero_add] using h
    have hrv : (compressRanks rk).ret v = (j : ℤ) := by
      have h := hin_assign j hj
      rw [hsj] at h
      simpa only [compressRanks, zero_add] using h
    rw [hru, hrv, Nat.cast_le]
    constructor
    · intro hle
      by_contra hnot
      have hji : j < i := Nat.lt_of_not_le hnot
      have hpair : sorted[j] ≤ sorted[i] := (List.pairwise_iff_getElem.mp hsorted) j i hj hi hji
      rw [hsi, hsj] at hpair
      have hrk_eq : rk u = rk v := le_antisymm hle (rk_le_of_rankIdx_le hpair)
      have huv : u = v := hrk hrk_eq
      have hv_eq : (sorted.map RankIdx.vertex)[j]'(by simpa using hj) =
          (sorted.map RankIdx.vertex)[i]'(by simpa using hi) := by
        simp [hsi, hsj, huv]
      have hjei := (List.Nodup.getElem_inj_iff hnd).mp hv_eq
      omega
    · intro hij
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · have hvu : u = v := congrArg RankIdx.vertex (hsi.symm.trans hsj)
        exact hvu ▸ le_refl _
      · have hpair : sorted[i] ≤ sorted[j] := (List.pairwise_iff_getElem.mp hsorted) i j hi hj hlt
        rw [hsi, hsj] at hpair
        exact rk_le_of_rankIdx_le hpair
  have hinj' : Function.Injective (compressRanks rk).ret := by
    intro u v heq
    exact hrk (le_antisymm ((hord u v).mpr (le_of_eq heq)) ((hord v u).mpr (le_of_eq heq.symm)))
  refine ⟨hord, hinj', ?_⟩
  have ht_sort : rSort.time ≤ entries.length * Nat.clog 2 entries.length :=
    Cslib.Algorithms.Lean.TimeM.mergeSort_time entries
  have hentries_len : entries.length = n := by simp [entries]
  rw [hentries_len] at ht_sort
  have hclog : n * Nat.clog 2 n ≤ n * (Nat.log 2 n + 1) :=
    Nat.mul_le_mul_left n (clog_two_le_log_add_one n)
  have htime_eq :
      (compressRanks rk).time = n + rSort.time + (assignRanks sorted 0 (fun _ ↦ 0)).time := rfl
  set L := Nat.log 2 n + 1
  have hL : 1 ≤ L := by omega
  have hn_le : n ≤ n * L := Nat.le_mul_of_pos_right n hL
  have h1_le : 1 ≤ n * L := Nat.le_trans hn hn_le
  have h4 : 4 * n * L = n * L + n * L + n * L + n * L := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul,
      show n + n + n + n = 4 * n by omega]
  rw [htime_eq, ht_assign, hlen]
  omega

end RankCompression

/-! ### Theorem 2 (`thm:generalization`): Generalized Chain Partition in `O(n log n)` Time -/

section Theorem2

variable {n : ℕ} {W C : Type*}
  [AddCommGroup W] [LinearOrder W]
  [AddCommGroup C] [LinearOrder C]

/-- Executable `O(n log n)` algorithm solving the **Generalized Chain Partition Problem**
(Problem 2, `main.tex:609-613`, Theorem 2 `thm:generalization`) when the rank carrier `R` already
supports ordered addition. -/
def solveGeneralized {R : Type*} [AddCommGroup R] [LinearOrder R]
    (w : Fin n → W) (w₀ : W) (s : Fin n → C) (rk : Fin n → R)
    (repr : RootedTreeRepr n) (r : Fin n) : TimeM ℕ C :=
  let res := computeF w w₀ s rk repr r (AlgState.init (Fin.pos r) W C R)
  ⟨res.ret.1.dp r, res.time⟩

/-- **Theorem 2 (`thm:generalization`, `main.tex:637-639`)** (direct ordered-group rank carrier):
`solveGeneralized` computes the exact minimum sum-of-dominant chain-partition cost in at most
`212 * n * (Nat.log 2 n + 1)` steps. -/
theorem thm_generalized_chain_partition [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {R : Type*} [AddCommGroup R] [LinearOrder R]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) {rk : Fin n → R} (hrk : Function.Injective rk)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr) :
    IsLeast { c : C | ∃ P : ChainPartition hT r w w₀ r, partitionDominantCost s rk P = c }
        (solveGeneralized w w₀ s rk repr r).ret ∧
      (solveGeneralized w w₀ s rk repr r).time ≤ 212 * n * (Nat.log 2 n + 1) := by
  have hdp := computeF_dp_eq_dpVal hT r hw0 w₀ hw s rk hrepr
  have ht := computeF_root_time_le hT r hw0 w₀ hw s rk hrepr
  obtain ⟨hle, ⟨Popt, hPopt⟩⟩ := isLeast_dpVal_dominant hT r w w₀ hw s hrk r
  refine ⟨⟨?_, ?_⟩, ht⟩
  · exact ⟨Popt, hPopt.trans hdp.symm⟩
  · rintro c ⟨P, rfl⟩
    change (computeF w w₀ s rk repr r (AlgState.init (Fin.pos r) W C R)).ret.1.dp r ≤
      partitionDominantCost s rk P
    rw [hdp]
    exact hle P

/-- Executable `O(n log n)` algorithm solving the **Generalized Chain Partition Problem**
(Problem 2, `main.tex:609-613`, Theorem 2 `thm:generalization`) for **an arbitrary total order**
`[LinearOrder R]` on vertices, via `O(n log n)` merge-sort rank compression into `ℤ`. -/
def solveGeneralizedLinearOrder {R : Type*} [LinearOrder R]
    (w : Fin n → W) (w₀ : W) (s : Fin n → C) (rk : Fin n → R)
    (repr : RootedTreeRepr n) (r : Fin n) : TimeM ℕ C :=
  let rComp := compressRanks rk
  let rAlg := computeF w w₀ s rComp.ret repr r (AlgState.init (Fin.pos r) W C ℤ)
  ⟨rAlg.ret.1.dp r, rComp.time + rAlg.time⟩

omit [LinearOrder C] in
private theorem partitionDominantCost_congr_order {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r : Fin n} {w : Fin n → W} {w₀ : W} {R₁ R₂ : Type*} [LinearOrder R₁] [LinearOrder R₂]
    (s : Fin n → C) {rk₁ : Fin n → R₁} {rk₂ : Fin n → R₂}
    (hrk₁ : Function.Injective rk₁) (hrk₂ : Function.Injective rk₂)
    (hord : ∀ u v, rk₁ u ≤ rk₁ v ↔ rk₂ u ≤ rk₂ v)
    (P : ChainPartition hT r w w₀ r) :
    partitionDominantCost s rk₂ P = partitionDominantCost s rk₁ P := by
  classical
  rw [← partitionRankMaxCost_eq_dominant s hrk₂, ← partitionRankMaxCost_eq_dominant s hrk₁]
  let f : Finset (Fin n) → C := fun D ↦ if hD : D.Nonempty then s (dominantVertex rk₁ D hD) else 0
  have h1 : partitionRankMaxCost s rk₁ P = ∑ D ∈ P.parts, f D :=
    partitionRankMaxCost_eq_sum_of_agree s rk₁ P f fun D hD ↦ by
      simp only [f, hD, ↓reduceDIte, rankMaxChainCost_eq, rankMaxVertex_eq_dominantVertex T r hrk₁]
  have h2 : partitionRankMaxCost s rk₂ P = ∑ D ∈ P.parts, f D :=
    partitionRankMaxCost_eq_sum_of_agree s rk₂ P f fun D hD ↦ by
      simp only [f, hD, ↓reduceDIte, rankMaxChainCost_eq, rankMaxVertex_eq_dominantVertex T r hrk₂]
      congr 1
      exact (dominantVertex_unique hrk₁ hD (dominantVertex_mem rk₂ D hD)
        fun x hx ↦ (hord x _).mpr (rk_le_dominantVertex rk₂ D hD hx)).symm
  rw [h2, h1]

/-- **Theorem 2 (`thm:generalization`, `main.tex:637-639`)** (arbitrary `[LinearOrder R]`):
for any rooted tree `(T, hT, r)` on `n` vertices, nonnegative weights `0 ≤ w_i ≤ w₀`, costs `s_i`,
and injective rank map `rk : Fin n → R` into **any** total order `[LinearOrder R]`,
`solveGeneralizedLinearOrder` computes the exact minimum sum-of-dominant chain-partition cost in at
most `216 * n * (Nat.log 2 n + 1)` steps. -/
theorem thm_generalized_chain_partition_linearOrder [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {R : Type*} [LinearOrder R]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) {rk : Fin n → R} (hrk : Function.Injective rk)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr) :
    IsLeast { c : C | ∃ P : ChainPartition hT r w w₀ r, partitionDominantCost s rk P = c }
        (solveGeneralizedLinearOrder w w₀ s rk repr r).ret ∧
      (solveGeneralizedLinearOrder w w₀ s rk repr r).time ≤ 216 * n * (Nat.log 2 n + 1) := by
  obtain ⟨hord, hrk', ht_comp⟩ := compressRanks_spec (Fin.pos r) hrk
  set rk' := (compressRanks rk).ret
  have hdp := computeF_dp_eq_dpVal hT r hw0 w₀ hw s rk' hrepr
  have ht_alg := computeF_root_time_le hT r hw0 w₀ hw s rk' hrepr
  obtain ⟨hle, ⟨Popt, hPopt⟩⟩ := isLeast_dpVal_dominant hT r w w₀ hw s hrk' r
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨Popt, ?_⟩
    rw [← partitionDominantCost_congr_order s hrk hrk' hord Popt]
    exact hPopt.trans hdp.symm
  · rintro c ⟨P, rfl⟩
    rw [← partitionDominantCost_congr_order s hrk hrk' hord P]
    change (computeF w w₀ s rk' repr r (AlgState.init (Fin.pos r) W C ℤ)).ret.1.dp r ≤
      partitionDominantCost s rk' P
    rw [hdp]
    exact hle P
  · change (compressRanks rk).time +
        (computeF w w₀ s rk' repr r (AlgState.init (Fin.pos r) W C ℤ)).time ≤
        216 * n * (Nat.log 2 n + 1)
    set L := Nat.log 2 n + 1
    have hsum : 4 * n * L + 212 * n * L = 216 * n * L := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    omega

/-- Asymptotic `O(n log n)` time complexity of Theorem 2 (`thm:generalization`) across any family
of valid `n`-vertex instances over an arbitrary total order `[LinearOrder R]`. -/
theorem thm_generalized_isBigO [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {R : Type*} [LinearOrder R]
    (T : ∀ n, SimpleGraph (Fin (n + 1))) (hT : ∀ n, (T n).IsTree)
    (r : ∀ n, Fin (n + 1)) (w : ∀ n, Fin (n + 1) → W) (hw0 : ∀ n j, 0 ≤ w n j)
    (w₀ : ℕ → W) (hw : ∀ n u, w n u ≤ w₀ n) (s : ∀ n, Fin (n + 1) → C)
    (rk : ∀ n, Fin (n + 1) → R) (hrk : ∀ n, Function.Injective (rk n))
    (repr : ∀ n, RootedTreeRepr (n + 1)) (hrepr : ∀ n, IsRootedTreeRepr (hT n) (r n) (repr n)) :
    (fun m : ℕ ↦
        ((match m with
          | 0 => 0
          | n + 1 =>
              (solveGeneralizedLinearOrder (w n) (w₀ n) (s n) (rk n) (repr n) (r n)).time : ℕ) :
          ℝ))
      =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) * Real.log m) := by
  refine isBigO_mul_log_add_one 216 (fun m ↦ match m with
      | 0 => 0
      | n + 1 =>
          (solveGeneralizedLinearOrder (w n) (w₀ n) (s n) (rk n) (repr n) (r n)).time) fun m ↦ ?_
  cases m with
  | zero => simp
  | succ n =>
    exact (thm_generalized_chain_partition_linearOrder (hT n) (r n) (hw0 n) (w₀ n) (hw n)
      (s n) (hrk n) (hrepr n)).2

end Theorem2

/-! ### Non-degenerate intended-domain joint-hypothesis witness -/

section JointWitness

/-- Boolean adjacency predicate for the concrete branching 5-vertex tree on `Fin 5`
with edges `{0, 1}`, `{0, 2}`, `{1, 3}`, `{1, 4}`. -/
def witnessAdj (u v : Fin 5) : Bool :=
  (u == 0 && (v == 1 || v == 2)) || (v == 0 && (u == 1 || u == 2)) ||
  (u == 1 && (v == 3 || v == 4)) || (v == 1 && (u == 3 || u == 4))

/-- Concrete branching 5-vertex tree on `Fin 5` rooted at `0`, with edges `{0, 1}`, `{0, 2}`,
`{1, 3}`, `{1, 4}`. -/
def witnessTree : SimpleGraph (Fin 5) where
  Adj u v := witnessAdj u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Decidability of adjacency on `witnessTree`. -/
instance instDecidableRelWitnessTree : DecidableRel witnessTree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (witnessAdj u v = true))

/-- `witnessTree` is a genuine tree on 5 vertices. -/
theorem witnessTree_isTree : witnessTree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have hreach0 : ∀ x : Fin 5, witnessTree.Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by decide : witnessTree.Adj 0 1)
      · exact SimpleGraph.Adj.reachable (by decide : witnessTree.Adj 0 2)
      · exact (SimpleGraph.Adj.reachable (by decide : witnessTree.Adj 0 1)).trans
          (SimpleGraph.Adj.reachable (by decide : witnessTree.Adj 1 3))
      · exact (SimpleGraph.Adj.reachable (by decide : witnessTree.Adj 0 1)).trans
          (SimpleGraph.Adj.reachable (by decide : witnessTree.Adj 1 4))
    exact (hreach0 u).symm.trans (hreach0 v)
  · have hcard_e : Nat.card witnessTree.edgeSet = witnessTree.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hcard_v : Nat.card (Fin 5) = 5 := by simp
    have h4 : witnessTree.edgeFinset.card = 4 := by decide
    omega

/-- Concrete `RootedTreeRepr 5` of `(witnessTree, 0)`. -/
def witnessRepr : RootedTreeRepr 5 where
  children
    | ⟨0, _⟩ => [1, 2]
    | ⟨1, _⟩ => [3, 4]
    | _ => []
  parent
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 1

/-- Non-uniform positive vertex weights on `witnessTree`, with threshold `w₀ = 5`. -/
def witnessW : Fin 5 → ℤ := ![2, 2, 3, 2, 3]

/-- Non-monotone vertex costs with ties (`s 1 = s 4 = 2`, `s 1 < s 0 = 4 < s 2 = 5`). -/
def witnessS : Fin 5 → ℤ := ![4, 2, 5, 3, 2]

/-- Distinct vertex ranks differing from `witnessS` (`rk 0 = 3, rk 1 = 1, rk 2 = 4, rk 3 = 2,
rk 4 = 0`). -/
def witnessRk : Fin 5 → ℤ := ![3, 1, 4, 2, 0]

private theorem witness_isAncestor_0 (u : Fin 5) : witnessTree_isTree.IsAncestor 0 0 u :=
  witnessTree_isTree.isAncestor_root 0 u

private theorem witness_isChild_0_1 : witnessTree_isTree.IsChild 0 0 1 :=
  ⟨by decide, witness_isAncestor_0 1⟩

private theorem witness_isChild_0_2 : witnessTree_isTree.IsChild 0 0 2 :=
  ⟨by decide, witness_isAncestor_0 2⟩

private theorem witness_isChild_1_3 : witnessTree_isTree.IsChild 0 1 3 := by
  refine ⟨by decide, ?_⟩
  have h30 : (3 : Fin 5) ≠ 0 := by decide
  have hpar3 : witnessTree_isTree.treeParent 0 3 = 1 := by
    have hadj : witnessTree.Adj (witnessTree_isTree.treeParent 0 3) 3 :=
      (witnessTree_isTree.isChild_treeParent h30).adj
    generalize hp : witnessTree_isTree.treeParent 0 3 = p at hadj ⊢
    fin_cases p <;> first | rfl | exact absurd hadj (by decide)
  rw [← hpar3]
  exact witnessTree_isTree.treeParent_isAncestor h30

private theorem witness_isChild_1_4 : witnessTree_isTree.IsChild 0 1 4 := by
  refine ⟨by decide, ?_⟩
  have h40 : (4 : Fin 5) ≠ 0 := by decide
  have hpar4 : witnessTree_isTree.treeParent 0 4 = 1 := by
    have hadj : witnessTree.Adj (witnessTree_isTree.treeParent 0 4) 4 :=
      (witnessTree_isTree.isChild_treeParent h40).adj
    generalize hp : witnessTree_isTree.treeParent 0 4 = p at hadj ⊢
    fin_cases p <;> first | rfl | exact absurd hadj (by decide)
  rw [← hpar4]
  exact witnessTree_isTree.treeParent_isAncestor h40

/-- `witnessRepr` faithfully represents `(witnessTree, witnessTree_isTree, 0)`. -/
theorem witnessRepr_valid : IsRootedTreeRepr witnessTree_isTree 0 witnessRepr := by
  have hp1 : witnessTree_isTree.treeParent 0 1 = 0 :=
    witnessTree_isTree.isAncestor_treeParent_of_isChild witness_isChild_0_1
  have hp2 : witnessTree_isTree.treeParent 0 2 = 0 :=
    witnessTree_isTree.isAncestor_treeParent_of_isChild witness_isChild_0_2
  have hp3 : witnessTree_isTree.treeParent 0 3 = 1 :=
    witnessTree_isTree.isAncestor_treeParent_of_isChild witness_isChild_1_3
  have hp4 : witnessTree_isTree.treeParent 0 4 = 1 :=
    witnessTree_isTree.isAncestor_treeParent_of_isChild witness_isChild_1_4
  refine ⟨?_, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro v c
    constructor
    · intro hc
      fin_cases v <;> fin_cases c <;> dsimp only at hc ⊢ <;>
        first
        | exact witness_isChild_0_1
        | exact witness_isChild_0_2
        | exact witness_isChild_1_3
        | exact witness_isChild_1_4
        | exact absurd hc (by decide)
    · intro hc
      have hne : c ≠ 0 := hc.ne_root
      have hpar : witnessTree_isTree.treeParent 0 c = v :=
        witnessTree_isTree.isAncestor_treeParent_of_isChild hc
      fin_cases c <;> dsimp only at hne hpar ⊢
      · exact (hne rfl).elim
      · change witnessTree_isTree.treeParent 0 1 = v at hpar; rw [hp1] at hpar; subst v; decide
      · change witnessTree_isTree.treeParent 0 2 = v at hpar; rw [hp2] at hpar; subst v; decide
      · change witnessTree_isTree.treeParent 0 3 = v at hpar; rw [hp3] at hpar; subst v; decide
      · change witnessTree_isTree.treeParent 0 4 = v at hpar; rw [hp4] at hpar; subst v; decide
  · intro v hv
    fin_cases v <;> dsimp only at hv ⊢
    · exact (hv rfl).elim
    · exact hp1.symm
    · exact hp2.symm
    · exact hp3.symm
    · exact hp4.symm

/-- **Non-degenerate intended-domain joint-hypothesis witness**: the branching 5-vertex tree
`(witnessTree, 0)` with non-uniform positive weights `witnessW`, threshold `5`, non-monotone costs
`witnessS` (with ties), and distinct ranks `witnessRk` simultaneously satisfies all hypotheses of
Theorems 1–2 and exhibits both a genuine window exit (`3 ∈ win_1 \ win_0`) and a genuine loss of
rank-maximality inside the window (`1 ∈ (win*_1 ∩ win_0) \ win*_0`). -/
theorem nondegenerate_joint_witness :
    (∀ j, 0 ≤ witnessW j) ∧
    (∀ u, witnessW u ≤ (5 : ℤ)) ∧
    Function.Injective witnessRk ∧
    IsRootedTreeRepr witnessTree_isTree 0 witnessRepr ∧
    ((3 : Fin 5) ∈ window witnessTree_isTree 0 witnessW 5 1 ∧
      (3 : Fin 5) ∉ window witnessTree_isTree 0 witnessW 5 0) ∧
    ((1 : Fin 5) ∈ winStar witnessTree_isTree 0 witnessW 5 witnessS 1 ∩
        window witnessTree_isTree 0 witnessW 5 0 ∧
      (1 : Fin 5) ∉ winStar witnessTree_isTree 0 witnessW 5 witnessS 0) ∧
    IsLeast { c : ℤ | ∃ P : ChainPartition witnessTree_isTree 0 witnessW 5 0,
        partitionMaxCost witnessS P = c }
      (solveSumOfMax witnessW 5 witnessS witnessRepr 0).ret ∧
    IsLeast { c : ℤ | ∃ P : ChainPartition witnessTree_isTree 0 witnessW 5 0,
        partitionDominantCost witnessS witnessRk P = c }
      (solveGeneralizedLinearOrder witnessW 5 witnessS witnessRk witnessRepr 0).ret := by
  have hw0 : ∀ j, 0 ≤ witnessW j := by intro j; fin_cases j <;> decide
  have hw : ∀ u, witnessW u ≤ (5 : ℤ) := by intro u; fin_cases u <;> decide
  have hrk : Function.Injective witnessRk := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [witnessRk]
  have h3_w1 : (3 : Fin 5) ∈ window witnessTree_isTree 0 witnessW 5 1 := by
    refine mem_window.mpr ⟨witness_isChild_1_3.isAncestor, ?_⟩
    rw [chainWeight_child witnessTree_isTree witnessW witness_isChild_1_3
      (witnessTree_isTree.isAncestor_refl 0 3), chainWeight_self]
    decide
  have h3_nw0 : (3 : Fin 5) ∉ window witnessTree_isTree 0 witnessW 5 0 := by
    intro hmem
    have hle := (mem_window.mp hmem).2
    rw [chainWeight_child witnessTree_isTree witnessW witness_isChild_0_1
        witness_isChild_1_3.isAncestor,
      chainWeight_child witnessTree_isTree witnessW witness_isChild_1_3
        (witnessTree_isTree.isAncestor_refl 0 3),
      chainWeight_self] at hle
    have : witnessW 0 + (witnessW 1 + witnessW 3) = 6 := by decide
    omega
  have h1_w0 : (1 : Fin 5) ∈ window witnessTree_isTree 0 witnessW 5 0 := by
    refine mem_window.mpr ⟨witness_isChild_0_1.isAncestor, ?_⟩
    rw [chainWeight_child witnessTree_isTree witnessW witness_isChild_0_1
      (witnessTree_isTree.isAncestor_refl 0 1), chainWeight_self]
    decide
  have h1_nst0 : (1 : Fin 5) ∉ winStar witnessTree_isTree 0 witnessW 5 witnessS 0 := by
    intro hmem
    have hmax := (mem_winStar.mp hmem).2
    have hlt := hmax.lt_of_mem_properChain (mem_properChainVertices.mpr
      ⟨by decide, witnessTree_isTree.isAncestor_refl 0 0, witness_isChild_0_1.isAncestor⟩)
    have : witnessS 0 = 4 ∧ witnessS 1 = 2 := by decide
    omega
  refine ⟨hw0, hw, hrk, witnessRepr_valid, ⟨h3_w1, h3_nw0⟩,
    ⟨Finset.mem_inter.mpr ⟨self_mem_winStar (hw 1), h1_w0⟩, h1_nst0⟩,
    (thm_sumOfMax_chain_partition witnessTree_isTree 0 hw0 5 hw witnessS witnessRepr_valid).1,
    (thm_generalized_chain_partition_linearOrder witnessTree_isTree 0 hw0 5 hw witnessS hrk
      witnessRepr_valid).1⟩

end JointWitness

end Papers.arxiv_2503_11526
