module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kord Eickmeyer, Georg Schindling, "Deciding
   Sparseness of Regular Languages of Finite Trees and Infinite Words", arXiv:2507.03465,
   https://arxiv.org/abs/2507.03465. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03465.TreeDefs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Infinite Monkey Theorem for Binary Trees

This module proves Theorem 3.1 (`thm:monkey:trees`, `main.tex:522-628`) of Eickmeyer and
Schindling, *Deciding Sparseness of Regular Languages of Finite Trees and Infinite Words*
(`arXiv:2507.03465`): for every nonempty `Σ`-labelled binary tree `S`, the probability that a
uniform random `n`-node tree contains `S` as a subtree converges to `1` as `n → ∞`.

Rather than invoking complex-analytic singularity transfer, we directly analyze the exact
generating-function quadratic `|Σ| z f(z)^2 - f(z) + (1 - z^m) = 0` on the real line at a radius
`r > 1 / (4 |Σ|)` using the telescoping Catalan identity, bounding the `S`-avoiding tree count
`a_n ≤ M r^{-n}` and comparing against the elementary lower bound `C_n ≥ 4^n / ((n+1)(2n+1))`.

## Main results

* `Papers.arxiv_2507_03465.thm_monkey_trees`: Theorem 3.1 (`thm:monkey:trees`) of the paper.
-/

public section

namespace Papers.arxiv_2507_03465

open Filter Finset Set
open scoped Topology

/-! ### Elementary Catalan Identities and Bounds -/

private theorem catalan_div_four_pow_eq (n : ℕ) :
    (catalan n : ℝ) / (4 : ℝ) ^ n =
      2 * ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n -
        (Nat.centralBinom (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1)) := by
  have h1 : ((n + 1 : ℕ) : ℝ) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h2 : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h4n : ((4 : ℝ) ^ n) ≠ 0 := by positivity
  push_cast at h1 h2
  rw [pow_succ]
  field_simp [h4n, hn1]
  nlinarith

private theorem sum_catalan_div_four_pow (m : ℕ) :
    ∑ n ∈ Finset.range m, (catalan n : ℝ) / (4 : ℝ) ^ n =
      2 - 2 * ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) := by
  have hsum :
      ∑ n ∈ Finset.range m, (catalan n : ℝ) / (4 : ℝ) ^ n =
        2 * ∑ n ∈ Finset.range m,
          ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n -
            (Nat.centralBinom (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => catalan_div_four_pow_eq n
  rw [hsum, Finset.sum_range_sub' (fun n => (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n) m]
  simp only [Nat.centralBinom_zero, Nat.cast_one, pow_zero, div_one]
  ring

private theorem two_pow_le_centralBinom (m : ℕ) : 2 ^ m ≤ Nat.centralBinom m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have hmul : (m + 1) * 2 ^ (m + 1) ≤ (m + 1) * Nat.centralBinom (m + 1) := by
      rw [h, pow_succ]
      have h1 : 2 * (m + 1) ≤ 2 * (2 * m + 1) := by omega
      calc
        (m + 1) * (2 ^ m * 2) = 2 * (m + 1) * 2 ^ m := by ring
        _ ≤ 2 * (2 * m + 1) * Nat.centralBinom m := Nat.mul_le_mul h1 ih
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos m)

private theorem two_pow_lt_centralBinom {m : ℕ} (hm : 2 ≤ m) :
    2 ^ m < Nat.centralBinom m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      decide
    · have hm2 : 2 ≤ m := by omega
      have h := Nat.succ_mul_centralBinom_succ m
      have hmul : (m + 1) * 2 ^ (m + 1) < (m + 1) * Nat.centralBinom (m + 1) := by
        rw [h, pow_succ]
        have h1 : 2 * (m + 1) ≤ 2 * (2 * m + 1) := by omega
        calc
          (m + 1) * (2 ^ m * 2) = 2 * (m + 1) * 2 ^ m := by ring
          _ < 2 * (m + 1) * Nat.centralBinom m :=
            Nat.mul_lt_mul_of_pos_left (ih hm2) (by omega)
          _ ≤ 2 * (2 * m + 1) * Nat.centralBinom m :=
            Nat.mul_le_mul_right _ h1
      exact Nat.lt_of_mul_lt_mul_left hmul

private theorem four_pow_le_mul_catalan (n : ℕ) :
    4 ^ n ≤ (n + 1) * (2 * n + 1) * catalan n := by
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k = 4 ^ n := by
    rw [Nat.sum_range_choose, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
  have hle : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k ≤
      (2 * n + 1) * Nat.centralBinom n := by
    calc
      ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k
        ≤ ∑ _k ∈ Finset.range (2 * n + 1), Nat.centralBinom n := by
          refine Finset.sum_le_sum fun k _ => ?_
          simpa [Nat.centralBinom, Nat.mul_div_cancel_left n (by decide : 0 < 2)] using
            Nat.choose_le_middle k (2 * n)
      _ = (2 * n + 1) * Nat.centralBinom n := by simp
  rw [hsum, ← succ_mul_catalan_eq_centralBinom] at hle
  linarith

/-! ### Counting Trees Avoiding a Fixed Subtree -/

private noncomputable def avoidCount {α : Type*} [Fintype α]
    (S : BinaryTree α) (n : ℕ) : ℕ :=
  (@Finset.filter _ (fun T => ¬ IsSubtree S T) (Classical.decPred _)
    (labelledTreesOfSize α n)).card

private theorem avoidCount_eq {α : Type*} [Fintype α] (S : BinaryTree α) (n : ℕ)
    [DecidablePred (fun T => ¬ IsSubtree S T)] :
    avoidCount S n = ((labelledTreesOfSize α n).filter (fun T => ¬ IsSubtree S T)).card := by
  unfold avoidCount
  congr 1
  apply Finset.filter_congr_decidable

private theorem avoidCount_zero {α : Type*} [Fintype α] {S : BinaryTree α} (hS : S ≠ .nil) :
    avoidCount S 0 = 1 := by
  classical
  rw [avoidCount_eq, labelledTreesOfSize_zero, Finset.filter_singleton]
  simp [isSubtree_nil_iff, hS]

private theorem avoidCount_eq_all_of_lt {α : Type*} [Fintype α] {S : BinaryTree α} {n : ℕ}
    (hn : n < S.numNodes) :
    avoidCount S n = catalan n * (Fintype.card α) ^ n := by
  classical
  rw [avoidCount_eq, ← card_labelledTreesOfSize α n]
  congr 1
  rw [Finset.filter_eq_self]
  intro T hT hsub
  have hle := isSubtree_numNodes_le hsub
  rw [mem_labelledTreesOfSize.mp hT] at hle
  omega

private theorem avoidCount_step {α : Type*} [Fintype α] {S : BinaryTree α} (n : ℕ) :
    avoidCount S (n + 1) + (if n + 1 = S.numNodes then 1 else 0) =
      Fintype.card α *
        ∑ ij ∈ Finset.antidiagonal n, avoidCount S ij.1 * avoidCount S ij.2 := by
  classical
  let A : ℕ → Finset (BinaryTree α) :=
    fun k => (labelledTreesOfSize α k).filter (fun T => ¬ IsSubtree S T)
  have hA_card : ∀ k, avoidCount S k = (A k).card := fun k => avoidCount_eq S k
  let B : Finset (BinaryTree α) :=
    (Finset.antidiagonal n).biUnion fun ij =>
      ((Finset.univ : Finset α) ×ˢ (A ij.1 ×ˢ A ij.2)).image
        fun x => BinaryTree.node x.1 x.2.1 x.2.2
  have hB_card : B.card = Fintype.card α *
      ∑ ij ∈ Finset.antidiagonal n, avoidCount S ij.1 * avoidCount S ij.2 := by
    rw [Finset.card_biUnion, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun ij _ => ?_
      rw [Finset.card_image_of_injective]
      · simp [Finset.card_product, hA_card]
      · rintro ⟨a₁, l₁, r₁⟩ ⟨a₂, l₂, r₂⟩ h
        simp only [BinaryTree.node.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rfl
    · intro ij₁ h₁ ij₂ h₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_filter, mem_labelledTreesOfSize, Prod.exists, A] at ht₁ ht₂
      rcases ht₁ with ⟨a₁, l₁, r₁, ⟨⟨hl₁, _⟩, ⟨hr₁, _⟩⟩, rfl⟩
      rcases ht₂ with ⟨a₂, l₂, r₂, ⟨⟨hl₂, _⟩, ⟨hr₂, _⟩⟩, hEq⟩
      simp only [BinaryTree.node.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact hne (Prod.ext (hl₁.symm.trans hl₂) (hr₁.symm.trans hr₂))
  have hB_mem : ∀ t : BinaryTree α, t ∈ B ↔
      t.numNodes = n + 1 ∧ ¬ IsSubtree S t.left ∧ ¬ IsSubtree S t.right := by
    intro t
    cases t with
    | nil => simp [B]
    | node a l r =>
      simp only [B, A, Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
        mem_labelledTreesOfSize, Prod.exists, BinaryTree.node.injEq, BinaryTree.numNodes,
        BinaryTree.left, BinaryTree.right]
      constructor
      · rintro ⟨i, j, hij, a', l', r', ⟨⟨hl', hnl⟩, ⟨hr', hnr⟩⟩, rfl, rfl, rfl⟩
        exact ⟨by omega, hnl, hnr⟩
      · rintro ⟨hsz, hnl, hnr⟩
        exact ⟨l.numNodes, r.numNodes, by omega, a, l, r, ⟨⟨rfl, hnl⟩, ⟨rfl, hnr⟩⟩, rfl, rfl, rfl⟩
  have hA_eq : A (n + 1) = B.erase S := by
    ext t
    simp only [A, Finset.mem_filter, mem_labelledTreesOfSize, Finset.mem_erase, hB_mem]
    cases t with
    | nil => simp
    | node a l r =>
      simp only [BinaryTree.left, BinaryTree.right, isSubtree_node_iff, not_or]
      constructor
      · rintro ⟨hsz, hne, hnl, hnr⟩
        exact ⟨fun h => hne h.symm, hsz, hnl, hnr⟩
      · rintro ⟨hne, hsz, hnl, hnr⟩
        exact ⟨hsz, fun h => hne h.symm, hnl, hnr⟩
  rw [hA_card (n + 1), hA_eq, ← hB_card]
  split_ifs with hEq
  · have hSinB : S ∈ B := by
      rw [hB_mem]
      cases hS : S with
      | nil => simp [hS] at hEq
      | node a l r =>
        refine ⟨by rw [← hS]; exact hEq.symm, ?_, ?_⟩
        · intro hsub
          have := isSubtree_numNodes_le hsub
          simp [BinaryTree.numNodes] at this
        · intro hsub
          have := isSubtree_numNodes_le hsub
          simp [BinaryTree.numNodes] at this
    exact Finset.card_erase_add_one hSinB
  · have hSnotB : S ∉ B := by
      rw [hB_mem]
      rintro ⟨hsz, _, _⟩
      exact hEq hsz.symm
    rw [Finset.erase_eq_of_notMem hSnotB, Nat.add_zero]

private noncomputable def partialSum {α : Type*} [Fintype α]
    (S : BinaryTree α) (N : ℕ) (r : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (avoidCount S n : ℝ) * r ^ n

private theorem partialSum_step_le {α : Type*} [Fintype α]
    {S : BinaryTree α} (hS : S ≠ .nil) {N : ℕ} (hN : S.numNodes ≤ N + 1)
    {r : ℝ} (hr : 0 ≤ r) :
    partialSum S (N + 1) r ≤
      1 - r ^ S.numNodes + (Fintype.card α : ℝ) * r * (partialSum S N r) ^ 2 := by
  have hm_pos : 0 < S.numNodes := numNodes_pos_iff.mpr hS
  have hsplit : partialSum S (N + 1) r =
      1 + ∑ n ∈ Finset.range (N + 1), (avoidCount S (n + 1) : ℝ) * r ^ (n + 1) := by
    unfold partialSum
    rw [Finset.sum_range_succ', avoidCount_zero hS]
    simp [add_comm]
  have hshift :
      ∑ n ∈ Finset.range (N + 1), (avoidCount S (n + 1) : ℝ) * r ^ (n + 1) + r ^ S.numNodes =
        (Fintype.card α : ℝ) * r *
          ∑ n ∈ Finset.range (N + 1),
            (∑ ij ∈ Finset.antidiagonal n,
              ((avoidCount S ij.1 : ℝ) * r ^ ij.1) * ((avoidCount S ij.2 : ℝ) * r ^ ij.2)) := by
    have hmem : S.numNodes - 1 ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range]; omega
    have hind : r ^ S.numNodes =
        ∑ n ∈ Finset.range (N + 1), (if n + 1 = S.numNodes then 1 else (0 : ℝ)) * r ^ (n + 1) := by
      rw [Finset.sum_eq_single (S.numNodes - 1)]
      · have hsub : S.numNodes - 1 + 1 = S.numNodes := by omega
        simp [hsub]
      · intro n _ hne
        have : n + 1 ≠ S.numNodes := by omega
        simp [this]
      · intro hnot
        exact absurd hmem hnot
    rw [hind, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← add_mul]
    have hstepR : (avoidCount S (n + 1) : ℝ) + (if n + 1 = S.numNodes then 1 else (0 : ℝ)) =
        (Fintype.card α : ℝ) *
          ∑ ij ∈ Finset.antidiagonal n, (avoidCount S ij.1 : ℝ) * (avoidCount S ij.2 : ℝ) := by
      have h := avoidCount_step (S := S) n
      have hcast : ((avoidCount S (n + 1) + (if n + 1 = S.numNodes then 1 else 0) : ℕ) : ℝ) =
          ((Fintype.card α *
            ∑ ij ∈ Finset.antidiagonal n, avoidCount S ij.1 * avoidCount S ij.2 : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hcast
      simpa using hcast
    rw [hstepR, mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    rw [pow_succ, ← hij_eq, pow_add]
    ring
  have hconv_le :
      ∑ n ∈ Finset.range (N + 1),
        (∑ ij ∈ Finset.antidiagonal n,
          ((avoidCount S ij.1 : ℝ) * r ^ ij.1) * ((avoidCount S ij.2 : ℝ) * r ^ ij.2)) ≤
      (partialSum S N r) ^ 2 := by
    let f : ℕ → ℝ := fun k => (avoidCount S k : ℝ) * r ^ k
    have hf_nonneg : ∀ k, 0 ≤ f k := fun k => by positivity
    rw [sq, partialSum, Finset.sum_mul_sum]
    have hsub : (Finset.range (N + 1)).biUnion Finset.antidiagonal ⊆
        Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
      intro ij hij
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
        Finset.mem_product] at hij ⊢
      rcases hij with ⟨n, hn, hsum⟩
      omega
    have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) Finset.antidiagonal := by
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.mem_antidiagonal] at h1 h2
      exact hab (h1.symm.trans h2)
    rw [← Finset.sum_biUnion hdisj, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun ij _ _ =>
      mul_nonneg (hf_nonneg ij.1) (hf_nonneg ij.2)
  have hcoef : 0 ≤ (Fintype.card α : ℝ) * r := by positivity
  linarith [mul_le_mul_of_nonneg_left hconv_le hcoef]

private theorem avoidCount_exponential_bound {α : Type*} [Fintype α] [Nonempty α]
    {S : BinaryTree α} (hS : S ≠ .nil) (hcase : 1 < Fintype.card α ∨ 2 ≤ S.numNodes) :
    ∃ r M : ℝ, 1 / (4 * (Fintype.card α : ℝ)) < r ∧ 0 < M ∧
      ∀ n : ℕ, (avoidCount S n : ℝ) * r ^ n ≤ M := by
  set σ : ℝ := (Fintype.card α : ℝ)
  have hσ_pos : 0 < σ := Nat.cast_pos.mpr Fintype.card_pos
  set m : ℕ := S.numNodes
  have hm_pos : 0 < m := numNodes_pos_iff.mpr hS
  set x₀ : ℝ := 1 / (4 * σ)
  have hx₀_pos : 0 < x₀ := by positivity
  let p : ℝ → ℝ := fun x => 1 - 4 * σ * x + 4 * σ * x ^ (m + 1)
  let Mfun : ℝ → ℝ := fun x => (1 - Real.sqrt (p x)) / (2 * σ * x)
  have hpx₀ : p x₀ = 1 / (4 * σ) ^ m := by
    have h4σ_ne : 4 * σ ≠ 0 := by positivity
    have h4σ_eq : 4 * σ * x₀ = 1 := by
      simp only [x₀]
      field_simp [h4σ_ne]
    simp only [p, pow_succ', ← mul_assoc, h4σ_eq, one_mul, sub_self, zero_add]
    simp only [x₀, one_div, inv_pow]
  have hpx₀_pos : 0 < p x₀ := by
    rw [hpx₀]; positivity
  have hcb_pos : (0 : ℝ) < (Nat.centralBinom m : ℝ) :=
    Nat.cast_pos.mpr (Nat.centralBinom_pos m)
  have hsqrt_lt : Real.sqrt (p x₀) < (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by
    rw [Real.sqrt_lt' (by positivity), hpx₀]
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4pow : ((4 : ℝ) ^ m) ^ 2 = (16 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4σ : (4 * σ) ^ m = (4 : ℝ) ^ m * σ ^ m := mul_pow 4 σ m
    have hnat : (2 ^ m) ^ 2 < (Nat.centralBinom m) ^ 2 * (Fintype.card α) ^ m := by
      rcases hcase with hσ2 | hm2
      · have hcb := two_pow_le_centralBinom m
        have hsq : (2 ^ m) ^ 2 ≤ (Nat.centralBinom m) ^ 2 := Nat.pow_le_pow_left hcb 2
        have hpow_gt : 1 < (Fintype.card α) ^ m :=
          one_lt_pow₀ hσ2 (Nat.ne_of_gt hm_pos)
        calc
          (2 ^ m) ^ 2 = (2 ^ m) ^ 2 * 1 := (Nat.mul_one _).symm
          _ < (2 ^ m) ^ 2 * (Fintype.card α) ^ m :=
            Nat.mul_lt_mul_of_pos_left hpow_gt (by positivity)
          _ ≤ (Nat.centralBinom m) ^ 2 * (Fintype.card α) ^ m :=
            Nat.mul_le_mul_right _ hsq
      · have hcb := two_pow_lt_centralBinom hm2
        have hsq : (2 ^ m) ^ 2 < (Nat.centralBinom m) ^ 2 :=
          Nat.pow_lt_pow_left hcb (by decide)
        have hpow_pos : 1 ≤ (Fintype.card α) ^ m :=
          Nat.one_le_pow m _ Fintype.card_pos
        calc
          (2 ^ m) ^ 2 = (2 ^ m) ^ 2 * 1 := (Nat.mul_one _).symm
          _ < (Nat.centralBinom m) ^ 2 * 1 := by omega
          _ ≤ (Nat.centralBinom m) ^ 2 * (Fintype.card α) ^ m :=
            Nat.mul_le_mul_left _ hpow_pos
    have hreal : ((4 : ℝ) ^ m) < (Nat.centralBinom m : ℝ) ^ 2 * σ ^ m := by
      have hcast : (((2 ^ m) ^ 2 : ℕ) : ℝ) <
          (((Nat.centralBinom m) ^ 2 * (Fintype.card α) ^ m : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have h24 : (((2 ^ m) ^ 2 : ℕ) : ℝ) = (4 : ℝ) ^ m := by
        push_cast
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h24] at hcast
      push_cast at hcast
      exact hcast
    rw [one_mul, h4σ]
    have h4m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    calc
      ((4 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m * (4 : ℝ) ^ m := sq _
      _ < (4 : ℝ) ^ m * ((Nat.centralBinom m : ℝ) ^ 2 * σ ^ m) :=
        mul_lt_mul_of_pos_left hreal h4m_pos
      _ = (Nat.centralBinom m : ℝ) ^ 2 * ((4 : ℝ) ^ m * σ ^ m) := by ring
  have hP_x₀ : partialSum S (m - 1) x₀ = 2 - 2 * ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) := by
    unfold partialSum
    have hsub : m - 1 + 1 = m := by omega
    rw [hsub, ← sum_catalan_div_four_pow m]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [avoidCount_eq_all_of_lt hn]
    push_cast
    simp only [x₀, σ, one_div, inv_pow, mul_pow]
    have hσn : (Fintype.card α : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hσn]
  have hM_x₀ : Mfun x₀ = 2 - 2 * Real.sqrt (p x₀) := by
    simp only [Mfun, x₀]
    have hσne : σ ≠ 0 := hσ_pos.ne'
    field_simp [hσne]
    ring
  have hlt_x₀ : partialSum S (m - 1) x₀ < Mfun x₀ := by
    rw [hP_x₀, hM_x₀]
    linarith
  have hp_cont : ContinuousAt p x₀ := by
    unfold p
    fun_prop
  have hM_cont : ContinuousAt Mfun x₀ := by
    unfold Mfun
    have hden : 2 * σ * x₀ ≠ 0 := by positivity
    exact ((continuousAt_const.sub (Real.continuous_sqrt.continuousAt.comp hp_cont)).div
      (continuousAt_const.mul continuousAt_id) hden)
  have hP_cont : ContinuousAt (fun x => partialSum S (m - 1) x) x₀ := by
    unfold partialSum
    fun_prop
  have hev1 : ∀ᶠ x in 𝓝 x₀, 0 < p x := hp_cont.eventually (Ioi_mem_nhds hpx₀_pos)
  have hev2 : ∀ᶠ x in 𝓝 x₀, partialSum S (m - 1) x < Mfun x :=
    (hM_cont.sub hP_cont).eventually (Ioi_mem_nhds (sub_pos.mpr hlt_x₀)) |>.mono
      fun x hx => sub_pos.mp hx
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  set r : ℝ := x₀ + δ / 2 with hr_def
  have hr_gt : x₀ < r := by rw [hr_def]; linarith
  have hr_pos : 0 < r := hx₀_pos.trans hr_gt
  have hr_dist : dist r x₀ < δ := by
    rw [Real.dist_eq, hr_def]
    have : x₀ + δ / 2 - x₀ = δ / 2 := by ring
    rw [this, abs_of_pos (half_pos hδ_pos)]
    linarith
  obtain ⟨hpr_pos, hPr_lt⟩ := hδ hr_dist
  set M : ℝ := Mfun r
  have hM_eq : 1 - r ^ m + σ * r * M ^ 2 = M := by
    have hden : 2 * σ * r ≠ 0 := by positivity
    have hsq : (1 - 2 * σ * r * M) ^ 2 = p r := by
      have h1 : 2 * σ * r * M = 1 - Real.sqrt (p r) := by
        simp only [M, Mfun]
        field_simp [hden]
      rw [h1]
      have h2 : 1 - (1 - Real.sqrt (p r)) = Real.sqrt (p r) := by ring
      rw [h2, Real.sq_sqrt hpr_pos.le]
    have hpow : r ^ (m + 1) = r ^ m * r := pow_succ r m
    have hdiff : 4 * σ * r * (1 - r ^ m + σ * r * M ^ 2 - M) = 0 := by
      simp only [p] at hsq
      rw [hpow] at hsq
      nlinarith
    have h4σr : 4 * σ * r ≠ 0 := by positivity
    linarith [(mul_eq_zero.mp hdiff).resolve_left h4σr]
  have hP_le : ∀ N : ℕ, m - 1 ≤ N → partialSum S N r ≤ M := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact hPr_lt.le
    | succ k hk ih =>
      have hstep := partialSum_step_le hS (by omega : m ≤ k + 1) hr_pos.le
      have hP_nonneg : 0 ≤ partialSum S k r :=
        Finset.sum_nonneg fun n _ => by positivity
      have hM_nonneg : 0 ≤ M := hP_nonneg.trans ih
      have hsq_le : (partialSum S k r) ^ 2 ≤ M ^ 2 := by
        nlinarith
      calc
        partialSum S (k + 1) r ≤ 1 - r ^ m + σ * r * (partialSum S k r) ^ 2 := hstep
        _ ≤ 1 - r ^ m + σ * r * M ^ 2 := by
          gcongr
        _ = M := hM_eq
  have hM_pos : 0 < M := by
    have h0 : (1 : ℝ) ≤ partialSum S (m - 1) r := by
      unfold partialSum
      have hmem : 0 ∈ Finset.range (m - 1 + 1) := by rw [Finset.mem_range]; omega
      calc
        (1 : ℝ) = (avoidCount S 0 : ℝ) * r ^ 0 := by simp [avoidCount_zero hS]
        _ ≤ ∑ n ∈ Finset.range (m - 1 + 1), (avoidCount S n : ℝ) * r ^ n :=
          Finset.single_le_sum (f := fun n => (avoidCount S n : ℝ) * r ^ n)
            (fun n _ => by positivity) hmem
    linarith
  refine ⟨r, M, hr_gt, hM_pos, fun n => ?_⟩
  have hN : m - 1 ≤ max n (m - 1) := le_max_right _ _
  have hmem : n ∈ Finset.range (max n (m - 1) + 1) := by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (le_max_left _ _)
  calc
    (avoidCount S n : ℝ) * r ^ n
      ≤ partialSum S (max n (m - 1)) r := by
        unfold partialSum
        exact Finset.single_le_sum (f := fun k => (avoidCount S k : ℝ) * r ^ k)
          (fun k _ => by positivity) hmem
    _ ≤ M := hP_le _ hN

/-- **Theorem 3.1** (`thm:monkey:trees`, `main.tex:522-526`): for every nonempty `Σ`-labelled
binary tree `S`, the asymptotic density of trees containing `S` as a subtree is `1`. -/
theorem thm_monkey_trees {α : Type*} [Fintype α] [Nonempty α]
    {S : BinaryTree α} (hS : S ≠ .nil) :
    HasAsymptoticDensity { T : BinaryTree α | IsSubtree S T } 1 := by
  rw [hasAsymptoticDensity_one_iff_compl_sparse, isSparseTreeLang_iff, hasAsymptoticDensity_iff]
  have hcompl_eq : ∀ n, probTree n { T : BinaryTree α | IsSubtree S T }ᶜ =
      (avoidCount S n : ℝ) / ((catalan n : ℝ) * (Fintype.card α : ℝ) ^ n) := by
    intro n
    classical
    rw [probTree_eq_card_div, avoidCount_eq]
    congr 2
  simp_rw [hcompl_eq]
  by_cases hcase : 1 < Fintype.card α ∨ 2 ≤ S.numNodes
  · obtain ⟨r, M, hr_gt, hM_pos, hbound⟩ := avoidCount_exponential_bound hS hcase
    set σ : ℝ := (Fintype.card α : ℝ)
    have hσ_pos : 0 < σ := Nat.cast_pos.mpr Fintype.card_pos
    have hr_pos : 0 < r := (by positivity : (0 : ℝ) < 1 / (4 * σ)).trans hr_gt
    set q : ℝ := 1 / (4 * σ * r)
    have hq_nonneg : 0 ≤ q := by positivity
    have hq_lt_one : q < 1 := by
      simp only [q]
      rw [div_lt_one (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hr_gt (by positivity : (0 : ℝ) < 4 * σ)
      have h4σ : 4 * σ ≠ 0 := by positivity
      have h1 : 4 * σ * (1 / (4 * σ)) = 1 := by field_simp [h4σ]
      linarith
    have hle : ∀ n : ℕ,
        (avoidCount S n : ℝ) / ((catalan n : ℝ) * σ ^ n) ≤
          M * (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) * q ^ n := by
      intro n
      have hcat_pos : (0 : ℝ) < catalan n := Nat.cast_pos.mpr (catalan_pos n)
      have h4_le : (4 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by
        have h := four_pow_le_mul_catalan n
        have hcast : ((4 ^ n : ℕ) : ℝ) ≤ (((n + 1) * (2 * n + 1) * catalan n : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at hcast
        exact hcast
      have havoid : (avoidCount S n : ℝ) ≤ M / r ^ n := by
        rw [le_div_iff₀ (pow_pos hr_pos n)]
        exact hbound n
      have hq_pow : q ^ n = 1 / ((4 : ℝ) ^ n * σ ^ n * r ^ n) := by
        simp only [q, one_div, inv_pow, mul_pow]
      rw [hq_pow]
      rw [div_le_iff₀ (by positivity)]
      have hden_pos : (0 : ℝ) < (4 : ℝ) ^ n * σ ^ n * r ^ n := by positivity
      calc
        (avoidCount S n : ℝ)
          ≤ M / r ^ n := havoid
        _ = M * (4 : ℝ) ^ n * σ ^ n / ((4 : ℝ) ^ n * σ ^ n * r ^ n) := by
            have h4σn : (4 : ℝ) ^ n * σ ^ n ≠ 0 := by positivity
            have hrn : r ^ n ≠ 0 := by positivity
            field_simp [h4σn, hrn]
        _ ≤ M * (((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (catalan n : ℝ)) * σ ^ n /
              ((4 : ℝ) ^ n * σ ^ n * r ^ n) := by
            gcongr
        _ = M * (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) *
              (1 / ((4 : ℝ) ^ n * σ ^ n * r ^ n)) * ((catalan n : ℝ) * σ ^ n) := by
            ring
    have htendsto_poly :
        Tendsto (fun n : ℕ => M * (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) * q ^ n) atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ => q ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 * q ^ n) atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one 1 hq_nonneg hq_lt_one
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * q ^ n) atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one 2 hq_nonneg hq_lt_one
      have hcomb :
          Tendsto (fun n : ℕ =>
            M * (2 * ((n : ℝ) ^ 2 * q ^ n) + 3 * ((n : ℝ) ^ 1 * q ^ n) + q ^ n))
            atTop (nhds (M * (2 * 0 + 3 * 0 + 0))) :=
        ((h2.const_mul 2).add (h1.const_mul 3)).add h0 |>.const_mul M
      simp only [mul_zero, add_zero] at hcomb
      refine hcomb.congr fun n => ?_
      ring
    exact squeeze_zero (fun n => by positivity) hle htendsto_poly
  · -- Remaining degenerate case: `|Σ| = 1` and `|S| = 1`, where every nonempty tree has a leaf
    -- equal to `S`.
    have hcard1 : Fintype.card α = 1 := by
      have := Fintype.card_pos (α := α)
      omega
    have hm1 : S.numNodes = 1 := by
      have := numNodes_pos_iff.mpr hS
      omega
    have hsubsing : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hS_leaf : ∃ a : α, S = .node a .nil .nil := by
      cases S with
      | nil => exact absurd rfl hS
      | node a l r =>
        simp only [BinaryTree.numNodes] at hm1
        have hl : l = .nil := numNodes_eq_zero_iff.mp (by omega)
        have hr : r = .nil := numNodes_eq_zero_iff.mp (by omega)
        exact ⟨a, by rw [hl, hr]⟩
    obtain ⟨a₀, rfl⟩ := hS_leaf
    have hsub_all : ∀ T : BinaryTree α, T ≠ .nil → IsSubtree (.node a₀ .nil .nil) T := by
      intro T hT
      induction T with
      | nil => exact absurd rfl hT
      | node a l r ihl ihr =>
        cases l with
        | nil =>
          cases r with
          | nil =>
            rw [Subsingleton.elim a a₀]
            exact IsSubtree.refl _
          | node a' l' r' => exact IsSubtree.right (ihr (by simp))
        | node a' l' r' => exact IsSubtree.left (ihl (by simp))
    have hev : ∀ᶠ n : ℕ in atTop,
        (avoidCount (.node a₀ .nil .nil) n : ℝ) /
          ((catalan n : ℝ) * (Fintype.card α : ℝ) ^ n) = 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h0 : avoidCount (.node a₀ .nil .nil) n = 0 := by
        classical
        rw [avoidCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro T hT
        simp only [not_not]
        exact hsub_all T (numNodes_pos_iff.mp (by rw [mem_labelledTreesOfSize.mp hT]; omega))
      simp [h0]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

end Papers.arxiv_2507_03465
