module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2511_16812.BarStacking

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Linked Bar Chart Definitions and Cost Decomposition

Formalizes the weighted ordered graph model, link classification, and vertical-length objective
of Section 2 of *Minimizing Vertical Length in Linked Bar Charts*
(arXiv:2511.16812).

## Main definitions

- `Papers.arxiv_2511_16812.LinkedBarChart`: weighted simple graph `G = (V, E, w)` on fixed bar
  order `Fin n` with nonnegative vertex weights `vWeight` and symmetric link weights `eWeight`.
- `LinkedBarChart.leftNeighbors`, `rightNeighbors`, `barHeight`, `blockCenterL`, `blockCenterR`,
  `loL`, `hiL`, `loR`, `hiR`, `interHeight`.
- `linkLengthAt`, `LinkedBarChart.IsIndependentLink`, `indepTarget`, `IsDependentLink`,
  `dependentGraph`, `adlGraph`, `nadlGraph`.
- `LinkedBarChart.ChartStacking`, `totalVerticalLength`, `minVerticalLength`, `barIndepCost`,
  `depEdgeLambda`.

## Main results

- `LinkedBarChart.linkLengthAt_eq_indepTarget`: exact static-target decomposition of independent
  link length.
- `LinkedBarChart.barHeight_lt_of_dependentGraph_adj`: every intermediate bar of a dependent link
  is strictly shorter than both endpoints.
- `LinkedBarChart.totalVerticalLength_eq_indep_add_dep`: global vertical link length decomposes
  into per-bar independent block costs plus dependent link costs.
- `LinkedBarChart.minVerticalLength_eq_sum_bars_of_no_dep`: exact per-bar minimization when
  there are no dependent links.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2511_16812

/-- Classical `if-then-else` on an arbitrary proposition without shadowing local `Decidable`
instances (such as `DecidableRel G.graph.Adj`). -/
@[expose] noncomputable def propIte {α : Sort*} (p : Prop) (a b : α) : α :=
  @ite α p (Classical.propDecidable p) a b

lemma propIte_pos {α : Sort*} {p : Prop} (h : p) (a b : α) : propIte p a b = a := by
  unfold propIte
  exact ite_eq_left h

lemma propIte_neg {α : Sort*} {p : Prop} (h : ¬ p) (a b : α) : propIte p a b = b := by
  unfold propIte
  exact ite_eq_right h

/-- A linked bar chart input `G = (V, E, w)` on `n` bars in fixed left-to-right order `Fin n`,
with nonnegative single-category weights `vWeight` and symmetric nonnegative cross-category
link weights `eWeight`. -/
@[ext]
structure LinkedBarChart (n : ℕ) where
  /-- Underlying simple graph of links between bars. -/
  graph : SimpleGraph (Fin n)
  /-- Nonnegative weight `w(v)` of the unlinked block at each bar. -/
  vWeight : Fin n → ℝ≥0
  /-- Nonnegative weight `w(e)` of the linked block for each link `{u, v}`. -/
  eWeight : Fin n → Fin n → ℝ≥0
  /-- Link weights are symmetric. -/
  eWeight_symm : ∀ u v, eWeight u v = eWeight v u

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-- Number of edges `m = |E|` of the linked bar chart. -/
def numEdges [DecidableRel G.graph.Adj] : ℕ :=
  G.graph.edgeFinset.card

lemma numEdges_eq_card_edgeFinset [DecidableRel G.graph.Adj] :
    G.numEdges = G.graph.edgeFinset.card := by
  unfold numEdges; rfl

lemma sum_degrees_eq_two_mul_numEdges [DecidableRel G.graph.Adj] :
    ∑ j : Fin n, G.graph.degree j = 2 * G.numEdges :=
  G.graph.sum_degrees_eq_twice_card_edges

/-- Maximum degree `Δ` of a bar in the full graph `G`. -/
def maxDegree [DecidableRel G.graph.Adj] : ℕ :=
  G.graph.maxDegree

/-- Unfolding equation for `maxDegree`. -/
lemma maxDegree_eq [DecidableRel G.graph.Adj] : G.maxDegree = G.graph.maxDegree := by
  unfold maxDegree; rfl

lemma degree_le_maxDegree [DecidableRel G.graph.Adj] (v : Fin n) :
    G.graph.degree v ≤ G.maxDegree :=
  G.graph.degree_le_maxDegree v

/-- Ordered list `L_j` of leftward neighbors of bar `j`, sorted in strictly decreasing order
of bar index. -/
def leftNeighbors [DecidableRel G.graph.Adj] (j : Fin n) : List (Fin n) :=
  ((List.finRange n).filter fun i => decide (i < j ∧ G.graph.Adj i j)).reverse

/-- Ordered list `R_j` of rightward neighbors of bar `j`, sorted in strictly increasing order
of bar index. -/
def rightNeighbors [DecidableRel G.graph.Adj] (j : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun k => decide (j < k ∧ G.graph.Adj j k)

lemma leftNeighbors_eq_filter [DecidableRel G.graph.Adj] (j : Fin n) :
    G.leftNeighbors j =
      ((List.finRange n).filter fun i => decide (i < j ∧ G.graph.Adj i j)).reverse := by
  unfold leftNeighbors; rfl

lemma rightNeighbors_eq_filter [DecidableRel G.graph.Adj] (j : Fin n) :
    G.rightNeighbors j =
      (List.finRange n).filter fun k => decide (j < k ∧ G.graph.Adj j k) := by
  unfold rightNeighbors; rfl

lemma mem_leftNeighbors [DecidableRel G.graph.Adj] {j i : Fin n} :
    i ∈ G.leftNeighbors j ↔ i < j ∧ G.graph.Adj i j := by
  simp [leftNeighbors]

lemma mem_rightNeighbors [DecidableRel G.graph.Adj] {j k : Fin n} :
    k ∈ G.rightNeighbors j ↔ j < k ∧ G.graph.Adj j k := by
  simp [rightNeighbors]

lemma nodup_leftNeighbors [DecidableRel G.graph.Adj] (j : Fin n) :
    (G.leftNeighbors j).Nodup :=
  List.nodup_reverse.2 ((List.nodup_finRange n).filter _)

lemma nodup_rightNeighbors [DecidableRel G.graph.Adj] (j : Fin n) :
    (G.rightNeighbors j).Nodup :=
  (List.nodup_finRange n).filter _

lemma pairwise_gt_leftNeighbors [DecidableRel G.graph.Adj] (j : Fin n) :
    (G.leftNeighbors j).Pairwise (· > ·) := by
  rw [leftNeighbors, List.pairwise_reverse]
  exact ((List.pairwise_lt_finRange n).filter _).imp fun h => h

lemma pairwise_lt_rightNeighbors [DecidableRel G.graph.Adj] (j : Fin n) :
    (G.rightNeighbors j).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

/-- Every neighbor of `j` lies in either `leftNeighbors j` or `rightNeighbors j`, disjointly. -/
lemma length_left_add_right [DecidableRel G.graph.Adj] (j : Fin n) :
    (G.leftNeighbors j).length + (G.rightNeighbors j).length = G.graph.degree j := by
  rw [← List.toFinset_card_of_nodup (G.nodup_leftNeighbors j),
      ← List.toFinset_card_of_nodup (G.nodup_rightNeighbors j),
      ← SimpleGraph.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (G.leftNeighbors j).toFinset (G.rightNeighbors j).toFinset := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rw [List.mem_toFinset, mem_leftNeighbors] at hxL
    rw [List.mem_toFinset, mem_rightNeighbors] at hxR
    exact lt_asymm hxL.1 hxR.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, List.mem_toFinset, mem_leftNeighbors, mem_rightNeighbors,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h.symm
    · exact h
  · intro h
    rcases lt_trichotomy x j with hlt | heq | hgt
    · exact Or.inl ⟨hlt, h.symm⟩
    · exact (G.graph.ne_of_adj h heq.symm).elim
    · exact Or.inr ⟨hgt, h⟩

/-- The `L_j`- and `R_j`-lists are independent of the `DecidableRel` instance. -/
lemma leftNeighbors_congr (d₁ d₂ : DecidableRel G.graph.Adj) (j : Fin n) :
    @leftNeighbors n G d₁ j = @leftNeighbors n G d₂ j := by
  congr 1

lemma rightNeighbors_congr (d₁ d₂ : DecidableRel G.graph.Adj) (j : Fin n) :
    @rightNeighbors n G d₁ j = @rightNeighbors n G d₂ j := by
  congr 1

/-- Index of neighbor `i < j` inside `L_j`. -/
def leftIdx [DecidableRel G.graph.Adj] (i j : Fin n) (hij : i < j) (hadj : G.graph.Adj i j) :
    Fin (G.leftNeighbors j).length :=
  ⟨(G.leftNeighbors j).idxOf i,
    List.idxOf_lt_length_of_mem ((G.mem_leftNeighbors).2 ⟨hij, hadj⟩)⟩

/-- Index of neighbor `j > i` inside `R_i`. -/
def rightIdx [DecidableRel G.graph.Adj] (i j : Fin n) (hij : i < j) (hadj : G.graph.Adj i j) :
    Fin (G.rightNeighbors i).length :=
  ⟨(G.rightNeighbors i).idxOf j,
    List.idxOf_lt_length_of_mem ((G.mem_rightNeighbors).2 ⟨hij, hadj⟩)⟩

@[simp]
lemma getElem_leftIdx [DecidableRel G.graph.Adj] (i j : Fin n) (hij : i < j)
    (hadj : G.graph.Adj i j) :
    (G.leftNeighbors j)[(G.leftIdx i j hij hadj).val] = i :=
  List.getElem_idxOf _

@[simp]
lemma getElem_rightIdx [DecidableRel G.graph.Adj] (i j : Fin n) (hij : i < j)
    (hadj : G.graph.Adj i j) :
    (G.rightNeighbors i)[(G.rightIdx i j hij hadj).val] = j :=
  List.getElem_idxOf _

lemma leftIdx_getElem [DecidableRel G.graph.Adj] (j : Fin n)
    (p : Fin (G.leftNeighbors j).length) :
    let i := (G.leftNeighbors j)[p.val]
    have hmem : i ∈ G.leftNeighbors j := List.getElem_mem p.isLt
    have hij : i < j ∧ G.graph.Adj i j := (G.mem_leftNeighbors).1 hmem
    G.leftIdx i j hij.1 hij.2 = p := by
  intro i hmem hij
  ext
  exact (G.nodup_leftNeighbors j).idxOf_getElem p.val p.isLt

lemma rightIdx_getElem [DecidableRel G.graph.Adj] (i : Fin n)
    (q : Fin (G.rightNeighbors i).length) :
    let j := (G.rightNeighbors i)[q.val]
    have hmem : j ∈ G.rightNeighbors i := List.getElem_mem q.isLt
    have hij : i < j ∧ G.graph.Adj i j := (G.mem_rightNeighbors).1 hmem
    G.rightIdx i j hij.1 hij.2 = q := by
  intro j hmem hij
  ext
  exact (G.nodup_rightNeighbors i).idxOf_getElem q.val q.isLt

/-! ### Bar Heights, Block Centers, and Possible Coordinate Intervals -/

/-- Total height `h(B_j)` of bar `j`: its unlinked block plus all incident linked blocks. -/
noncomputable def barHeight [DecidableRel G.graph.Adj] (j : Fin n) : ℝ :=
  (G.vWeight j : ℝ) + ∑ i ∈ G.graph.neighborFinset j, (G.eWeight j i : ℝ)

lemma barHeight_nonneg [DecidableRel G.graph.Adj] (j : Fin n) : 0 ≤ G.barHeight j := by
  unfold barHeight
  exact add_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _)

/-- Prefix sum of heights of the first `p` leftward blocks of bar `j`. -/
noncomputable def prefixSumL [DecidableRel G.graph.Adj] (j : Fin n) (p : ℕ) : ℝ :=
  (((G.leftNeighbors j).take p).map fun i => (G.eWeight j i : ℝ)).sum

/-- Prefix sum of heights of the first `q` rightward blocks of bar `j`. -/
noncomputable def prefixSumR [DecidableRel G.graph.Adj] (j : Fin n) (q : ℕ) : ℝ :=
  (((G.rightNeighbors j).take q).map fun k => (G.eWeight j k : ℝ)).sum

lemma prefixSumL_zero [DecidableRel G.graph.Adj] (j : Fin n) : G.prefixSumL j 0 = 0 := by
  simp [prefixSumL]

lemma prefixSumR_zero [DecidableRel G.graph.Adj] (j : Fin n) : G.prefixSumR j 0 = 0 := by
  simp [prefixSumR]

lemma prefixSumL_mono [DecidableRel G.graph.Adj] (j : Fin n) {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    G.prefixSumL j p₁ ≤ G.prefixSumL j p₂ := by
  unfold prefixSumL
  have htake : (G.leftNeighbors j).take p₂ =
      (G.leftNeighbors j).take p₁ ++ ((G.leftNeighbors j).drop p₁).take (p₂ - p₁) := by
    rw [← List.take_add, Nat.add_sub_cancel' h]
  rw [htake, List.map_append, List.sum_append]
  have hnn : 0 ≤ ((((G.leftNeighbors j).drop p₁).take (p₂ - p₁)).map
      fun i => (G.eWeight j i : ℝ)).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact NNReal.coe_nonneg _
  linarith

lemma prefixSumR_mono [DecidableRel G.graph.Adj] (j : Fin n) {q₁ q₂ : ℕ} (h : q₁ ≤ q₂) :
    G.prefixSumR j q₁ ≤ G.prefixSumR j q₂ := by
  unfold prefixSumR
  have htake : (G.rightNeighbors j).take q₂ =
      (G.rightNeighbors j).take q₁ ++ ((G.rightNeighbors j).drop q₁).take (q₂ - q₁) := by
    rw [← List.take_add, Nat.add_sub_cancel' h]
  rw [htake, List.map_append, List.sum_append]
  have hnn : 0 ≤ ((((G.rightNeighbors j).drop q₁).take (q₂ - q₁)).map
      fun k => (G.eWeight j k : ℝ)).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
      exact NNReal.coe_nonneg _
  linarith

lemma prefixSumL_succ [DecidableRel G.graph.Adj] (j : Fin n) (p : Fin (G.leftNeighbors j).length) :
    G.prefixSumL j (p.val + 1) =
      G.prefixSumL j p.val + (G.eWeight j (G.leftNeighbors j)[p.val] : ℝ) := by
  unfold prefixSumL
  rw [List.take_succ_eq_append_getElem p.isLt, List.map_append, List.sum_append]
  simp

lemma prefixSumR_succ [DecidableRel G.graph.Adj] (j : Fin n) (q : Fin (G.rightNeighbors j).length) :
    G.prefixSumR j (q.val + 1) =
      G.prefixSumR j q.val + (G.eWeight j (G.rightNeighbors j)[q.val] : ℝ) := by
  unfold prefixSumR
  rw [List.take_succ_eq_append_getElem q.isLt, List.map_append, List.sum_append]
  simp

lemma barHeight_eq_vWeight_add_prefixSums [DecidableRel G.graph.Adj] (j : Fin n) :
    G.barHeight j =
      (G.vWeight j : ℝ) +
      G.prefixSumL j (G.leftNeighbors j).length +
      G.prefixSumR j (G.rightNeighbors j).length := by
  unfold barHeight prefixSumL prefixSumR
  rw [List.take_length, List.take_length]
  have hsumL : ((G.leftNeighbors j).map fun i => (G.eWeight j i : ℝ)).sum =
      ∑ i ∈ (G.leftNeighbors j).toFinset, (G.eWeight j i : ℝ) :=
    (List.sum_toFinset _ (G.nodup_leftNeighbors j)).symm
  have hsumR : ((G.rightNeighbors j).map fun k => (G.eWeight j k : ℝ)).sum =
      ∑ k ∈ (G.rightNeighbors j).toFinset, (G.eWeight j k : ℝ) :=
    (List.sum_toFinset _ (G.nodup_rightNeighbors j)).symm
  rw [hsumL, hsumR, add_assoc]
  congr 1
  have hdisj : Disjoint (G.leftNeighbors j).toFinset (G.rightNeighbors j).toFinset := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rw [List.mem_toFinset, mem_leftNeighbors] at hxL
    rw [List.mem_toFinset, mem_rightNeighbors] at hxR
    exact lt_asymm hxL.1 hxR.1
  rw [← Finset.sum_union hdisj]
  congr 1
  ext x
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, List.mem_toFinset,
    mem_leftNeighbors, mem_rightNeighbors]
  constructor
  · intro h
    rcases lt_trichotomy x j with hlt | heq | hgt
    · exact Or.inl ⟨hlt, h.symm⟩
    · exact (G.graph.ne_of_adj h heq.symm).elim
    · exact Or.inr ⟨hgt, h⟩
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h.symm
    · exact h

/-- Vertical center `y(l_p, k)` of the `p`-th leftward block of bar `j` when `k` rightward blocks
lie below it. -/
noncomputable def blockCenterL [DecidableRel G.graph.Adj] (j : Fin n)
    (p : Fin (G.leftNeighbors j).length) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (G.eWeight j (G.leftNeighbors j)[p.val] : ℝ) +
    (G.vWeight j : ℝ) + G.prefixSumL j p.val + G.prefixSumR j k

lemma blockCenterL_eq [DecidableRel G.graph.Adj] (j : Fin n)
    (p : Fin (G.leftNeighbors j).length) (k : ℕ) :
    G.blockCenterL j p k =
      (1 / 2 : ℝ) * (G.eWeight j (G.leftNeighbors j)[p.val] : ℝ) +
        (G.vWeight j : ℝ) + G.prefixSumL j p.val + G.prefixSumR j k := by
  unfold blockCenterL; rfl

/-- Vertical center `y(r_q, k)` of the `q`-th rightward block of bar `j` when `k` leftward blocks
lie below it. -/
noncomputable def blockCenterR [DecidableRel G.graph.Adj] (j : Fin n)
    (q : Fin (G.rightNeighbors j).length) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (G.eWeight j (G.rightNeighbors j)[q.val] : ℝ) +
    (G.vWeight j : ℝ) + G.prefixSumR j q.val + G.prefixSumL j k

lemma blockCenterR_eq [DecidableRel G.graph.Adj] (j : Fin n)
    (q : Fin (G.rightNeighbors j).length) (k : ℕ) :
    G.blockCenterR j q k =
      (1 / 2 : ℝ) * (G.eWeight j (G.rightNeighbors j)[q.val] : ℝ) +
        (G.vWeight j : ℝ) + G.prefixSumR j q.val + G.prefixSumL j k := by
  unfold blockCenterR; rfl

/-- Lowest possible vertical center `↓b` of leftward block `p` in bar `j`. -/
noncomputable def loL [DecidableRel G.graph.Adj] (j : Fin n)
    (p : Fin (G.leftNeighbors j).length) : ℝ :=
  G.blockCenterL j p 0

/-- Highest possible vertical center `↑b` of leftward block `p` in bar `j`. -/
noncomputable def hiL [DecidableRel G.graph.Adj] (j : Fin n)
    (p : Fin (G.leftNeighbors j).length) : ℝ :=
  G.blockCenterL j p (G.rightNeighbors j).length

/-- Lowest possible vertical center `↓b` of rightward block `q` in bar `j`. -/
noncomputable def loR [DecidableRel G.graph.Adj] (j : Fin n)
    (q : Fin (G.rightNeighbors j).length) : ℝ :=
  G.blockCenterR j q 0

/-- Highest possible vertical center `↑b` of rightward block `q` in bar `j`. -/
noncomputable def hiR [DecidableRel G.graph.Adj] (j : Fin n)
    (q : Fin (G.rightNeighbors j).length) : ℝ :=
  G.blockCenterR j q (G.leftNeighbors j).length

lemma blockCenterL_nonneg [DecidableRel G.graph.Adj] (j : Fin n)
    (p : Fin (G.leftNeighbors j).length) (k : ℕ) : 0 ≤ G.blockCenterL j p k := by
  unfold blockCenterL
  have h1 : 0 ≤ (G.eWeight j (G.leftNeighbors j)[p.val] : ℝ) := NNReal.coe_nonneg _
  have h2 : 0 ≤ (G.vWeight j : ℝ) := NNReal.coe_nonneg _
  have h3 : 0 ≤ G.prefixSumL j p.val := by
    simpa [prefixSumL_zero] using G.prefixSumL_mono j (Nat.zero_le p.val)
  have h4 : 0 ≤ G.prefixSumR j k := by
    simpa [prefixSumR_zero] using G.prefixSumR_mono j (Nat.zero_le k)
  linarith

lemma blockCenterR_nonneg [DecidableRel G.graph.Adj] (j : Fin n)
    (q : Fin (G.rightNeighbors j).length) (k : ℕ) : 0 ≤ G.blockCenterR j q k := by
  unfold blockCenterR
  have h1 : 0 ≤ (G.eWeight j (G.rightNeighbors j)[q.val] : ℝ) := NNReal.coe_nonneg _
  have h2 : 0 ≤ (G.vWeight j : ℝ) := NNReal.coe_nonneg _
  have h3 : 0 ≤ G.prefixSumR j q.val := by
    simpa [prefixSumR_zero] using G.prefixSumR_mono j (Nat.zero_le q.val)
  have h4 : 0 ≤ G.prefixSumL j k := by
    simpa [prefixSumL_zero] using G.prefixSumL_mono j (Nat.zero_le k)
  linarith

lemma loL_le_blockCenterL [DecidableRel G.graph.Adj] (j : Fin n)
    (p : Fin (G.leftNeighbors j).length) (k : ℕ) :
    G.loL j p ≤ G.blockCenterL j p k := by
  unfold loL blockCenterL
  have := G.prefixSumR_mono j (Nat.zero_le k)
  linarith

lemma blockCenterL_le_hiL [DecidableRel G.graph.Adj] (j : Fin n)
    (p : Fin (G.leftNeighbors j).length) {k : ℕ} (hk : k ≤ (G.rightNeighbors j).length) :
    G.blockCenterL j p k ≤ G.hiL j p := by
  unfold hiL blockCenterL
  have := G.prefixSumR_mono j hk
  linarith

lemma loR_le_blockCenterR [DecidableRel G.graph.Adj] (j : Fin n)
    (q : Fin (G.rightNeighbors j).length) (k : ℕ) :
    G.loR j q ≤ G.blockCenterR j q k := by
  unfold loR blockCenterR
  have := G.prefixSumL_mono j (Nat.zero_le k)
  linarith

lemma blockCenterR_le_hiR [DecidableRel G.graph.Adj] (j : Fin n)
    (q : Fin (G.rightNeighbors j).length) {k : ℕ} (hk : k ≤ (G.leftNeighbors j).length) :
    G.blockCenterR j q k ≤ G.hiR j q := by
  unfold hiR blockCenterR
  have := G.prefixSumL_mono j hk
  linarith

lemma hiL_le_barHeight [DecidableRel G.graph.Adj] (j : Fin n)
    (p : Fin (G.leftNeighbors j).length) :
    G.hiL j p ≤ G.barHeight j := by
  rw [hiL, blockCenterL, G.barHeight_eq_vWeight_add_prefixSums j]
  have hstep := G.prefixSumL_succ j p
  have hmono := G.prefixSumL_mono j (Nat.succ_le_of_lt p.isLt)
  have hnn : 0 ≤ (G.eWeight j (G.leftNeighbors j)[p.val] : ℝ) := NNReal.coe_nonneg _
  linarith

lemma hiR_le_barHeight [DecidableRel G.graph.Adj] (j : Fin n)
    (q : Fin (G.rightNeighbors j).length) :
    G.hiR j q ≤ G.barHeight j := by
  rw [hiR, blockCenterR, G.barHeight_eq_vWeight_add_prefixSums j]
  have hstep := G.prefixSumR_succ j q
  have hmono := G.prefixSumR_mono j (Nat.succ_le_of_lt q.isLt)
  have hnn : 0 ≤ (G.eWeight j (G.rightNeighbors j)[q.val] : ℝ) := NNReal.coe_nonneg _
  linarith

/-- Maximum height `H` of all intermediate bars strictly between `i` and `j` (or `0` when
no intermediate bars exist). -/
noncomputable def interHeight [DecidableRel G.graph.Adj] (i j : Fin n) : ℝ :=
  (Finset.univ.filter fun x : Fin n => i < x ∧ x < j).fold max 0 G.barHeight

lemma interHeight_eq_fold [DecidableRel G.graph.Adj] (i j : Fin n) :
    G.interHeight i j =
      (Finset.univ.filter fun x : Fin n => i < x ∧ x < j).fold max 0 G.barHeight := by
  unfold interHeight; rfl

lemma interHeight_nonneg [DecidableRel G.graph.Adj] (i j : Fin n) :
    0 ≤ G.interHeight i j := by
  unfold interHeight
  exact (Finset.le_fold_max 0).2 (Or.inl le_rfl)

lemma barHeight_le_interHeight [DecidableRel G.graph.Adj] {i j x : Fin n}
    (hix : i < x) (hxj : x < j) :
    G.barHeight x ≤ G.interHeight i j := by
  unfold interHeight
  exact (Finset.le_fold_max (G.barHeight x)).2
    (Or.inr ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hix, hxj⟩, le_rfl⟩)

lemma interHeight_le_iff [DecidableRel G.graph.Adj] {i j : Fin n} {c : ℝ} :
    G.interHeight i j ≤ c ↔
      0 ≤ c ∧ ∀ x : Fin n, i < x → x < j → G.barHeight x ≤ c := by
  unfold interHeight
  rw [Finset.fold_max_le]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp]

lemma exists_barHeight_eq_interHeight [DecidableRel G.graph.Adj] {i j : Fin n}
    (h : ∃ x : Fin n, i < x ∧ x < j) :
    ∃ x : Fin n, i < x ∧ x < j ∧ G.barHeight x = G.interHeight i j := by
  let s := Finset.univ.filter fun x : Fin n => i < x ∧ x < j
  have hs : s.Nonempty := by
    obtain ⟨x, hix, hxj⟩ := h
    exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hix, hxj⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s G.barHeight hs
  have hmem := Finset.mem_filter.1 hx
  refine ⟨x, hmem.2.1, hmem.2.2, le_antisymm (G.barHeight_le_interHeight hmem.2.1 hmem.2.2) ?_⟩
  rw [G.interHeight_le_iff]
  refine ⟨G.barHeight_nonneg x, fun y hiy hyj => ?_⟩
  exact hmax y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hiy, hyj⟩)

/-! ### Link Length Formula, Independent/Dependent Classification, and Subgraphs -/

/-- Vertical length of an orthogonal link with endpoint center coordinates `y`, `y'` passing over
intermediate bars of maximum height `H`. -/
@[expose] noncomputable def linkLengthAt (H y y' : ℝ) : ℝ :=
  if y < H ∧ y' < H then (H - y) + (H - y') else |y - y'|

lemma linkLengthAt_nonneg (H y y' : ℝ) : 0 ≤ linkLengthAt H y y' := by
  unfold linkLengthAt
  split_ifs with h
  · linarith
  · exact abs_nonneg _

lemma linkLengthAt_comm (H y y' : ℝ) : linkLengthAt H y y' = linkLengthAt H y' y := by
  unfold linkLengthAt
  by_cases h : y < H ∧ y' < H
  · have h' : y' < H ∧ y < H := ⟨h.2, h.1⟩
    rw [ite_eq_left h, ite_eq_left h']
    ring
  · have h' : ¬ (y' < H ∧ y < H) := fun ⟨a, b⟩ => h ⟨b, a⟩
    rw [ite_eq_right h, ite_eq_right h']
    exact abs_sub_comm y y'

lemma linkLengthAt_eq_of_le_left {H y y' : ℝ} (hy : y ≤ H) :
    linkLengthAt H y y' = |H - y| + |H - y'| := by
  unfold linkLengthAt
  split_ifs with h
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  · push Not at h
    by_cases hylt : y < H
    · have hy' : H ≤ y' := h hylt
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    · have hyH : y = H := le_antisymm hy (le_of_not_gt hylt)
      subst hyH
      simp

lemma linkLengthAt_eq_of_le_right {H y y' : ℝ} (hy' : y' ≤ H) :
    linkLengthAt H y y' = |H - y| + |H - y'| := by
  rw [linkLengthAt_comm, linkLengthAt_eq_of_le_left hy', add_comm]

lemma linkLengthAt_eq_abs_of_le_right {H y y' : ℝ} (hy' : H ≤ y') :
    linkLengthAt H y y' = |y - y'| := by
  unfold linkLengthAt
  rw [ite_eq_right fun h => not_lt_of_ge hy' h.2]

/-- A link `{i, j}` (`i < j`) is *independent* if one of the three static-target cases of
Section 2 holds:
1. some intermediate bar has height `≥ ↑b` or `≥ ↑b'`;
2. the two center intervals are interior-disjoint (`↓b ≥ ↑b'` or `↑b ≤ ↓b'`);
3. one of the center intervals is a singleton (`↑b = ↓b` or `↑b' = ↓b'`). -/
def IsIndependentLink [DecidableRel G.graph.Adj] (i j : Fin n)
    (hij : i < j) (hadj : G.graph.Adj i j) : Prop :=
  let b := G.rightIdx i j hij hadj
  let b' := G.leftIdx i j hij hadj
  (∃ x : Fin n, i < x ∧ x < j ∧ (G.hiR i b ≤ G.barHeight x ∨ G.hiL j b' ≤ G.barHeight x)) ∨
  (G.hiL j b' ≤ G.loR i b ∨ G.hiR i b ≤ G.loL j b') ∨
  (G.hiR i b = G.loR i b ∨ G.hiL j b' = G.loL j b')

lemma isIndependentLink_iff [DecidableRel G.graph.Adj] (i j : Fin n)
    (hij : i < j) (hadj : G.graph.Adj i j) :
    G.IsIndependentLink i j hij hadj ↔
      (∃ x : Fin n, i < x ∧ x < j ∧
        (G.hiR i (G.rightIdx i j hij hadj) ≤ G.barHeight x ∨
          G.hiL j (G.leftIdx i j hij hadj) ≤ G.barHeight x)) ∨
      (G.hiL j (G.leftIdx i j hij hadj) ≤ G.loR i (G.rightIdx i j hij hadj) ∨
        G.hiR i (G.rightIdx i j hij hadj) ≤ G.loL j (G.leftIdx i j hij hadj)) ∨
      (G.hiR i (G.rightIdx i j hij hadj) = G.loR i (G.rightIdx i j hij hadj) ∨
        G.hiL j (G.leftIdx i j hij hadj) = G.loL j (G.leftIdx i j hij hadj)) :=
  Iff.rfl

/-- Static target `t` of an independent link `{i, j}` (`i < j`). -/
noncomputable def indepTarget [DecidableRel G.graph.Adj] (i j : Fin n)
    (hij : i < j) (hadj : G.graph.Adj i j) : ℝ :=
  let b := G.rightIdx i j hij hadj
  let b' := G.leftIdx i j hij hadj
  propIte
    (∃ x : Fin n, i < x ∧ x < j ∧ (G.hiR i b ≤ G.barHeight x ∨ G.hiL j b' ≤ G.barHeight x))
    (G.interHeight i j)
    (propIte (G.hiL j b' ≤ G.loR i b) (G.loR i b)
      (propIte (G.hiR i b ≤ G.loL j b') (G.loL j b')
        (propIte (G.hiR i b = G.loR i b) (G.hiR i b) (G.hiL j b'))))

lemma indepTarget_eq [DecidableRel G.graph.Adj] (i j : Fin n)
    (hij : i < j) (hadj : G.graph.Adj i j) :
    G.indepTarget i j hij hadj =
      propIte
        (∃ x : Fin n, i < x ∧ x < j ∧
          (G.hiR i (G.rightIdx i j hij hadj) ≤ G.barHeight x ∨
            G.hiL j (G.leftIdx i j hij hadj) ≤ G.barHeight x))
        (G.interHeight i j)
        (propIte (G.hiL j (G.leftIdx i j hij hadj) ≤ G.loR i (G.rightIdx i j hij hadj))
          (G.loR i (G.rightIdx i j hij hadj))
          (propIte (G.hiR i (G.rightIdx i j hij hadj) ≤ G.loL j (G.leftIdx i j hij hadj))
            (G.loL j (G.leftIdx i j hij hadj))
            (propIte (G.hiR i (G.rightIdx i j hij hadj) = G.loR i (G.rightIdx i j hij hadj))
              (G.hiR i (G.rightIdx i j hij hadj))
              (G.hiL j (G.leftIdx i j hij hadj))))) := by
  unfold indepTarget; rfl

/-- Exact additive decomposition of an independent link's vertical length around its static
target `t` (Section 2, Link types). -/
theorem linkLengthAt_eq_indepTarget [DecidableRel G.graph.Adj] (i j : Fin n)
    (hij : i < j) (hadj : G.graph.Adj i j) (hind : G.IsIndependentLink i j hij hadj)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ (G.leftNeighbors i).length)
    (hk₂ : k₂ ≤ (G.rightNeighbors j).length) :
    let b := G.rightIdx i j hij hadj
    let b' := G.leftIdx i j hij hadj
    let y := G.blockCenterR i b k₁
    let y' := G.blockCenterL j b' k₂
    let t := G.indepTarget i j hij hadj
    linkLengthAt (G.interHeight i j) y y' = |t - y| + |t - y'| := by
  dsimp only
  set b := G.rightIdx i j hij hadj
  set b' := G.leftIdx i j hij hadj
  set y := G.blockCenterR i b k₁
  set y' := G.blockCenterL j b' k₂
  have hy_lo : G.loR i b ≤ y := G.loR_le_blockCenterR i b k₁
  have hy_hi : y ≤ G.hiR i b := G.blockCenterR_le_hiR i b hk₁
  have hy'_lo : G.loL j b' ≤ y' := G.loL_le_blockCenterL j b' k₂
  have hy'_hi : y' ≤ G.hiL j b' := G.blockCenterL_le_hiL j b' hk₂
  have hy_nn : 0 ≤ y := G.blockCenterR_nonneg i b k₁
  have hy'_nn : 0 ≤ y' := G.blockCenterL_nonneg j b' k₂
  unfold indepTarget
  dsimp only
  by_cases h1 :
      ∃ x : Fin n, i < x ∧ x < j ∧ (G.hiR i b ≤ G.barHeight x ∨ G.hiL j b' ≤ G.barHeight x)
  · rw [propIte_pos h1]
    obtain ⟨x, hix, hxj, hge⟩ := h1
    have hxH : G.barHeight x ≤ G.interHeight i j := G.barHeight_le_interHeight hix hxj
    rcases hge with hge | hge
    · exact linkLengthAt_eq_of_le_left (hy_hi.trans (hge.trans hxH))
    · exact linkLengthAt_eq_of_le_right (hy'_hi.trans (hge.trans hxH))
  · rw [propIte_neg h1]
    by_cases h2a : G.hiL j b' ≤ G.loR i b
    · rw [propIte_pos h2a]
      have hH_le : G.interHeight i j ≤ y := by
        rw [G.interHeight_le_iff]
        refine ⟨hy_nn, fun x hix hxj => ?_⟩
        have hlt : G.barHeight x < G.hiL j b' := by
          by_contra hge
          exact h1 ⟨x, hix, hxj, Or.inr (le_of_not_gt hge)⟩
        linarith
      unfold linkLengthAt
      rw [ite_eq_right (fun h => not_lt.2 hH_le h.1)]
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [propIte_neg h2a]
      by_cases h2b : G.hiR i b ≤ G.loL j b'
      · rw [propIte_pos h2b]
        have hH_le : G.interHeight i j ≤ y' := by
          rw [G.interHeight_le_iff]
          refine ⟨hy'_nn, fun x hix hxj => ?_⟩
          have hlt : G.barHeight x < G.hiR i b := by
            by_contra hge
            exact h1 ⟨x, hix, hxj, Or.inl (le_of_not_gt hge)⟩
          linarith
        unfold linkLengthAt
        rw [ite_eq_right (fun h => not_lt.2 hH_le h.2)]
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [propIte_neg h2b]
        by_cases h3a : G.hiR i b = G.loR i b
        · rw [propIte_pos h3a]
          have hy_eq : y = G.hiR i b := le_antisymm hy_hi (by linarith)
          have hH_le : G.interHeight i j ≤ y := by
            rw [G.interHeight_le_iff]
            refine ⟨hy_nn, fun x hix hxj => ?_⟩
            have hlt : G.barHeight x < G.hiR i b := by
              by_contra hge
              exact h1 ⟨x, hix, hxj, Or.inl (le_of_not_gt hge)⟩
            linarith
          unfold linkLengthAt
          rw [ite_eq_right (fun h => not_lt.2 hH_le h.1), hy_eq]
          change |G.hiR i b - y'| = |G.hiR i b - G.hiR i b| + |G.hiR i b - y'|
          simp
        · rw [propIte_neg h3a]
          rcases hind with h | (h | h) | (h | h3b)
          · exact (h1 h).elim
          · exact (h2a h).elim
          · exact (h2b h).elim
          · exact (h3a h).elim
          · have hy'_eq : y' = G.hiL j b' := le_antisymm hy'_hi (by linarith)
            have hH_le : G.interHeight i j ≤ y' := by
              rw [G.interHeight_le_iff]
              refine ⟨hy'_nn, fun x hix hxj => ?_⟩
              have hlt : G.barHeight x < G.hiL j b' := by
                by_contra hge
                exact h1 ⟨x, hix, hxj, Or.inr (le_of_not_gt hge)⟩
              linarith
            unfold linkLengthAt
            rw [ite_eq_right (fun h => not_lt.2 hH_le h.2), hy'_eq]
            change |y - G.hiL j b'| = |G.hiL j b' - y| + |G.hiL j b' - G.hiL j b'|
            simp [abs_sub_comm]

/-- A link `{i, j}` (`i < j`) is *dependent* when it is not independent. -/
def IsDependentLink [DecidableRel G.graph.Adj] (i j : Fin n)
    (hij : i < j) (hadj : G.graph.Adj i j) : Prop :=
  ¬ G.IsIndependentLink i j hij hadj

/-- Symmetric adjacency relation of the dependent-link subgraph `G' = (V, E')`. -/
def dependentGraph [DecidableRel G.graph.Adj] : SimpleGraph (Fin n) where
  Adj u v :=
    ∃ hadj : G.graph.Adj u v,
      (∃ huv : u < v, G.IsDependentLink u v huv hadj) ∨
      (∃ hvu : v < u, G.IsDependentLink v u hvu hadj.symm)
  symm := ⟨fun _ _ ⟨hadj, h⟩ =>
    ⟨hadj.symm, h.elim (fun ⟨huv, hd⟩ => Or.inr ⟨huv, hd⟩) (fun ⟨hvu, hd⟩ => Or.inl ⟨hvu, hd⟩)⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ => G.graph.ne_of_adj hadj rfl⟩

/-- Subgraph of adjacent dependent links (ADLs): dependent links between consecutive bars. -/
def adlGraph [DecidableRel G.graph.Adj] : SimpleGraph (Fin n) where
  Adj u v := G.dependentGraph.Adj u v ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.dependentGraph.ne_of_adj h.1 rfl⟩

/-- Subgraph of non-adjacent dependent links (NADLs): dependent links between non-consecutive
bars. -/
def nadlGraph [DecidableRel G.graph.Adj] : SimpleGraph (Fin n) where
  Adj u v := G.dependentGraph.Adj u v ∧ ¬ (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => G.dependentGraph.ne_of_adj h.1 rfl⟩

lemma adlGraph_adj_iff [DecidableRel G.graph.Adj] {u v : Fin n} :
    G.adlGraph.Adj u v ↔ G.dependentGraph.Adj u v ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val) :=
  Iff.rfl

lemma nadlGraph_adj_iff [DecidableRel G.graph.Adj] {u v : Fin n} :
    G.nadlGraph.Adj u v ↔
      G.dependentGraph.Adj u v ∧ ¬ (u.val + 1 = v.val ∨ v.val + 1 = u.val) :=
  Iff.rfl

lemma dependentGraph_le [DecidableRel G.graph.Adj] : G.dependentGraph ≤ G.graph :=
  fun _ _ h => h.1

lemma adlGraph_le_dependentGraph [DecidableRel G.graph.Adj] : G.adlGraph ≤ G.dependentGraph :=
  fun _ _ h => h.1

lemma nadlGraph_le_dependentGraph [DecidableRel G.graph.Adj] : G.nadlGraph ≤ G.dependentGraph :=
  fun _ _ h => h.1

lemma dependentGraph_adj_iff_of_lt [DecidableRel G.graph.Adj] {i j : Fin n} (hij : i < j) :
    G.dependentGraph.Adj i j ↔ ∃ hadj : G.graph.Adj i j, G.IsDependentLink i j hij hadj := by
  constructor
  · rintro ⟨hadj, ⟨_, hd⟩ | ⟨hji, _⟩⟩
    · exact ⟨hadj, hd⟩
    · exact (lt_asymm hij hji).elim
  · rintro ⟨hadj, hd⟩
    exact ⟨hadj, Or.inl ⟨hij, hd⟩⟩

lemma dependentGraph_adj_iff_not_indep [DecidableRel G.graph.Adj] {i j : Fin n} (hij : i < j) :
    G.dependentGraph.Adj i j ↔ ∃ hadj : G.graph.Adj i j, ¬ G.IsIndependentLink i j hij hadj :=
  G.dependentGraph_adj_iff_of_lt hij

lemma not_isIndependentLink_of_dependentGraph_adj [DecidableRel G.graph.Adj] {i j : Fin n}
    (hij : i < j) (hdep : G.dependentGraph.Adj i j) :
    ¬ G.IsIndependentLink i j hij (G.dependentGraph_le hdep) :=
  ((G.dependentGraph_adj_iff_of_lt hij).1 hdep).2

lemma adlGraph_sup_nadlGraph [DecidableRel G.graph.Adj] :
    G.adlGraph ⊔ G.nadlGraph = G.dependentGraph := by
  ext u v
  simp only [SimpleGraph.sup_adj, adlGraph, nadlGraph]
  tauto

/-- Every intermediate bar of a dependent link `{i, j}` has strictly smaller height than both
`B_i` and `B_j`. -/
lemma barHeight_lt_of_dependentGraph_adj [DecidableRel G.graph.Adj] {i j x : Fin n}
    (hij : i < j) (hdep : G.dependentGraph.Adj i j) (hix : i < x) (hxj : x < j) :
    G.barHeight x < G.barHeight i ∧ G.barHeight x < G.barHeight j := by
  obtain ⟨hadj, hnd⟩ := (G.dependentGraph_adj_iff_of_lt hij).1 hdep
  have h1 : G.barHeight x < G.hiR i (G.rightIdx i j hij hadj) := by
    by_contra hge
    exact hnd (Or.inl ⟨x, hix, hxj, Or.inl (le_of_not_gt hge)⟩)
  have h2 : G.barHeight x < G.hiL j (G.leftIdx i j hij hadj) := by
    by_contra hge
    exact hnd (Or.inl ⟨x, hix, hxj, Or.inr (le_of_not_gt hge)⟩)
  exact ⟨lt_of_lt_of_le h1 (G.hiR_le_barHeight i _), lt_of_lt_of_le h2 (G.hiL_le_barHeight j _)⟩

/-- Maximum degree `δ` of a bar in the subgraph of dependent links. -/
noncomputable def maxDepDegree [DecidableRel G.graph.Adj] : ℕ :=
  @SimpleGraph.maxDegree (Fin n) G.dependentGraph _ (Classical.decRel G.dependentGraph.Adj)

lemma maxDepDegree_le_maxDegree [DecidableRel G.graph.Adj] :
    G.maxDepDegree ≤ G.maxDegree := by
  unfold maxDepDegree maxDegree
  let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel G.dependentGraph.Adj
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
  calc
    G.dependentGraph.degree v ≤ G.graph.degree v :=
      SimpleGraph.degree_le_of_le G.dependentGraph_le
    _ ≤ G.graph.maxDegree := G.graph.degree_le_maxDegree v

/-! ### Chart Stackings, Total Vertical Link Length, and Optimal Cost -/

/-- A stacking of the linked bar chart `G`: one valid merge `BarStacking` per bar. -/
abbrev ChartStacking [DecidableRel G.graph.Adj] : Type :=
  ∀ j : Fin n, BarStacking (G.leftNeighbors j).length (G.rightNeighbors j).length

/-- Directed edge set `{(i, j) | i < j ∧ G.Adj i j}` of `G`. -/
def directedEdges [DecidableRel G.graph.Adj] : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ G.graph.Adj p.1 p.2

/-- Directed dependent edge set `{(i, j) | i < j ∧ G.dependentGraph.Adj i j}`. -/
noncomputable def depDirectedEdges [DecidableRel G.graph.Adj] : Finset (Fin n × Fin n) :=
  @Finset.filter (Fin n × Fin n) (fun p => p.1 < p.2 ∧ G.dependentGraph.Adj p.1 p.2)
    (fun _ => @instDecidableAnd _ _ _ (Classical.propDecidable _)) Finset.univ

lemma mem_depDirectedEdges [DecidableRel G.graph.Adj] {p : Fin n × Fin n} :
    p ∈ G.depDirectedEdges ↔ p.1 < p.2 ∧ G.dependentGraph.Adj p.1 p.2 := by
  unfold depDirectedEdges
  simp

lemma mem_directedEdges [DecidableRel G.graph.Adj] {p : Fin n × Fin n} :
    p ∈ G.directedEdges ↔ p.1 < p.2 ∧ G.graph.Adj p.1 p.2 := by
  simp [directedEdges]

lemma card_directedEdges [DecidableRel G.graph.Adj] :
    G.directedEdges.card = G.graph.edgeFinset.card := by
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [directedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact G.graph.mem_edgeFinset.2 hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [directedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := hp₁.1
      rw [h1, h2] at this
      exact lt_asymm hp₂.1 this
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.graph.Adj u v := G.graph.mem_edgeFinset.1 he
      rcases lt_trichotomy u v with hlt | heq | hgt
      · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
      · exact (G.graph.ne_of_adj hadj heq).elim
      · exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, hadj.symm⟩, Sym2.eq_swap⟩

/-- Vertical length of an edge `(i, j)` (`i < j`, `G.Adj i j`) under stacking `σ`. -/
noncomputable def edgeLength [DecidableRel G.graph.Adj] (σ : G.ChartStacking) (i j : Fin n)
    (hij : i < j) (hadj : G.graph.Adj i j) : ℝ :=
  let b := G.rightIdx i j hij hadj
  let b' := G.leftIdx i j hij hadj
  linkLengthAt (G.interHeight i j)
    (G.blockCenterR i b ((σ i).posR b).val)
    (G.blockCenterL j b' ((σ j).posL b').val)

/-- Vertical length of an unordered edge pair `(i, j)` (returns `0` if not a directed edge). -/
noncomputable def edgeLengthOrZero [DecidableRel G.graph.Adj] (σ : G.ChartStacking)
    (p : Fin n × Fin n) : ℝ :=
  if h : p.1 < p.2 ∧ G.graph.Adj p.1 p.2 then
    G.edgeLength σ p.1 p.2 h.1 h.2
  else
    0

/-- Total vertical link length of a chart stacking `σ`. -/
noncomputable def totalVerticalLength [DecidableRel G.graph.Adj] (σ : G.ChartStacking) : ℝ :=
  ∑ p ∈ G.directedEdges, G.edgeLengthOrZero σ p

/-- Minimum achievable total vertical link length over all valid chart stackings. -/
noncomputable def minVerticalLength [DecidableRel G.graph.Adj] : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty (G.totalVerticalLength)

theorem minVerticalLength_le [DecidableRel G.graph.Adj] (σ : G.ChartStacking) :
    G.minVerticalLength ≤ G.totalVerticalLength σ :=
  Finset.inf'_le G.totalVerticalLength (Finset.mem_univ σ)

theorem exists_minVerticalLength [DecidableRel G.graph.Adj] :
    ∃ σ : G.ChartStacking, G.totalVerticalLength σ = G.minVerticalLength := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty G.totalVerticalLength
  exact ⟨σ, hσ.symm⟩

theorem isLeast_minVerticalLength [DecidableRel G.graph.Adj] :
    IsLeast (Set.range G.totalVerticalLength) G.minVerticalLength := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := G.exists_minVerticalLength
    exact ⟨σ, hσ⟩
  · rintro _ ⟨σ, rfl⟩
    exact G.minVerticalLength_le σ

/-! ### Decomposition into Independent Block Costs and Dependent Edge Costs -/

/-- Cost `λ(l_p, k)` of placing leftward block `p` of bar `j` at position `k` (`0` if dependent). -/
noncomputable def indepBlockCostL [DecidableRel G.graph.Adj] (j : Fin n)
    (p : Fin (G.leftNeighbors j).length) (k : ℕ) : ℝ :=
  let i := (G.leftNeighbors j)[p.val]
  have hmem : i ∈ G.leftNeighbors j := List.getElem_mem p.isLt
  have hij : i < j ∧ G.graph.Adj i j := (G.mem_leftNeighbors).1 hmem
  propIte (G.IsIndependentLink i j hij.1 hij.2)
    |G.indepTarget i j hij.1 hij.2 - G.blockCenterL j p k|
    0

/-- Cost `λ(r_q, k)` of placing rightward block `q` of bar `i` at position `k` (`0` if
dependent). -/
noncomputable def indepBlockCostR [DecidableRel G.graph.Adj] (i : Fin n)
    (q : Fin (G.rightNeighbors i).length) (k : ℕ) : ℝ :=
  let j := (G.rightNeighbors i)[q.val]
  have hmem : j ∈ G.rightNeighbors i := List.getElem_mem q.isLt
  have hij : i < j ∧ G.graph.Adj i j := (G.mem_rightNeighbors).1 hmem
  propIte (G.IsIndependentLink i j hij.1 hij.2)
    |G.indepTarget i j hij.1 hij.2 - G.blockCenterR i q k|
    0

lemma indepBlockCostL_eq [DecidableRel G.graph.Adj] (j : Fin n)
    (p : Fin (G.leftNeighbors j).length) (k : ℕ) :
    let i := (G.leftNeighbors j)[p.val]
    have hij : i < j ∧ G.graph.Adj i j := (G.mem_leftNeighbors).1 (List.getElem_mem p.isLt)
    G.indepBlockCostL j p k =
      propIte (G.IsIndependentLink i j hij.1 hij.2)
        |G.indepTarget i j hij.1 hij.2 - G.blockCenterL j p k| 0 := by
  unfold indepBlockCostL; rfl

lemma indepBlockCostR_eq [DecidableRel G.graph.Adj] (i : Fin n)
    (q : Fin (G.rightNeighbors i).length) (k : ℕ) :
    let j := (G.rightNeighbors i)[q.val]
    have hij : i < j ∧ G.graph.Adj i j := (G.mem_rightNeighbors).1 (List.getElem_mem q.isLt)
    G.indepBlockCostR i q k =
      propIte (G.IsIndependentLink i j hij.1 hij.2)
        |G.indepTarget i j hij.1 hij.2 - G.blockCenterR i q k| 0 := by
  unfold indepBlockCostR; rfl

/-- Total independent-block cost incurred by a single bar stacking `s` at bar `j`. -/
noncomputable def barIndepCost [DecidableRel G.graph.Adj] (j : Fin n)
    (s : BarStacking (G.leftNeighbors j).length (G.rightNeighbors j).length) : ℝ :=
  (∑ p : Fin (G.leftNeighbors j).length, G.indepBlockCostL j p (s.posL p).val) +
  (∑ q : Fin (G.rightNeighbors j).length, G.indepBlockCostR j q (s.posR q).val)

lemma barIndepCost_eq [DecidableRel G.graph.Adj] (j : Fin n)
    (s : BarStacking (G.leftNeighbors j).length (G.rightNeighbors j).length) :
    G.barIndepCost j s =
      (∑ p : Fin (G.leftNeighbors j).length, G.indepBlockCostL j p (s.posL p).val) +
      (∑ q : Fin (G.rightNeighbors j).length, G.indepBlockCostR j q (s.posR q).val) := by
  unfold barIndepCost; rfl

/-- Cost of a dependent edge `{i, j}` (`i < j`) when its blocks are at positions `k₁` in `B_i`
and `k₂` in `B_j`. -/
noncomputable def depEdgeLambda [DecidableRel G.graph.Adj] (i j : Fin n) (hij : i < j)
    (hadj : G.graph.Adj i j) (k₁ k₂ : ℕ) : ℝ :=
  linkLengthAt (G.interHeight i j)
    (G.blockCenterR i (G.rightIdx i j hij hadj) k₁)
    (G.blockCenterL j (G.leftIdx i j hij hadj) k₂)

lemma depEdgeLambda_eq [DecidableRel G.graph.Adj] (i j : Fin n) (hij : i < j)
    (hadj : G.graph.Adj i j) (k₁ k₂ : ℕ) :
    G.depEdgeLambda i j hij hadj k₁ k₂ =
      linkLengthAt (G.interHeight i j)
        (G.blockCenterR i (G.rightIdx i j hij hadj) k₁)
        (G.blockCenterL j (G.leftIdx i j hij hadj) k₂) := by
  unfold depEdgeLambda; rfl

lemma edgeLengthOrZero_eq_depEdgeLambda [DecidableRel G.graph.Adj] (σ : G.ChartStacking)
    {i j : Fin n} (hij : i < j) (hadj : G.graph.Adj i j) :
    G.edgeLengthOrZero σ (i, j) =
      G.depEdgeLambda i j hij hadj
        ((σ i).posR (G.rightIdx i j hij hadj)).val
        ((σ j).posL (G.leftIdx i j hij hadj)).val := by
  unfold edgeLengthOrZero edgeLength depEdgeLambda
  rw [dite_eq_left ⟨hij, hadj⟩]

/-- Dependent degree of a bar `v`: number of dependent links incident to `v`. -/
noncomputable def depDegree [DecidableRel G.graph.Adj] (v : Fin n) : ℕ :=
  let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel G.dependentGraph.Adj
  G.dependentGraph.degree v

lemma depDegree_le_maxDepDegree [DecidableRel G.graph.Adj] (v : Fin n) :
    G.depDegree v ≤ G.maxDepDegree := by
  unfold depDegree maxDepDegree
  let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel G.dependentGraph.Adj
  exact G.dependentGraph.degree_le_maxDegree v

lemma depDegree_le_degree [DecidableRel G.graph.Adj] (v : Fin n) :
    G.depDegree v ≤ G.graph.degree v := by
  unfold depDegree
  let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel G.dependentGraph.Adj
  exact SimpleGraph.degree_le_of_le G.dependentGraph_le

lemma depDegree_eq_card_filter [DecidableRel G.graph.Adj] (v : Fin n) :
    G.depDegree v =
      (@Finset.filter (Fin n) (fun u => G.dependentGraph.Adj v u)
        (fun _ => Classical.propDecidable _) Finset.univ).card := by
  unfold depDegree
  let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel G.dependentGraph.Adj
  rw [← G.dependentGraph.card_neighborFinset_eq_degree v]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset]

lemma maxDepDegree_le_of_forall_depDegree_le [DecidableRel G.graph.Adj] {k : ℕ}
    (h : ∀ v : Fin n, G.depDegree v ≤ k) : G.maxDepDegree ≤ k := by
  unfold maxDepDegree
  let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel G.dependentGraph.Adj
  exact SimpleGraph.maxDegree_le_of_forall_degree_le _ _ h

/-- Fundamental cost decomposition: total vertical link length equals the sum of all per-bar
independent block costs plus the sum of all dependent link costs. -/
theorem totalVerticalLength_eq_indep_add_dep [DecidableRel G.graph.Adj] (σ : G.ChartStacking) :
    G.totalVerticalLength σ =
      (∑ j : Fin n, G.barIndepCost j (σ j)) +
      (∑ p ∈ G.depDirectedEdges, G.edgeLengthOrZero σ p) := by
  let _ : DecidableRel G.dependentGraph.Adj := Classical.decRel G.dependentGraph.Adj
  let indepEdges := G.directedEdges.filter fun p => ¬ G.dependentGraph.Adj p.1 p.2
  let depEdges := G.directedEdges.filter fun p => G.dependentGraph.Adj p.1 p.2
  have hdep_eq : depEdges = G.depDirectedEdges := by
    ext p
    simp only [depEdges, directedEdges, mem_depDirectedEdges, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨⟨hlt, _⟩, hdep⟩ => ⟨hlt, hdep⟩,
      fun ⟨hlt, hdep⟩ => ⟨⟨hlt, G.dependentGraph_le hdep⟩, hdep⟩⟩
  have hsplit : G.totalVerticalLength σ =
      (∑ p ∈ indepEdges, G.edgeLengthOrZero σ p) +
      (∑ p ∈ G.depDirectedEdges, G.edgeLengthOrZero σ p) := by
    unfold totalVerticalLength
    rw [← hdep_eq, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not G.directedEdges
      (fun p => G.dependentGraph.Adj p.1 p.2) (G.edgeLengthOrZero σ)).symm
  rw [hsplit]
  congr 1
  have hind_sum :
      ∑ p ∈ indepEdges, G.edgeLengthOrZero σ p =
      (∑ p ∈ G.directedEdges,
        if h : p.1 < p.2 ∧ G.graph.Adj p.1 p.2 then
          propIte (G.IsIndependentLink p.1 p.2 h.1 h.2)
            |G.indepTarget p.1 p.2 h.1 h.2 -
              G.blockCenterR p.1 (G.rightIdx p.1 p.2 h.1 h.2)
                ((σ p.1).posR (G.rightIdx p.1 p.2 h.1 h.2)).val|
            0
        else 0) +
      (∑ p ∈ G.directedEdges,
        if h : p.1 < p.2 ∧ G.graph.Adj p.1 p.2 then
          propIte (G.IsIndependentLink p.1 p.2 h.1 h.2)
            |G.indepTarget p.1 p.2 h.1 h.2 -
              G.blockCenterL p.2 (G.leftIdx p.1 p.2 h.1 h.2)
                ((σ p.2).posL (G.leftIdx p.1 p.2 h.1 h.2)).val|
            0
        else 0) := by
    rw [← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmem : p.1 < p.2 ∧ G.graph.Adj p.1 p.2 := (Finset.mem_filter.1 hp).2
    rw [dite_eq_left hmem, dite_eq_left hmem]
    unfold edgeLengthOrZero edgeLength
    rw [dite_eq_left hmem]
    by_cases hind : G.IsIndependentLink p.1 p.2 hmem.1 hmem.2
    · have hndep : ¬ G.dependentGraph.Adj p.1 p.2 := by
        rw [G.dependentGraph_adj_iff_of_lt hmem.1]
        rintro ⟨_, hd⟩
        exact hd hind
      rw [ite_eq_left hndep, propIte_pos hind, propIte_pos hind]
      exact G.linkLengthAt_eq_indepTarget p.1 p.2 hmem.1 hmem.2 hind
        (Nat.le_of_lt_succ ((σ p.1).posR _).isLt)
        (Nat.le_of_lt_succ ((σ p.2).posL _).isLt)
    · have hdep : G.dependentGraph.Adj p.1 p.2 :=
        (G.dependentGraph_adj_iff_of_lt hmem.1).2 ⟨hmem.2, hind⟩
      rw [ite_eq_right (not_not.2 hdep), propIte_neg hind, propIte_neg hind, add_zero]
  rw [hind_sum]
  have hR :
      (∑ p ∈ G.directedEdges,
        if h : p.1 < p.2 ∧ G.graph.Adj p.1 p.2 then
          propIte (G.IsIndependentLink p.1 p.2 h.1 h.2)
            |G.indepTarget p.1 p.2 h.1 h.2 -
              G.blockCenterR p.1 (G.rightIdx p.1 p.2 h.1 h.2)
                ((σ p.1).posR (G.rightIdx p.1 p.2 h.1 h.2)).val|
            0
        else 0) =
      ∑ i : Fin n, ∑ q : Fin (G.rightNeighbors i).length,
        G.indepBlockCostR i q ((σ i).posR q).val := by
    trans ∑ x : (Σ i : Fin n, Fin (G.rightNeighbors i).length),
        G.indepBlockCostR x.1 x.2 ((σ x.1).posR x.2).val
    · refine Finset.sum_bij (fun p hp =>
          let h := (Finset.mem_filter.1 hp).2
          (⟨p.1, G.rightIdx p.1 p.2 h.1 h.2⟩ : Σ i : Fin n, Fin (G.rightNeighbors i).length))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.1 hp₁).2
        have h2 := (Finset.mem_filter.1 hp₂).2
        have hfst : p₁.1 = p₂.1 := congrArg Sigma.fst heq
        cases p₁ with | mk a₁ b₁ =>
        cases p₂ with | mk a₂ b₂ =>
        dsimp only at hfst
        subst hfst
        have hsnd : G.rightIdx a₁ b₁ h1.1 h1.2 = G.rightIdx a₁ b₂ h2.1 h2.2 :=
          eq_of_heq (Sigma.mk.inj_iff.1 heq).2
        have hb : b₁ = b₂ := by
          have := congrArg (fun q : Fin (G.rightNeighbors a₁).length =>
            (G.rightNeighbors a₁)[q.val]) hsnd
          simpa using this
        subst hb
        rfl
      · intro ⟨i, q⟩ _
        set j := (G.rightNeighbors i)[q.val]
        have hjmem : j ∈ G.rightNeighbors i := List.getElem_mem q.isLt
        have hij : i < j ∧ G.graph.Adj i j := (G.mem_rightNeighbors).1 hjmem
        refine ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩, ?_⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact G.rightIdx_getElem i q
      · intro p hp
        have h := (Finset.mem_filter.1 hp).2
        rw [dite_eq_left h]
        unfold indepBlockCostR
        simp only [getElem_rightIdx]
    · exact Fintype.sum_sigma _
  have hL :
      (∑ p ∈ G.directedEdges,
        if h : p.1 < p.2 ∧ G.graph.Adj p.1 p.2 then
          propIte (G.IsIndependentLink p.1 p.2 h.1 h.2)
            |G.indepTarget p.1 p.2 h.1 h.2 -
              G.blockCenterL p.2 (G.leftIdx p.1 p.2 h.1 h.2)
                ((σ p.2).posL (G.leftIdx p.1 p.2 h.1 h.2)).val|
            0
        else 0) =
      ∑ j : Fin n, ∑ p : Fin (G.leftNeighbors j).length,
        G.indepBlockCostL j p ((σ j).posL p).val := by
    trans ∑ x : (Σ j : Fin n, Fin (G.leftNeighbors j).length),
        G.indepBlockCostL x.1 x.2 ((σ x.1).posL x.2).val
    · refine Finset.sum_bij (fun p hp =>
          let h := (Finset.mem_filter.1 hp).2
          (⟨p.2, G.leftIdx p.1 p.2 h.1 h.2⟩ : Σ j : Fin n, Fin (G.leftNeighbors j).length))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.1 hp₁).2
        have h2 := (Finset.mem_filter.1 hp₂).2
        have hfst : p₁.2 = p₂.2 := congrArg Sigma.fst heq
        cases p₁ with | mk a₁ b₁ =>
        cases p₂ with | mk a₂ b₂ =>
        dsimp only at hfst
        subst hfst
        have hsnd : G.leftIdx a₁ b₁ h1.1 h1.2 = G.leftIdx a₂ b₁ h2.1 h2.2 :=
          eq_of_heq (Sigma.mk.inj_iff.1 heq).2
        have ha : a₁ = a₂ := by
          have := congrArg (fun p : Fin (G.leftNeighbors b₁).length =>
            (G.leftNeighbors b₁)[p.val]) hsnd
          simpa using this
        subst ha
        rfl
      · intro ⟨j, p⟩ _
        set i := (G.leftNeighbors j)[p.val]
        have himem : i ∈ G.leftNeighbors j := List.getElem_mem p.isLt
        have hij : i < j ∧ G.graph.Adj i j := (G.mem_leftNeighbors).1 himem
        refine ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩, ?_⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact G.leftIdx_getElem j p
      · intro p hp
        have h := (Finset.mem_filter.1 hp).2
        rw [dite_eq_left h]
        unfold indepBlockCostL
        simp only [getElem_leftIdx]
    · exact Fintype.sum_sigma _
  rw [hR, hL, add_comm]
  simp only [barIndepCost, Finset.sum_add_distrib]

/-- When there are no dependent links, the minimum vertical length decomposes completely as a
sum of independent per-bar minima. -/
theorem minVerticalLength_eq_sum_bars_of_no_dep [DecidableRel G.graph.Adj]
    (hnodep : G.dependentGraph = ⊥) :
    G.minVerticalLength =
      ∑ j : Fin n,
        Finset.inf' Finset.univ Finset.univ_nonempty (G.barIndepCost j) := by
  have hdep_empty : G.depDirectedEdges = ∅ := by
    ext p
    simp [mem_depDirectedEdges, hnodep]
  have htot : ∀ σ : G.ChartStacking,
      G.totalVerticalLength σ = ∑ j : Fin n, G.barIndepCost j (σ j) := by
    intro σ
    rw [G.totalVerticalLength_eq_indep_add_dep σ, hdep_empty, Finset.sum_empty, add_zero]
  apply le_antisymm
  · choose s hs using fun j : Fin n =>
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (G.barIndepCost j)
    calc
      G.minVerticalLength ≤ G.totalVerticalLength s := G.minVerticalLength_le s
      _ = ∑ j : Fin n, G.barIndepCost j (s j) := htot s
      _ = ∑ j : Fin n, Finset.inf' Finset.univ Finset.univ_nonempty (G.barIndepCost j) := by
        refine Finset.sum_congr rfl fun j _ => (hs j).2.symm
  · obtain ⟨σ, hσ⟩ := G.exists_minVerticalLength
    rw [← hσ, htot σ]
    exact Finset.sum_le_sum fun j _ => Finset.inf'_le (G.barIndepCost j) (Finset.mem_univ (σ j))

end LinkedBarChart

end Papers.arxiv_2511_16812
