module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, Eric O.
   Andriantiana, "On the average size of $1$-nearly independent vertex sets in graphs",
   arXiv:2510.23670, https://arxiv.org/abs/2510.23670. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2510_23670.SpecialGraphs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Extremal $n$-Vertex Trees for the Average Size of $1$-Nearly Independent Sets

This module formalizes the tree results of Dossou-Olory and Andriantiana, *On the average size of
$1$-nearly independent vertex sets in graphs* (`arXiv:2510.23670`): the path count formula for
$\sigma_1(P_n)$, the upper bound on $av_1(T)$ in terms of the minimum internal degree $\delta'(T)$,
the sharp upper bound $av_1(T) \le 2 + \max(n - 3, 0) / 2$ (with equality if and only if $T$ is
isomorphic to $P_2$ or $P_3$, and strict inequality $av_1(T) < (n + 1)/2$ for all $n \ge 4$), the
subdivided star $R_n$ and its closed-form and asymptotic behavior, the existence of
$\delta_n \in (0, 1/2)$ with $\max_T av_1(T) = n/2 + \delta_n$ for $n > 8$, and the conjecture that
$R_n$ maximizes $av_1$ among all $n$-vertex trees for $n \ge 4$.

## Main declarations

- `sigma_one_pathGraph_formula`: $\sigma_1(P_n) = \sum_{j=1}^{n-1} \sigma_0(P_{j-2})
  \sigma_0(P_{n-2-j})$.
- `internalVertices`, `minInternalDegree`, `avgSize_one_le_two_add_sub_minInternalDegree`: upper
  bound $av_1(T) \le 2 + (n - \delta'(T) - 1)/2$ for trees with internal vertices.
- `avgSize_one_le_two_add_max_sub_three`, `avgSize_one_lt_half_add_one_of_four_le`,
  `avgSize_one_eq_two_add_max_sub_three_iff`: sharp upper bound $2 + \max(n - 3, 0)/2$ on
  $n$-vertex trees and exact characterization of equality ($P_2$ and $P_3$ only).
- `subdividedStar`, `isTree_subdividedStar`, `sigma_one_subdividedStar`,
  `sizeSum_one_subdividedStar`, `avgSize_one_subdividedStar`,
  `avgSize_one_subdividedStar_gt_half_iff`, `tendsto_avgSize_one_subdividedStar_sub`:
  construction and exact analysis of the subdivided star $R_n$.
- `maxTreeAvgSizeOne`, `maxTreeAvgSizeOne_bounds_of_eight_lt`,
  `maxTreeAvgSizeOne_eq_half_add_delta`, `tendsto_maxTreeAvgSizeOne_sub_upper`,
  `tendsto_maxTreeAvgSizeOne_div_lower`, `tendsto_maxTreeAvgSizeOne_div_upper`: bounds and
  asymptotics for the maximum over $n$-vertex trees.
- `subdividedStarMaxTreeConjecture`, `subdividedStarMaxTreeConjecture_iff_forall_fintype`:
  conjecture that $R_n$ maximizes $av_1$ over $n$-vertex trees for $n \ge 4$.

## Source correspondence

- Section 2 (`\label{Sect:Prelim}`): inline $\sigma_1(P_n)$ formula (lines 301--305).
- Section 4 (`\label{sect:tree}`): internal vertices, Proposition (lines 904--917), Corollary
  (lines 921--927), subdivided star $R_n$ and identities `\eqref{Eq:n1}` and `\eqref{Eq:Minfn}`
  (lines 932--981), Theorem (lines 983--985), and Conjecture (lines 990--992).

## Formalization notes

- In Corollary 13 (line 926 of `nearly_vertex.tex`), $P_4$ is listed alongside $P_2$
  and $P_3$ as attaining $2 + \max(n - 3, 0)/2 = 5/2$; in fact $av_1(P_4) = 12/5 < 5/2$, and
  `avgSize_one_eq_two_add_max_sub_three_iff` characterizes equality by $T \simeq P_2$ or
  $T \simeq P_3$.
-/

public section

namespace Papers.arxiv_2510_23670

open Finset Filter SimpleGraph Topology

section PathFormula

private def pathEdgeOfIco (n j : ℕ) (hj : j ∈ Finset.Ico 1 n) : Sym2 (Fin n) :=
  s(⟨j - 1, by rw [Finset.mem_Ico] at hj; omega⟩, ⟨j, by rw [Finset.mem_Ico] at hj; omega⟩)

private lemma pathEdgeOfIco_mem_edgeFinset {n j : ℕ} (hj : j ∈ Finset.Ico 1 n) :
    pathEdgeOfIco n j hj ∈ (SimpleGraph.pathGraph n).edgeFinset := by
  rw [Finset.mem_Ico] at hj
  rw [SimpleGraph.mem_edgeFinset]
  change (SimpleGraph.pathGraph n).Adj ⟨j - 1, _⟩ ⟨j, _⟩
  rw [SimpleGraph.pathGraph_adj]
  left; dsimp only; omega

private lemma pathEdgeOfIco_inj {n i j : ℕ} (hi : i ∈ Finset.Ico 1 n) (hj : j ∈ Finset.Ico 1 n)
    (heq : pathEdgeOfIco n i hi = pathEdgeOfIco n j hj) : i = j := by
  rw [Finset.mem_Ico] at hi hj
  simp only [pathEdgeOfIco, Sym2.eq_iff, Fin.mk.injEq] at heq
  omega

private lemma mem_edgeNeighborFinset_pathEdgeOfIco_iff {n j : ℕ} (hj : j ∈ Finset.Ico 1 n)
    (w : Fin n) :
    w ∈ edgeNeighborFinset (SimpleGraph.pathGraph n) (pathEdgeOfIco n j hj) ↔
      ¬(w.val + 3 ≤ j ∨ j + 2 ≤ w.val) := by
  rw [Finset.mem_Ico] at hj
  simp only [pathEdgeOfIco, edgeNeighborFinset_mk, Finset.mem_union,
    SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  omega

private def pathDeleteEdgeIso (n j : ℕ) (hj : j ∈ Finset.Ico 1 n) :
    deleteVerts (SimpleGraph.pathGraph n)
      (edgeNeighborFinset (SimpleGraph.pathGraph n) (pathEdgeOfIco n j hj)) ≃g
    (SimpleGraph.pathGraph (j - 2) ⊕g SimpleGraph.pathGraph (n - 2 - j)) where
  toEquiv :=
    { toFun := fun ⟨w, hw⟩ ↦
        have hbounds : w.val + 3 ≤ j ∨ j + 2 ≤ w.val := by
          have hnot : w ∉ edgeNeighborFinset (SimpleGraph.pathGraph n) (pathEdgeOfIco n j hj) :=
            hw
          rw [mem_edgeNeighborFinset_pathEdgeOfIco_iff] at hnot
          push Not at hnot; exact hnot
        if hlt : w.val + 3 ≤ j then Sum.inl ⟨w.val, by omega⟩
        else Sum.inr ⟨w.val - (j + 2), by have := w.isLt; omega⟩
      invFun := fun
        | Sum.inl ⟨a, ha⟩ =>
          ⟨⟨a, by rw [Finset.mem_Ico] at hj; omega⟩, by
            change _ ∉ edgeNeighborFinset _ _; rw [mem_edgeNeighborFinset_pathEdgeOfIco_iff]
            dsimp only; omega⟩
        | Sum.inr ⟨b, hb⟩ =>
          ⟨⟨b + j + 2, by rw [Finset.mem_Ico] at hj; omega⟩, by
            change _ ∉ edgeNeighborFinset _ _; rw [mem_edgeNeighborFinset_pathEdgeOfIco_iff]
            dsimp only; omega⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        dsimp only; split_ifs with hlt
        · ext; rfl
        · have hnot : w ∉ edgeNeighborFinset (SimpleGraph.pathGraph n) (pathEdgeOfIco n j hj) := hw
          rw [mem_edgeNeighborFinset_pathEdgeOfIco_iff] at hnot
          ext; dsimp only; omega
      right_inv := fun z ↦ by
        rcases z with ⟨a, ha⟩ | ⟨b, hb⟩
        · dsimp only
          rw [dite_eq_left_of_eq_true (eq_true (by omega : a + 3 ≤ j))]
        · dsimp only
          rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ (b + j + 2 + 3 ≤ j)))]
          congr 1; ext; dsimp only; omega }
  map_rel_iff' := by
    intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    have hnot₁ : w₁ ∉ edgeNeighborFinset (SimpleGraph.pathGraph n) (pathEdgeOfIco n j hj) := hw₁
    have hnot₂ : w₂ ∉ edgeNeighborFinset (SimpleGraph.pathGraph n) (pathEdgeOfIco n j hj) := hw₂
    rw [mem_edgeNeighborFinset_pathEdgeOfIco_iff] at hnot₁ hnot₂
    push Not at hnot₁ hnot₂
    have hw₁_lt := w₁.isLt; have hw₂_lt := w₂.isLt
    change (SimpleGraph.pathGraph (j - 2) ⊕g SimpleGraph.pathGraph (n - 2 - j)).Adj
      (if hlt : w₁.val + 3 ≤ j then Sum.inl ⟨w₁.val, by omega⟩
        else Sum.inr ⟨w₁.val - (j + 2), by omega⟩)
      (if hlt : w₂.val + 3 ≤ j then Sum.inl ⟨w₂.val, by omega⟩
        else Sum.inr ⟨w₂.val - (j + 2), by omega⟩) ↔
      (SimpleGraph.pathGraph n).Adj w₁ w₂
    by_cases hl1 : w₁.val + 3 ≤ j <;> by_cases hl2 : w₂.val + 3 ≤ j
    · simp only [hl1, hl2, ↓reduceDIte, SimpleGraph.sum_adj, SimpleGraph.pathGraph_adj]
    · have hw₂_ge : j + 2 ≤ w₂.val := by omega
      simp only [hl1, hl2, ↓reduceDIte, SimpleGraph.sum_adj, false_iff,
        SimpleGraph.pathGraph_adj]
      omega
    · have hw₁_ge : j + 2 ≤ w₁.val := by omega
      simp only [hl1, hl2, ↓reduceDIte, SimpleGraph.sum_adj, false_iff,
        SimpleGraph.pathGraph_adj]
      omega
    · have hw₁_ge : j + 2 ≤ w₁.val := by omega
      have hw₂_ge : j + 2 ≤ w₂.val := by omega
      simp only [hl1, hl2, ↓reduceDIte, SimpleGraph.sum_adj, SimpleGraph.pathGraph_adj]
      omega

/-- The path graph $P_n$ satisfies
$\sigma_1(P_n) = \sum_{j=1}^{n-1} \sigma_0(P_{j-2}) \sigma_0(P_{n-2-j})$. -/
theorem sigma_one_pathGraph_formula (n : ℕ) :
    sigma (SimpleGraph.pathGraph n) 1 =
      ∑ j ∈ Finset.Ico 1 n,
        sigma (SimpleGraph.pathGraph (j - 2)) 0 * sigma (SimpleGraph.pathGraph (n - 2 - j)) 0 := by
  rw [sigma_one_eq_sum_edges]
  refine (Finset.sum_bij (fun j hj ↦ pathEdgeOfIco n j hj)
    (fun _ hj ↦ pathEdgeOfIco_mem_edgeFinset hj)
    (fun _ hi _ hj h ↦ pathEdgeOfIco_inj hi hj h) ?_ ?_).symm
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (SimpleGraph.pathGraph n).Adj u v := SimpleGraph.mem_edgeFinset.mp he
      rw [SimpleGraph.pathGraph_adj] at hadj
      rcases hadj with huv | hvu
      · refine ⟨v.val, Finset.mem_Ico.mpr ⟨by omega, v.isLt⟩, ?_⟩
        simp only [pathEdgeOfIco, Sym2.eq_iff, Fin.ext_iff]
        left
        exact ⟨by omega, trivial⟩
      · refine ⟨u.val, Finset.mem_Ico.mpr ⟨by omega, u.isLt⟩, ?_⟩
        simp only [pathEdgeOfIco, Sym2.eq_iff, Fin.ext_iff]
        right
        exact ⟨by omega, trivial⟩
  · intro j hj
    rw [sigma_iso (pathDeleteEdgeIso n j hj) 0, sigma_zero_sum]

end PathFormula

section TreeUpperBounds

/-- The finset of internal vertices (vertices of degree strictly greater than $1$) of a finite
simple graph $G$. -/
def internalVertices {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter (fun v ↦ 1 < G.degree v)

@[simp]
theorem mem_internalVertices {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} : v ∈ internalVertices G ↔ 1 < G.degree v := by
  simp [internalVertices]

/-- The minimum degree $\delta'(G)$ among internal vertices of $G$ (and $0$ when $G$ has no
internal vertices). -/
def minInternalDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  if h : (internalVertices G).Nonempty then
    (internalVertices G).inf' h (fun v ↦ G.degree v)
  else 0

theorem minInternalDegree_le_of_one_lt_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hv : 1 < G.degree v) :
    minInternalDegree G ≤ G.degree v := by
  have hmem : v ∈ internalVertices G := mem_internalVertices.mpr hv
  have hne : (internalVertices G).Nonempty := ⟨v, hmem⟩
  rw [minInternalDegree, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le _ hmem

theorem two_le_minInternalDegree_of_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : (internalVertices G).Nonempty) :
    2 ≤ minInternalDegree G := by
  rw [minInternalDegree, dite_eq_left_of_eq_true (eq_true hne), Finset.le_inf'_iff]
  intro v hv
  have hdeg := mem_internalVertices.mp hv
  omega

private lemma exists_internalVertex_of_isTree_four_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 4 ≤ Fintype.card V) :
    (internalVertices T).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hdeg_le : ∀ v : V, T.degree v ≤ 1 := by
    intro v; by_contra hgt
    have hv : v ∈ internalVertices T := mem_internalVertices.mpr (by omega)
    rw [hemp] at hv; exact Finset.notMem_empty v hv
  have hsum_le : ∑ v : V, T.degree v ≤ Fintype.card V := by
    calc ∑ v : V, T.degree v ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ ↦ hdeg_le v
      _ = Fintype.card V := by simp
  have hsum_eq := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  omega

private lemma disjoint_neighborFinset_of_isTree_adj {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    Disjoint (T.neighborFinset u) (T.neighborFinset v) := by
  classical
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rw [SimpleGraph.mem_neighborFinset] at hwu hwv
  have huw : u ≠ w := T.ne_of_adj hwu
  have hvw : v ≠ w := T.ne_of_adj hwv
  have huv : u ≠ v := T.ne_of_adj hadj
  refine hT.isAcyclic (Walk.cons hadj (Walk.cons hwv (Walk.cons hwu.symm Walk.nil))) ?_
  simp [Walk.isCycle_def, Walk.isTrail_def, huv, huw, hvw, huv.symm, huw.symm]

private lemma card_edgeNeighborFinset_of_isTree_adj {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    (edgeNeighborFinset T s(u, v)).card = T.degree u + T.degree v := by
  rw [edgeNeighborFinset_mk,
    Finset.card_union_of_disjoint (disjoint_neighborFinset_of_isTree_adj hT hadj.symm),
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
    Nat.add_comm]

private lemma one_le_degree_of_adj {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {u v : V} (hadj : T.Adj u v) :
    1 ≤ T.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset T u v).mpr hadj⟩

private lemma exists_internal_endpoint_of_isTree_adj {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hne : (internalVertices T).Nonempty) {u v : V} (hadj : T.Adj u v) :
    1 < T.degree u ∨ 1 < T.degree v := by
  by_contra hnot; push Not at hnot
  obtain ⟨w, hw⟩ := hne
  have hw_deg : 1 < T.degree w := mem_internalVertices.mp hw
  have hstep : ∀ {a b : V}, (a = u ∨ a = v) → T.Adj a b → b = u ∨ b = v := by
    intro a b ha hab
    rcases ha with rfl | rfl
    · have h1 : (T.neighborFinset a).card ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hnot.1
      exact Or.inr (Finset.card_le_one.mp h1 b
        ((SimpleGraph.mem_neighborFinset T a b).mpr hab) v
        ((SimpleGraph.mem_neighborFinset T a v).mpr hadj))
    · have h1 : (T.neighborFinset a).card ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hnot.2
      exact Or.inl (Finset.card_le_one.mp h1 b
        ((SimpleGraph.mem_neighborFinset T a b).mpr hab) u
        ((SimpleGraph.mem_neighborFinset T a u).mpr hadj.symm))
  have hwalk_uv : ∀ {a b : V}, T.Walk a b → (a = u ∨ a = v) → b = u ∨ b = v := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih => exact fun hx ↦ ih (hstep hx hxy)
  have hreach_uv : ∀ x : V, x = u ∨ x = v := by
    intro x
    obtain ⟨q⟩ := hT.connected u x
    exact hwalk_uv q (Or.inl rfl)
  have hcard_le2 : Fintype.card V ≤ 2 := by
    classical
    calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ ≤ ({u, v} : Finset V).card := Finset.card_le_card fun x _ ↦ by
          rcases hreach_uv x with rfl | rfl <;> simp
      _ ≤ 2 := Finset.card_le_two
  have hdeg_le_card : T.degree w < Fintype.card V := T.degree_lt_card_verts w
  omega

/-- For any $n$-vertex tree $T$ with at least one internal vertex and minimum internal degree
$\delta'(T)$, $av_1(T) \le 2 + (n - \delta'(T) - 1)/2$. -/
theorem avgSize_one_le_two_add_sub_minInternalDegree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hne : (internalVertices T).Nonempty) :
    avgSize T 1 ≤ 2 + ((Fintype.card V : ℚ) - (minInternalDegree T : ℚ) - 1) / 2 := by
  classical
  have hT_ne : T ≠ ⊥ := by
    obtain ⟨w, hw⟩ := hne; have hdeg := mem_internalVertices.mp hw
    intro hbot; subst hbot; simp at hdeg
  refine avgSize_one_le_two_add_of_forall_edge T hT_ne fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hu_pos := one_le_degree_of_adj hadj
    have hv_pos := one_le_degree_of_adj hadj.symm
    have hint := exists_internal_endpoint_of_isTree_adj hT hne hadj
    have hdel_le : minInternalDegree T + 1 ≤ (edgeNeighborFinset T s(u, v)).card := by
      rw [card_edgeNeighborFinset_of_isTree_adj hT hadj]
      rcases hint with hu | hv
      · have := minInternalDegree_le_of_one_lt_degree hu; omega
      · have := minInternalDegree_le_of_one_lt_degree hv; omega
    have hsub_le : (edgeNeighborFinset T s(u, v)).card ≤ Fintype.card V := Finset.card_le_univ _
    have hcard_compl :
        Fintype.card ↥((edgeNeighborFinset T s(u, v) : Set V)ᶜ) ≤
          Fintype.card V - minInternalDegree T - 1 := by
      rw [card_compl_finset]; omega
    calc avgSize (deleteVerts T (edgeNeighborFinset T s(u, v))) 0
        ≤ (Fintype.card ↥((edgeNeighborFinset T s(u, v) : Set V)ᶜ) : ℚ) / 2 :=
          avgSize_zero_le_half _
      _ ≤ ((Fintype.card V - minInternalDegree T - 1 : ℕ) : ℚ) / 2 := by gcongr
      _ = ((Fintype.card V : ℚ) - (minInternalDegree T : ℚ) - 1) / 2 := by
          have hle : minInternalDegree T + 1 ≤ Fintype.card V := by omega
          have hsub_eq : Fintype.card V - minInternalDegree T - 1 =
              Fintype.card V - (minInternalDegree T + 1) := by omega
          rw [hsub_eq, Nat.cast_sub hle]; push_cast; ring

/-- Every $n$-vertex tree $T$ satisfies $av_1(T) \le 2 + \max(n - 3, 0)/2$. -/
theorem avgSize_one_le_two_add_max_sub_three {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    avgSize T 1 ≤ 2 + max ((Fintype.card V : ℚ) - 3) 0 / 2 := by
  classical
  have hpos := Fintype.card_pos_iff.mpr hT.connected.nonempty
  by_cases hn4 : 4 ≤ Fintype.card V
  · have hne := exists_internalVertex_of_isTree_four_le hT hn4
    have hmin := two_le_minInternalDegree_of_nonempty hne
    have hprop := avgSize_one_le_two_add_sub_minInternalDegree hT hne
    have hmin_q : (2 : ℚ) ≤ (minInternalDegree T : ℚ) := by exact_mod_cast hmin
    have hle : ((Fintype.card V : ℚ) - (minInternalDegree T : ℚ) - 1) / 2 ≤
        max ((Fintype.card V : ℚ) - 3) 0 / 2 := by
      have : (Fintype.card V : ℚ) - (minInternalDegree T : ℚ) - 1 ≤
          max ((Fintype.card V : ℚ) - 3) 0 := le_trans (by linarith) (le_max_left _ _)
      linarith
    linarith
  · have hn_le3 : Fintype.card V ≤ 3 := by omega
    have hmax0 : max ((Fintype.card V : ℚ) - 3) 0 = 0 := by
      apply max_eq_right
      have : (Fintype.card V : ℚ) ≤ 3 := by exact_mod_cast hn_le3
      linarith
    rw [hmax0, zero_div, add_zero]
    by_cases hbot : T = ⊥
    · rw [avgSize_one_eq_zero_of_eq_bot T hbot]; norm_num
    · rw [← add_zero (2 : ℚ)]
      refine avgSize_one_le_two_add_of_forall_edge T hbot fun e he ↦ ?_
      have htwo := two_le_card_edgeNeighborFinset T he
      have hemp : IsEmpty ↥((edgeNeighborFinset T e : Set V)ᶜ) := by
        refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          have huv : u ≠ v := T.ne_of_adj hadj
          have hwu : w ≠ u := fun h ↦ hw (h ▸ mem_edgeNeighborFinset_of_mem T he
            (Sym2.mem_mk_left u v))
          have hwv : w ≠ v := fun h ↦ hw (h ▸ mem_edgeNeighborFinset_of_mem T he
            (Sym2.mem_mk_right u v))
          have hw_not_adj : ¬T.Adj u w ∧ ¬T.Adj v w := by
            refine ⟨fun h1 ↦ hw ?_, fun h2 ↦ hw ?_⟩
            · rw [Finset.mem_coe, edgeNeighborFinset_mk]
              exact Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset T u w).mpr h1)
            · rw [Finset.mem_coe, edgeNeighborFinset_mk]
              exact Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset T v w).mpr h2)
          have hall : ∀ x : V, x = u ∨ x = v ∨ x = w := by
            intro x; by_contra hx; push Not at hx
            have h4 : ({u, v, w, x} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
            have hvw_ne : v ≠ w := hwv.symm
            have hcard4 : ({u, v, w, x} : Finset V).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm, hx.1.symm]),
                Finset.card_insert_of_notMem (by simp [hvw_ne, hx.2.1.symm]),
                Finset.card_pair (Ne.symm hx.2.2)]
            omega
          obtain ⟨p⟩ := hT.connected u w
          cases p with
          | nil => exact hwu rfl
          | @cons _ z _ huz _ =>
            rcases hall z with rfl | rfl | rfl
            · exact T.ne_of_adj huz rfl
            · have hvw_mem : ∃ y, T.Adj w y := by
                obtain ⟨q⟩ := hT.connected w u
                cases q with
                | nil => exact (hwu rfl).elim
                | @cons _ y _ hwy _ => exact ⟨y, hwy⟩
              obtain ⟨y, hwy⟩ := hvw_mem
              rcases hall y with rfl | rfl | rfl
              · exact hw_not_adj.1 hwy.symm
              · exact hw_not_adj.2 hwy.symm
              · exact T.ne_of_adj hwy rfl
            · exact hw_not_adj.1 huz
      rw [avgSize_zero_of_isEmpty]

/-- Every tree $T$ on $n \ge 4$ vertices satisfies the strict bound $av_1(T) < (n + 1)/2$. -/
theorem avgSize_one_lt_half_add_one_of_four_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 4 ≤ Fintype.card V) :
    avgSize T 1 < ((Fintype.card V : ℚ) + 1) / 2 := by
  classical
  have hne_int := exists_internalVertex_of_isTree_four_le hT hn
  have hT_ne : T ≠ ⊥ := by
    obtain ⟨w, hw⟩ := hne_int; have hdeg := mem_internalVertices.mp hw
    intro hbot; subst hbot; simp at hdeg
  obtain ⟨u, hu⟩ := hne_int
  have hu_deg : 2 ≤ T.degree u := mem_internalVertices.mp hu
  have hex_edge : ∃ e ∈ T.edgeFinset, 4 ≤ (edgeNeighborFinset T e).card := by
    by_cases hnbr : ∃ v, T.Adj u v ∧ 2 ≤ T.degree v
    · obtain ⟨v, hadj, hv_deg⟩ := hnbr
      refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      rw [card_edgeNeighborFinset_of_isTree_adj hT hadj]; omega
    · push Not at hnbr
      have hstep : ∀ {a b : V}, (a = u ∨ T.Adj u a) → T.Adj a b → b = u ∨ T.Adj u b := by
        intro a b ha hab
        rcases ha with rfl | hua
        · exact Or.inr hab
        · have hdeg_a : T.degree a ≤ 1 := by
            have := hnbr a hua; omega
          have h1 : (T.neighborFinset a).card ≤ 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_a
          exact Or.inl (Finset.card_le_one.mp h1 b
            ((SimpleGraph.mem_neighborFinset T a b).mpr hab) u
            ((SimpleGraph.mem_neighborFinset T a u).mpr hua.symm))
      have hwalk_deg : ∀ {a b : V}, T.Walk a b → (a = u ∨ T.Adj u a) → b = u ∨ T.Adj u b := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons x y z hxy _ ih => exact fun hx ↦ ih (hstep hx hxy)
      have hall_v : ∀ x : V, x = u ∨ T.Adj u x := by
        intro x; obtain ⟨p⟩ := hT.connected u x; exact hwalk_deg p (Or.inl rfl)
      have hdeg_u : T.degree u = Fintype.card V - 1 := by
        have hnf : T.neighborFinset u = Finset.univ.erase u := by
          ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
            and_true]
          exact ⟨fun h ↦ (T.ne_of_adj h).symm, fun hne_u ↦ (hall_v x).resolve_left hne_u⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      have hpos_u : 0 < (T.neighborFinset u).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hpos_u
      have hadj : T.Adj u v := (SimpleGraph.mem_neighborFinset T u v).mp hv_mem
      have hv_pos := one_le_degree_of_adj hadj.symm
      refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      rw [card_edgeNeighborFinset_of_isTree_adj hT hadj]; omega
  obtain ⟨e₀, he₀, hcard4⟩ := hex_edge
  have hmin := two_le_minInternalDegree_of_nonempty (exists_internalVertex_of_isTree_four_le hT hn)
  have hB : ∀ e ∈ T.edgeFinset,
      avgSize (deleteVerts T (edgeNeighborFinset T e)) 0 ≤ ((Fintype.card V : ℚ) - 3) / 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj := SimpleGraph.mem_edgeFinset.mp he
      have hint := exists_internal_endpoint_of_isTree_adj hT
        (exists_internalVertex_of_isTree_four_le hT hn) hadj
      have hdel : 3 ≤ (edgeNeighborFinset T s(a, b)).card := by
        rw [card_edgeNeighborFinset_of_isTree_adj hT hadj]
        have ha1 := one_le_degree_of_adj hadj; have hb1 := one_le_degree_of_adj hadj.symm
        rcases hint with ha | hb
        · have := minInternalDegree_le_of_one_lt_degree ha; omega
        · have := minInternalDegree_le_of_one_lt_degree hb; omega
      have hsub := Finset.card_le_univ (edgeNeighborFinset T s(a, b))
      have hcompl : Fintype.card ↥((edgeNeighborFinset T s(a, b) : Set V)ᶜ) ≤
          Fintype.card V - 3 := by
        rw [card_compl_finset]; omega
      calc avgSize (deleteVerts T (edgeNeighborFinset T s(a, b))) 0
          ≤ (Fintype.card ↥((edgeNeighborFinset T s(a, b) : Set V)ᶜ) : ℚ) / 2 :=
            avgSize_zero_le_half _
        _ ≤ ((Fintype.card V - 3 : ℕ) : ℚ) / 2 := by gcongr
        _ = ((Fintype.card V : ℚ) - 3) / 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hlt0 : avgSize (deleteVerts T (edgeNeighborFinset T e₀)) 0 <
      ((Fintype.card V : ℚ) - 3) / 2 := by
    have hsub := Finset.card_le_univ (edgeNeighborFinset T e₀)
    have hcompl : Fintype.card ↥((edgeNeighborFinset T e₀ : Set V)ᶜ) ≤ Fintype.card V - 4 := by
      rw [card_compl_finset]; omega
    calc avgSize (deleteVerts T (edgeNeighborFinset T e₀)) 0
        ≤ (Fintype.card ↥((edgeNeighborFinset T e₀ : Set V)ᶜ) : ℚ) / 2 :=
          avgSize_zero_le_half _
      _ ≤ ((Fintype.card V - 4 : ℕ) : ℚ) / 2 := by gcongr
      _ = ((Fintype.card V : ℚ) - 4) / 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      _ < ((Fintype.card V : ℚ) - 3) / 2 := by linarith
  have hlt := avgSize_one_lt_two_add_of_forall_le_exists_lt T hT_ne hB ⟨e₀, he₀, hlt0⟩
  linarith

/-- The path graph $P_2$ has $av_1(P_2) = 2$. -/
theorem avgSize_one_pathGraph_two : avgSize (SimpleGraph.pathGraph 2) 1 = 2 := by
  rw [SimpleGraph.pathGraph_two_eq_top]
  exact avgSize_one_top (by simp)

/-- The path graph $P_3$ is isomorphic to the star $S_3$ centered at vertex $1$ and has
$av_1(P_3) = 2$. -/
theorem avgSize_one_pathGraph_three : avgSize (SimpleGraph.pathGraph 3) 1 = 2 := by
  have hiso : SimpleGraph.pathGraph 3 ≃g SimpleGraph.starGraph (1 : Fin 3) :=
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide }
  rw [avgSize_iso hiso 1]
  exact avgSize_one_starGraph (1 : Fin 3) (by simp)

/-- The path graph $P_4$ satisfies $av_1(P_4) = 12 / 5$. -/
theorem avgSize_one_pathGraph_four : avgSize (SimpleGraph.pathGraph 4) 1 = 12 / 5 := by
  have hbot0 : SimpleGraph.pathGraph 0 = ⊥ := by ext a; exact Fin.elim0 a
  have hbot1 : SimpleGraph.pathGraph 1 = ⊥ := by ext a b; fin_cases a; fin_cases b; simp
  have h0 : sigma (SimpleGraph.pathGraph 0) 0 = 1 := by rw [hbot0, sigma_zero_bot]; simp
  have h1 : sigma (SimpleGraph.pathGraph 1) 0 = 2 := by rw [hbot1, sigma_zero_bot]; simp
  have hsig : sigma (SimpleGraph.pathGraph 4) 1 = 5 := by
    have hico : Finset.Ico 1 4 = {1, 2, 3} := by decide
    rw [sigma_one_pathGraph_formula, hico, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [h0, h1]
    norm_num
  have hsz : sizeSum (SimpleGraph.pathGraph 4) 1 = 12 := by
    rw [sizeSum_one_eq_sum_edges]
    have hedges : (SimpleGraph.pathGraph 4).edgeFinset =
        {s((0 : Fin 4), 1), s(1, 2), s(2, 3)} := by decide
    have heq0 : edgeNeighborFinset (SimpleGraph.pathGraph 4) s((0 : Fin 4), 1) = {0, 1, 2} := by
      ext x; rw [edgeNeighborFinset_mk]; fin_cases x <;> decide
    have heq1 : edgeNeighborFinset (SimpleGraph.pathGraph 4) s((1 : Fin 4), 2) = {0, 1, 2, 3} := by
      ext x; rw [edgeNeighborFinset_mk]; fin_cases x <;> decide
    have heq2 : edgeNeighborFinset (SimpleGraph.pathGraph 4) s((2 : Fin 4), 3) = {1, 2, 3} := by
      ext x; rw [edgeNeighborFinset_mk]; fin_cases x <;> decide
    have hcard0 : Fintype.card ↥((edgeNeighborFinset (SimpleGraph.pathGraph 4)
        s((0 : Fin 4), 1) : Set (Fin 4))ᶜ) = 1 := by
      rw [card_compl_finset, heq0, Fintype.card_fin]; decide
    have hcard1 : Fintype.card ↥((edgeNeighborFinset (SimpleGraph.pathGraph 4)
        s((1 : Fin 4), 2) : Set (Fin 4))ᶜ) = 0 := by
      rw [card_compl_finset, heq1, Fintype.card_fin]; decide
    have hcard2 : Fintype.card ↥((edgeNeighborFinset (SimpleGraph.pathGraph 4)
        s((2 : Fin 4), 3) : Set (Fin 4))ᶜ) = 1 := by
      rw [card_compl_finset, heq2, Fintype.card_fin]; decide
    have hb0 : deleteVerts (SimpleGraph.pathGraph 4)
        (edgeNeighborFinset (SimpleGraph.pathGraph 4) s((0 : Fin 4), 1)) = ⊥ := by
      ext a b; have : a = b := Fintype.card_le_one_iff.mp (by omega) a b; subst this; simp
    have hb1 : deleteVerts (SimpleGraph.pathGraph 4)
        (edgeNeighborFinset (SimpleGraph.pathGraph 4) s((1 : Fin 4), 2)) = ⊥ := by
      ext a; exact False.elim ((Fintype.card_eq_zero_iff.mp hcard1).false a)
    have hb2 : deleteVerts (SimpleGraph.pathGraph 4)
        (edgeNeighborFinset (SimpleGraph.pathGraph 4) s((2 : Fin 4), 3)) = ⊥ := by
      ext a b; have : a = b := Fintype.card_le_one_iff.mp (by omega) a b; subst this; simp
    rw [hedges, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hb0, hb1, hb2,
      sigma_zero_bot, sizeSum_zero_bot, sigma_zero_bot, sizeSum_zero_bot,
      sigma_zero_bot, sizeSum_zero_bot, hcard0, hcard1, hcard2]
    norm_num
  rw [avgSize_def, hsz, hsig]
  norm_num

private lemma nonempty_iso_pathGraph_two_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : Fintype.card V = 2) :
    Nonempty (T ≃g SimpleGraph.pathGraph 2) := by
  classical
  obtain ⟨v₀, v₁, hne01⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  have hall : ∀ x : V, x = v₀ ∨ x = v₁ := by
    intro x; by_contra hx; push Not at hx
    have h3 : ({v₀, v₁, x} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    have hc3 : ({v₀, v₁, x} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne01, hx.1.symm]),
        Finset.card_pair hx.2.symm]
    omega
  have hadj01 : T.Adj v₀ v₁ := by
    obtain ⟨p⟩ := hT.connected v₀ v₁
    cases p with
    | nil => exact (hne01 rfl).elim
    | @cons _ w _ huw _ =>
      rcases hall w with rfl | rfl
      · exact (T.ne_of_adj huw rfl).elim
      · exact huw
  refine ⟨{
    toEquiv :=
      { toFun := fun x ↦ if x = v₀ then 0 else 1
        invFun := fun i ↦ if i = 0 then v₀ else v₁
        left_inv := fun x ↦ by rcases hall x with rfl | rfl <;> simp [hne01.symm]
        right_inv := fun i ↦ by fin_cases i <;> simp [hne01.symm] }
    map_rel_iff' := by
      intro a b
      rcases hall a with ha | ha <;> rcases hall b with hb | hb <;>
        simp [ha, hb, hne01.symm, hadj01, hadj01.symm, SimpleGraph.pathGraph_adj] }⟩

private lemma nonempty_iso_pathGraph_three_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : Fintype.card V = 3) :
    Nonempty (T ≃g SimpleGraph.pathGraph 3) := by
  classical
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  have hex_deg2 : ∃ v₁ : V, 2 ≤ T.degree v₁ := by
    by_contra hno; push Not at hno
    have hle : ∑ v : V, T.degree v ≤ Fintype.card V := by
      calc ∑ v : V, T.degree v ≤ ∑ _v : V, 1 :=
            Finset.sum_le_sum fun v _ ↦ by have := hno v; omega
        _ = Fintype.card V := by simp
    omega
  obtain ⟨v₁, hv₁⟩ := hex_deg2
  have hlt3 : T.degree v₁ < 3 := by rw [← hn]; exact T.degree_lt_card_verts v₁
  have hdeg_eq2 : T.degree v₁ = 2 := by omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_two] at hdeg_eq2
  obtain ⟨v₀, v₂, hne02, hnf⟩ := hdeg_eq2
  have hadj10 : T.Adj v₁ v₀ := by rw [← SimpleGraph.mem_neighborFinset, hnf]; simp
  have hadj12 : T.Adj v₁ v₂ := by rw [← SimpleGraph.mem_neighborFinset, hnf]; simp
  have hne01 : v₀ ≠ v₁ := (T.ne_of_adj hadj10).symm
  have hne12 : v₁ ≠ v₂ := T.ne_of_adj hadj12
  have hnot02 : ¬T.Adj v₀ v₂ := by
    intro hadj02
    refine hT.isAcyclic (Walk.cons hadj10 (Walk.cons hadj02 (Walk.cons hadj12.symm Walk.nil))) ?_
    simp [Walk.isCycle_def, Walk.isTrail_def, hne01, hne02, hne12, hne01.symm, hne12.symm]
  have hnot20 : ¬T.Adj v₂ v₀ := fun h ↦ hnot02 h.symm
  have hall : ∀ x : V, x = v₀ ∨ x = v₁ ∨ x = v₂ := by
    intro x; by_contra hx; push Not at hx
    have h4 : ({v₀, v₁, v₂, x} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hx.1.symm]),
      Finset.card_insert_of_notMem (by simp [hne12, hx.2.1.symm]),
      Finset.card_pair hx.2.2.symm] at h4
    omega
  refine ⟨{
    toEquiv :=
      { toFun := fun x ↦ if x = v₀ then 0 else if x = v₁ then 1 else 2
        invFun := fun i ↦ if i = 0 then v₀ else if i = 1 then v₁ else v₂
        left_inv := fun x ↦ by
          rcases hall x with hx | hx | hx <;> simp [hx, hne01.symm, hne02.symm, hne12.symm]
        right_inv := fun i ↦ by fin_cases i <;> simp [hne01.symm, hne02.symm, hne12.symm] }
    map_rel_iff' := by
      intro a b
      rcases hall a with ha | ha | ha <;> rcases hall b with hb | hb | hb <;>
        simp [ha, hb, hne01.symm, hne02.symm, hne12.symm,
          hadj10, hadj10.symm, hadj12, hadj12.symm, hnot02, hnot20, SimpleGraph.pathGraph_adj] }⟩

/-- An $n$-vertex tree $T$ attains $av_1(T) = 2 + \max(n - 3, 0)/2$ if and only if $T$ is
isomorphic to $P_2$ or $P_3$. -/
theorem avgSize_one_eq_two_add_max_sub_three_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    avgSize T 1 = 2 + max ((Fintype.card V : ℚ) - 3) 0 / 2 ↔
      Nonempty (T ≃g SimpleGraph.pathGraph 2) ∨ Nonempty (T ≃g SimpleGraph.pathGraph 3) := by
  classical
  have hpos := Fintype.card_pos_iff.mpr hT.connected.nonempty
  constructor
  · intro heq
    by_cases hn4 : 4 ≤ Fintype.card V
    · exfalso
      have hlt := avgSize_one_lt_half_add_one_of_four_le hT hn4
      have hn_q : (4 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn4
      have hmax : max ((Fintype.card V : ℚ) - 3) 0 = (Fintype.card V : ℚ) - 3 :=
        max_eq_left (by linarith)
      rw [hmax] at heq; linarith
    · by_cases hn1 : Fintype.card V = 1
      · exfalso
        have hbot : T = ⊥ := by
          ext a b; have : a = b := Fintype.card_le_one_iff.mp (by omega) a b; subst this; simp
        rw [avgSize_one_eq_zero_of_eq_bot T hbot, hn1] at heq; norm_num at heq
      · by_cases hn2 : Fintype.card V = 2
        · exact Or.inl (nonempty_iso_pathGraph_two_of_isTree hT hn2)
        · exact Or.inr (nonempty_iso_pathGraph_three_of_isTree hT (by omega))
  · rintro (h2 | h3)
    · obtain ⟨e⟩ := h2
      have hcard : Fintype.card V = 2 := by simpa using Fintype.card_congr e.toEquiv
      rw [avgSize_iso e 1, avgSize_one_pathGraph_two, hcard]; norm_num
    · obtain ⟨e⟩ := h3
      have hcard : Fintype.card V = 3 := by simpa using Fintype.card_congr e.toEquiv
      rw [avgSize_iso e 1, avgSize_one_pathGraph_three, hcard]; norm_num

end TreeUpperBounds

section SubdividedStar

/-- The subdivided star $R_n$ on $n$ vertices (for $n \ge 4$, obtained from the star $S_{n-1}$
centered at $0$ by subdividing the edge $\{0, 2\}$ with vertex $1$). -/
def subdividedStar (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val = 0 ∧ v.val ≠ 0 ∧ v.val ≠ 2) ∨
    (v.val = 0 ∧ u.val ≠ 0 ∧ u.val ≠ 2) ∨
    (u.val = 1 ∧ v.val = 2) ∨
    (u.val = 2 ∧ v.val = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance (n : ℕ) : DecidableRel (subdividedStar n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.val = 0 ∧ v.val ≠ 0 ∧ v.val ≠ 2) ∨
     (v.val = 0 ∧ u.val ≠ 0 ∧ u.val ≠ 2) ∨
     (u.val = 1 ∧ v.val = 2) ∨
     (u.val = 2 ∧ v.val = 1)))

private lemma subdividedStar_adj {n : ℕ} {u v : Fin n} :
    (subdividedStar n).Adj u v ↔
      (u.val = 0 ∧ v.val ≠ 0 ∧ v.val ≠ 2) ∨
      (v.val = 0 ∧ u.val ≠ 0 ∧ u.val ≠ 2) ∨
      (u.val = 1 ∧ v.val = 2) ∨
      (u.val = 2 ∧ v.val = 1) :=
  Iff.rfl

/-- For $n \ge 4$, the subdivided star $R_n$ is a tree. -/
theorem isTree_subdividedStar {n : ℕ} (hn : 4 ≤ n) : (subdividedStar n).IsTree := by
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨1, by omega⟩
    have hadj01 : (subdividedStar n).Adj v₀ v₁ :=
      subdividedStar_adj.mpr (Or.inl ⟨rfl, by simp [v₁], by simp [v₁]⟩)
    refine SimpleGraph.Connected.mk fun a b ↦ ?_
    have hreach : ∀ x : Fin n, (subdividedStar n).Reachable v₀ x := by
      intro x
      by_cases hx0 : x.val = 0
      · have : x = v₀ := Fin.ext hx0; subst this; exact Reachable.refl _
      · by_cases hx2 : x.val = 2
        · have hadj1x : (subdividedStar n).Adj v₁ x :=
            subdividedStar_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hx2⟩)))
          exact hadj01.reachable.trans hadj1x.reachable
        · exact (subdividedStar_adj.mpr (Or.inl ⟨rfl, hx0, hx2⟩)).reachable
    exact (hreach a).symm.trans (hreach b)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      Fintype.card_fin]
    let leaves : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.val ≠ 0 ∧ k.val ≠ 2)
    have hleaves_card : leaves.card = n - 2 := by
      have heq : leaves = (Finset.univ.erase ⟨0, by omega⟩).erase ⟨2, by omega⟩ := by
        ext k
        simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          ne_eq, Fin.ext_iff]
        tauto
      have hmem2 : (⟨2, by omega⟩ : Fin n) ∈ (Finset.univ.erase ⟨0, by omega⟩) := by
        simp [Fin.ext_iff]
      rw [heq, Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    let e₁₂ : Sym2 (Fin n) := s(⟨1, by omega⟩, ⟨2, by omega⟩)
    let centerEdges : Finset (Sym2 (Fin n)) := leaves.image (fun k ↦ s(⟨0, by omega⟩, k))
    have hed : (subdividedStar n).edgeFinset = insert e₁₂ centerEdges := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, subdividedStar_adj,
          Finset.mem_insert, Finset.mem_image, leaves, Finset.mem_filter, Finset.mem_univ,
          true_and, e₁₂, centerEdges, Sym2.eq_iff, Fin.ext_iff]
        change (a.val = 0 ∧ b.val ≠ 0 ∧ b.val ≠ 2) ∨ (b.val = 0 ∧ a.val ≠ 0 ∧ a.val ≠ 2) ∨
            (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ↔
          (a.val = 1 ∧ b.val = 2 ∨ a.val = 2 ∧ b.val = 1) ∨
            ∃ a_1 : Fin n, (a_1.val ≠ 0 ∧ a_1.val ≠ 2) ∧
              (0 = a.val ∧ a_1.val = b.val ∨ 0 = b.val ∧ a_1.val = a.val)
        constructor
        · rintro (⟨ha, hb0, hb2⟩ | ⟨hb, ha0, ha2⟩ | ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩)
          · right; exact ⟨b, ⟨hb0, hb2⟩, Or.inl ⟨ha.symm, rfl⟩⟩
          · right; exact ⟨a, ⟨ha0, ha2⟩, Or.inr ⟨hb.symm, rfl⟩⟩
          · left; exact Or.inl ⟨ha1, hb2⟩
          · left; exact Or.inr ⟨ha2, hb1⟩
        · rintro ((⟨ha1, hb2⟩ | ⟨ha2, hb1⟩) | ⟨k, ⟨hk0, hk2⟩, ⟨ha0, hbk⟩ | ⟨hb0, hak⟩⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨ha1, hb2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨ha2, hb1⟩))
          · exact Or.inl ⟨ha0.symm, hbk ▸ hk0, hbk ▸ hk2⟩
          · exact Or.inr (Or.inl ⟨hb0.symm, hak ▸ hk0, hak ▸ hk2⟩)
    have hnotmem : e₁₂ ∉ centerEdges := by
      simp only [e₁₂, centerEdges, Finset.mem_image, Sym2.eq_iff, Fin.ext_iff]
      rintro ⟨k, _, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ <;> omega
    have hinj :
        Set.InjOn (fun k : Fin n ↦ s((⟨0, by omega⟩ : Fin n), k)) (leaves : Set (Fin n)) := by
      intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_coe, leaves, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      simp only [Sym2.eq_iff, Fin.ext_iff] at h
      omega
    rw [hed, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj, hleaves_card]
    omega

private lemma neighborFinset_subdividedStar_two {n : ℕ} (hn : 4 ≤ n) :
    (subdividedStar n).neighborFinset ⟨2, by omega⟩ = {⟨1, by omega⟩} := by
  ext ⟨x, hx⟩
  rw [SimpleGraph.mem_neighborFinset, subdividedStar_adj, Finset.mem_singleton, Fin.ext_iff]
  dsimp only
  omega

private lemma closedNeighborFinset_subdividedStar_two {n : ℕ} (hn : 4 ≤ n) :
    (subdividedStar n).closedNeighborFinset ⟨2, by omega⟩ = {⟨2, by omega⟩, ⟨1, by omega⟩} := by
  rw [SimpleGraph.closedNeighborFinset_def, neighborFinset_subdividedStar_two hn]

private lemma edgeNeighborFinset_subdividedStar_two_one {n : ℕ} (hn : 4 ≤ n) :
    edgeNeighborFinset (subdividedStar n) s(⟨2, by omega⟩, ⟨1, by omega⟩) =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
  ext ⟨x, hx⟩
  rw [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
    SimpleGraph.mem_neighborFinset, subdividedStar_adj, subdividedStar_adj,
    Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  dsimp only
  omega

private lemma ne_two_of_mem_compl_singleton_two {n : ℕ} (hn : 4 ≤ n) {x : Fin n}
    (hx : x ∈ (({⟨2, by omega⟩} : Finset (Fin n)) : Set (Fin n))ᶜ) : x.val ≠ 2 := by
  simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff] at hx
  exact hx

private def subdividedStarDeleteTwoIso {n : ℕ} (hn : 4 ≤ n) :
    deleteVerts (subdividedStar n) {⟨2, by omega⟩} ≃g
      SimpleGraph.starGraph (⟨0, by omega⟩ : Fin (n - 1)) where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦
        have hx2 := ne_two_of_mem_compl_singleton_two hn hx
        have hx_lt := x.isLt
        if h : x.val ≤ 1 then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩
      invFun := fun y ↦
        have hy_lt := y.isLt
        if hy : y.val ≤ 1 then
          ⟨⟨y.val, by omega⟩, by
            simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff]
            omega⟩
        else
          ⟨⟨y.val + 1, by omega⟩, by
            simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff]
            omega⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hx2 := ne_two_of_mem_compl_singleton_two hn hx
        have hx_lt := x.isLt
        ext
        by_cases hx1 : x.val ≤ 1
        · simp [hx1]
        · simp only [hx1, ↓reduceDIte]
          have hgt : ¬ (x.val - 1 ≤ 1) := by omega
          simp [hgt]; omega
      right_inv := fun y ↦ by
        have hy_lt := y.isLt
        ext
        by_cases hy1 : y.val ≤ 1
        · simp [hy1]
        · simp only [hy1, ↓reduceDIte]
          have hle : ¬ (y.val + 1 ≤ 1) := by omega
          simp [hle] }
  map_rel_iff' := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have ha2 := ne_two_of_mem_compl_singleton_two hn ha
    have hb2 := ne_two_of_mem_compl_singleton_two hn hb
    have ha_lt := a.isLt; have hb_lt := b.isLt
    change (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin (n - 1))).Adj _ _ ↔
      (subdividedStar n).Adj a b
    rw [subdividedStar_adj]
    by_cases ha1 : a.val ≤ 1 <;> by_cases hb1 : b.val ≤ 1 <;>
      simp [ha1, hb1, SimpleGraph.starGraph_adj, Fin.ext_iff] <;> omega

private lemma ne_one_two_of_mem_compl_closedNeighbor_two {n : ℕ} (hn : 4 ≤ n) {x : Fin n}
    (hx : x ∈ (((subdividedStar n).closedNeighborFinset ⟨2, by omega⟩ : Finset (Fin n)) :
      Set (Fin n))ᶜ) :
    x.val ≠ 2 ∧ x.val ≠ 1 := by
  rw [closedNeighborFinset_subdividedStar_two hn] at hx
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, not_or] at hx
  exact hx

private def subdividedStarDeleteOneTwoIso {n : ℕ} (hn : 4 ≤ n) :
    deleteVerts (subdividedStar n)
      ((subdividedStar n).closedNeighborFinset ⟨2, by omega⟩) ≃g
      SimpleGraph.starGraph (⟨0, by omega⟩ : Fin (n - 2)) where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦
        have hx12 := ne_one_two_of_mem_compl_closedNeighbor_two hn hx
        have hx_lt := x.isLt
        if h : x.val = 0 then ⟨0, by omega⟩ else ⟨x.val - 2, by omega⟩
      invFun := fun y ↦
        have hy_lt := y.isLt
        if hy : y.val = 0 then
          ⟨⟨0, by omega⟩, by rw [closedNeighborFinset_subdividedStar_two hn]; simp [Fin.ext_iff]⟩
        else
          ⟨⟨y.val + 2, by omega⟩, by
            rw [closedNeighborFinset_subdividedStar_two hn]
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
              Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, not_or]
            omega⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hx12 := ne_one_two_of_mem_compl_closedNeighbor_two hn hx
        have hx_lt := x.isLt
        ext
        by_cases hx0 : x.val = 0
        · simp [hx0]
        · simp only [hx0, ↓reduceDIte]
          have hne0 : x.val - 2 ≠ 0 := by omega
          simp [hne0]; omega
      right_inv := fun y ↦ by
        have hy_lt := y.isLt
        ext
        by_cases hy0 : y.val = 0
        · simp [hy0]
        · simp only [hy0, ↓reduceDIte]
          simp }
  map_rel_iff' := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have ha12 := ne_one_two_of_mem_compl_closedNeighbor_two hn ha
    have hb12 := ne_one_two_of_mem_compl_closedNeighbor_two hn hb
    have ha_lt := a.isLt; have hb_lt := b.isLt
    change (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin (n - 2))).Adj _ _ ↔
      (subdividedStar n).Adj a b
    rw [subdividedStar_adj]
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0 <;>
      simp [ha0, hb0, SimpleGraph.starGraph_adj, Fin.ext_iff] <;> omega

private lemma deleteVerts_subdividedStar_zeroOneTwo_eq_bot {n : ℕ} (hn : 4 ≤ n) :
    deleteVerts (subdividedStar n)
      (edgeNeighborFinset (subdividedStar n) s(⟨2, by omega⟩, ⟨1, by omega⟩)) = ⊥ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  rw [edgeNeighborFinset_subdividedStar_two_one hn] at ha hb
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, not_or] at ha hb
  simp only [SimpleGraph.induce_adj, subdividedStar_adj, SimpleGraph.bot_adj, iff_false]
  omega

private lemma card_compl_edgeNeighborFinset_subdividedStar {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card ↥((edgeNeighborFinset (subdividedStar n)
      s(⟨2, by omega⟩, ⟨1, by omega⟩) : Set (Fin n))ᶜ) = n - 3 := by
  rw [card_compl_finset, edgeNeighborFinset_subdividedStar_two_one hn,
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_pair (by simp [Fin.ext_iff]), Fintype.card_fin]

/-- For $n \ge 4$, the subdivided star $R_n$ has $\sigma_1(R_n) = 2n - 5 + 2^{n-3}$. -/
theorem sigma_one_subdividedStar {n : ℕ} (hn : 4 ≤ n) :
    sigma (subdividedStar n) 1 = 2 * n - 5 + 2 ^ (n - 3) := by
  rw [sigma_one_eq_delete_vertex (subdividedStar n) ⟨2, by omega⟩,
    neighborFinset_subdividedStar_two hn, Finset.sum_singleton,
    sigma_iso (subdividedStarDeleteTwoIso hn) 1, sigma_one_starGraph,
    sigma_iso (subdividedStarDeleteOneTwoIso hn) 1, sigma_one_starGraph,
    deleteVerts_subdividedStar_zeroOneTwo_eq_bot hn, sigma_zero_bot,
    card_compl_edgeNeighborFinset_subdividedStar hn, Fintype.card_fin, Fintype.card_fin]
  omega

/-- For $n \ge 4$, the subdivided star $R_n$ has $S_1(R_n) = 5n - 13 + (n + 1) \cdot 2^{n-4}$. -/
theorem sizeSum_one_subdividedStar {n : ℕ} (hn : 4 ≤ n) :
    sizeSum (subdividedStar n) 1 = 5 * n - 13 + (n + 1) * 2 ^ (n - 4) := by
  rw [sizeSum_one_eq_delete_vertex (subdividedStar n) ⟨2, by omega⟩,
    neighborFinset_subdividedStar_two hn, Finset.sum_singleton,
    sizeSum_iso (subdividedStarDeleteTwoIso hn) 1, sizeSum_one_starGraph,
    sizeSum_iso (subdividedStarDeleteOneTwoIso hn) 1, sizeSum_one_starGraph,
    sigma_iso (subdividedStarDeleteOneTwoIso hn) 1, sigma_one_starGraph,
    deleteVerts_subdividedStar_zeroOneTwo_eq_bot hn, sigma_zero_bot, sizeSum_zero_bot,
    card_compl_edgeNeighborFinset_subdividedStar hn, Fintype.card_fin, Fintype.card_fin]
  have hpow : 2 ^ (n - 3) = 2 * 2 ^ (n - 4) := by
    have heq : n - 3 = (n - 4) + 1 := by omega
    rw [heq, pow_succ']
  have hsub : n - 3 - 1 = n - 4 := by omega
  have hmul : 2 * (2 * 2 ^ (n - 4)) + (n - 3) * 2 ^ (n - 4) = (n + 1) * 2 ^ (n - 4) := by
    calc 2 * (2 * 2 ^ (n - 4)) + (n - 3) * 2 ^ (n - 4)
        = (4 + (n - 3)) * 2 ^ (n - 4) := by ring
      _ = (n + 1) * 2 ^ (n - 4) := by congr 1; omega
  rw [hsub, hpow]
  omega

/-- For $n \ge 4$, the subdivided star $R_n$ has
$av_1(R_n) = (5n - 13 + (n + 1) 2^{n-4}) / (2n - 5 + 2^{n-3})$. -/
theorem avgSize_one_subdividedStar {n : ℕ} (hn : 4 ≤ n) :
    avgSize (subdividedStar n) 1 =
      ((5 * n - 13 : ℚ) + ((n : ℚ) + 1) * 2 ^ (n - 4)) / ((2 * n - 5 : ℚ) + 2 ^ (n - 3)) := by
  rw [avgSize_def, sizeSum_one_subdividedStar hn, sigma_one_subdividedStar hn,
    Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]
  push_cast
  rfl

/-- Expansion of $av_1(R_n)$ around $n/2$ for $n \ge 4$:
$av_1(R_n) = n/2 + (2^{n-4} - n^2 + 15n/2 - 13) / (2n - 5 + 2^{n-3})$. -/
theorem avgSize_one_subdividedStar_eq_half_add {n : ℕ} (hn : 4 ≤ n) :
    avgSize (subdividedStar n) 1 =
      (n : ℚ) / 2 +
        (2 ^ (n - 4) - (n : ℚ) ^ 2 + 15 * (n : ℚ) / 2 - 13) /
          ((2 * n - 5 : ℚ) + 2 ^ (n - 3)) := by
  rw [avgSize_one_subdividedStar hn]
  have hpow : (2 : ℚ) ^ (n - 3) = 2 * (2 : ℚ) ^ (n - 4) := by
    have heq : n - 3 = (n - 4) + 1 := by omega
    rw [heq, pow_succ']
  have hden : 2 * (n : ℚ) - 5 + 2 * (2 : ℚ) ^ (n - 4) ≠ 0 := by
    have hn_q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hp_pos : (0 : ℚ) < (2 : ℚ) ^ (n - 4) := pow_pos (by norm_num) _
    linarith
  rw [hpow, div_add_div _ _ (by norm_num) hden,
    div_eq_div_iff hden (mul_ne_zero (by norm_num) hden)]
  ring

/-- Expansion of $av_1(R_n)$ below $(n + 1)/2$ for $n \ge 4$:
$av_1(R_n) = (n + 1)/2 - (n^2 - 13n/2 + 21/2) / (2n - 5 + 2^{n-3})$. -/
theorem avgSize_one_subdividedStar_eq_half_add_one_sub {n : ℕ} (hn : 4 ≤ n) :
    avgSize (subdividedStar n) 1 =
      ((n : ℚ) + 1) / 2 -
        ((n : ℚ) ^ 2 - 13 * (n : ℚ) / 2 + 21 / 2) /
          ((2 * n - 5 : ℚ) + 2 ^ (n - 3)) := by
  rw [avgSize_one_subdividedStar hn]
  have hpow : (2 : ℚ) ^ (n - 3) = 2 * (2 : ℚ) ^ (n - 4) := by
    have heq : n - 3 = (n - 4) + 1 := by omega
    rw [heq, pow_succ']
  have hden : 2 * (n : ℚ) - 5 + 2 * (2 : ℚ) ^ (n - 4) ≠ 0 := by
    have hn_q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hp_pos : (0 : ℚ) < (2 : ℚ) ^ (n - 4) := pow_pos (by norm_num) _
    linarith
  rw [hpow, div_sub_div _ _ (by norm_num) hden,
    div_eq_div_iff hden (mul_ne_zero (by norm_num) hden)]
  ring

/-- For every $n \ge 4$, $av_1(R_n) < (n + 1)/2$. -/
theorem avgSize_one_subdividedStar_lt_half_add_one {n : ℕ} (hn : 4 ≤ n) :
    avgSize (subdividedStar n) 1 < ((n : ℚ) + 1) / 2 := by
  rw [avgSize_one_subdividedStar_eq_half_add_one_sub hn]
  have hn_q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hnum : (0 : ℚ) < (n : ℚ) ^ 2 - 13 * (n : ℚ) / 2 + 21 / 2 := by nlinarith
  have hden : (0 : ℚ) < (2 * (n : ℚ) - 5) + (2 : ℚ) ^ (n - 3) := by
    have hp_pos : (0 : ℚ) < (2 : ℚ) ^ (n - 3) := pow_pos (by norm_num) _
    linarith
  have hpos := div_pos hnum hden
  linarith

private lemma two_mul_sq_add_lt_pow_of_nine_le {n : ℕ} (hn : 9 ≤ n) :
    2 * n ^ 2 + 26 < 2 ^ (n - 3) + 15 * n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1 - 3) = 2 * 2 ^ (m - 3) := by
      have heq : m + 1 - 3 = (m - 3) + 1 := by omega
      rw [heq, pow_succ']
    have hbase : 64 ≤ 2 ^ (m - 3) := by
      calc 64 = 2 ^ (9 - 3) := by norm_num
        _ ≤ 2 ^ (m - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hpow]
    nlinarith

/-- For $n \ge 4$, $n / 2 < av_1(R_n)$ holds if and only if $n \notin \{6, 7, 8\}$. -/
theorem avgSize_one_subdividedStar_gt_half_iff {n : ℕ} (hn : 4 ≤ n) :
    (n : ℚ) / 2 < avgSize (subdividedStar n) 1 ↔ n ≠ 6 ∧ n ≠ 7 ∧ n ≠ 8 := by
  rw [avgSize_one_subdividedStar_eq_half_add hn]
  have hn_q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hden : (0 : ℚ) < (2 * (n : ℚ) - 5) + (2 : ℚ) ^ (n - 3) := by
    have hp_pos : (0 : ℚ) < (2 : ℚ) ^ (n - 3) := pow_pos (by norm_num) _
    linarith
  have hpow : (2 : ℚ) ^ (n - 3) = 2 * (2 : ℚ) ^ (n - 4) := by
    have heq : n - 3 = (n - 4) + 1 := by omega
    rw [heq, pow_succ']
  have hiff : (n : ℚ) / 2 <
      (n : ℚ) / 2 + (2 ^ (n - 4) - (n : ℚ) ^ 2 + 15 * (n : ℚ) / 2 - 13) /
        ((2 * n - 5 : ℚ) + 2 ^ (n - 3)) ↔
      2 * n ^ 2 + 26 < 2 ^ (n - 3) + 15 * n := by
    constructor
    · intro hlt
      have hpos : (0 : ℚ) < (2 ^ (n - 4) - (n : ℚ) ^ 2 + 15 * (n : ℚ) / 2 - 13) /
          ((2 * n - 5 : ℚ) + 2 ^ (n - 3)) := by linarith
      have hnum : (0 : ℚ) < (2 : ℚ) ^ (n - 4) - (n : ℚ) ^ 2 + 15 * (n : ℚ) / 2 - 13 :=
        (div_pos_iff_of_pos_right hden).mp hpos
      have hq : (2 * (n : ℚ) ^ 2 + 26) < (2 : ℚ) ^ (n - 3) + 15 * (n : ℚ) := by linarith
      exact_mod_cast hq
    · intro hnat
      have hq : (2 * (n : ℚ) ^ 2 + 26) < (2 : ℚ) ^ (n - 3) + 15 * (n : ℚ) := by exact_mod_cast hnat
      have hnum : (0 : ℚ) < (2 : ℚ) ^ (n - 4) - (n : ℚ) ^ 2 + 15 * (n : ℚ) / 2 - 13 := by linarith
      have hpos := div_pos hnum hden
      linarith
  rw [hiff]
  constructor
  · intro hlt; refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at hlt
  · rintro ⟨h6, h7, h8⟩
    have hcases : n = 4 ∨ n = 5 ∨ 9 ≤ n := by omega
    rcases hcases with rfl | rfl | h9
    · norm_num
    · norm_num
    · exact two_mul_sq_add_lt_pow_of_nine_le h9

private lemma cube_le_two_pow_of_ten_le {k : ℕ} (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
    have h2 : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by nlinarith
    have h3 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    omega

private lemma tendsto_const_div_nat_atTop_zero (C : ℝ) (hC : 0 ≤ C) :
    Filter.Tendsto (fun n : ℕ ↦ C / (n : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC (by linarith)),
    div_lt_iff₀ (by linarith)]
  have hCN : C < ε * (N : ℝ) := by have := (div_lt_iff₀ hε).mp hN; linarith
  nlinarith

/-- Asymptotically as $n \to \infty$, $av_1(R_n) - (n + 1)/2 \to 0$. -/
theorem tendsto_avgSize_one_subdividedStar_sub :
    Filter.Tendsto (fun n : ℕ ↦ (avgSize (subdividedStar n) 1 : ℝ) - ((n : ℝ) + 1) / 2)
      Filter.atTop (nhds 0) := by
  suffices h : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) / 2 - (avgSize (subdividedStar n) 1 : ℝ))
      Filter.atTop (nhds 0) by
    simpa using h.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_nat_atTop_zero 8 (by norm_num)) ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨4, fun n hn ↦ ?_⟩
    have hlt : (avgSize (subdividedStar n) 1 : ℝ) < (((n : ℚ) + 1) / 2 : ℚ) := by
      exact_mod_cast avgSize_one_subdividedStar_lt_half_add_one hn
    push_cast at hlt; linarith
  · rw [Filter.eventually_atTop]
    refine ⟨15, fun n hn ↦ ?_⟩
    have hq := congrArg (fun x : ℚ ↦ (x : ℝ))
      (avgSize_one_subdividedStar_eq_half_add_one_sub (by omega : 4 ≤ n))
    push_cast at hq
    have hsub : ((n : ℝ) + 1) / 2 - (avgSize (subdividedStar n) 1 : ℝ) =
        ((n : ℝ) ^ 2 - 13 * (n : ℝ) / 2 + 21 / 2) /
          ((2 * (n : ℝ) - 5) + (2 : ℝ) ^ (n - 3)) := by linarith
    rw [hsub]
    have hn_r : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnum_le : (n : ℝ) ^ 2 - 13 * (n : ℝ) / 2 + 21 / 2 ≤ (n : ℝ) ^ 2 := by linarith
    have hcube_nat : n ^ 3 ≤ 8 * 2 ^ (n - 3) := by
      have h1 : n ≤ 2 * (n - 3) := by omega
      have h2 : n ^ 3 ≤ (2 * (n - 3)) ^ 3 := Nat.pow_le_pow_left h1 3
      have h3 : (n - 3) ^ 3 ≤ 2 ^ (n - 3) := cube_le_two_pow_of_ten_le (by omega)
      calc n ^ 3 ≤ 8 * (n - 3) ^ 3 := by linarith
        _ ≤ 8 * 2 ^ (n - 3) := Nat.mul_le_mul_left 8 h3
    have hcube_r : (n : ℝ) ^ 3 ≤ 8 * (2 : ℝ) ^ (n - 3) := by exact_mod_cast hcube_nat
    have hden_ge : (n : ℝ) ^ 3 / 8 ≤ (2 * (n : ℝ) - 5) + (2 : ℝ) ^ (n - 3) := by linarith
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ 3 / 8 := by positivity
    calc ((n : ℝ) ^ 2 - 13 * (n : ℝ) / 2 + 21 / 2) /
          ((2 * (n : ℝ) - 5) + (2 : ℝ) ^ (n - 3))
        ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 3 / 8) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = 8 / (n : ℝ) := by
          have hn_ne : (n : ℝ) ≠ 0 := by linarith
          field_simp [hn_ne]

end SubdividedStar

section MaxTreeAsymptotics

/-- The maximum of $av_1(T)$ over all trees $T$ on `Fin n` (and $0$ when $n = 0$). -/
noncomputable def maxTreeAvgSizeOne (n : ℕ) : ℚ := by
  classical
  exact if h : ∃ T : SimpleGraph (Fin n), T.IsTree then
    (Finset.univ.filter (fun T : SimpleGraph (Fin n) ↦ T.IsTree)).sup'
      ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec⟩⟩
      (fun T ↦ avgSize T 1)
  else 0

/-- For every $n \ge 1$, there exists a tree $T$ on `Fin n` attaining `maxTreeAvgSizeOne n`. -/
theorem exists_tree_avgSize_one_eq_max {n : ℕ} (hn : 1 ≤ n) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ avgSize T 1 = maxTreeAvgSizeOne n := by
  classical
  have hex : ∃ T : SimpleGraph (Fin n), T.IsTree :=
    ⟨SimpleGraph.pathGraph n, SimpleGraph.isTree_pathGraph.mpr (by omega)⟩
  rw [maxTreeAvgSizeOne, dite_eq_left hex]
  obtain ⟨T, hT_mem, hT_eq⟩ := Finset.exists_mem_eq_sup'
    ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩
    (fun T : SimpleGraph (Fin n) ↦ avgSize T 1)
  exact ⟨T, (Finset.mem_filter.mp hT_mem).2, hT_eq.symm⟩

/-- Every finite tree $T$ on $n = |V|$ vertices satisfies
$av_1(T) \le \mathrm{maxTreeAvgSizeOne}(n)$. -/
theorem avgSize_one_le_maxTreeAvgSizeOne {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    avgSize T 1 ≤ maxTreeAvgSizeOne (Fintype.card V) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let T' : SimpleGraph (Fin (Fintype.card V)) := T.comap e.symm
  have hiso : T ≃g T' := { toEquiv := e, map_rel_iff' := by intro a b; simp [T'] }
  have hT' : T'.IsTree := hiso.isTree_iff.mp hT
  have hex : ∃ G : SimpleGraph (Fin (Fintype.card V)), G.IsTree := ⟨T', hT'⟩
  rw [avgSize_iso hiso 1, maxTreeAvgSizeOne, dite_eq_left hex]
  exact Finset.le_sup' (fun G : SimpleGraph (Fin (Fintype.card V)) ↦ avgSize G 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'⟩)

/-- For every $n > 8$, $n/2 < \mathrm{maxTreeAvgSizeOne}(n) < (n + 1)/2$. -/
theorem maxTreeAvgSizeOne_bounds_of_eight_lt {n : ℕ} (hn : 8 < n) :
    (n : ℚ) / 2 < maxTreeAvgSizeOne n ∧ maxTreeAvgSizeOne n < ((n : ℚ) + 1) / 2 := by
  refine ⟨?_, ?_⟩
  · have hgt : (n : ℚ) / 2 < avgSize (subdividedStar n) 1 :=
      (avgSize_one_subdividedStar_gt_half_iff (by omega)).mpr ⟨by omega, by omega, by omega⟩
    have hle : avgSize (subdividedStar n) 1 ≤ maxTreeAvgSizeOne n := by
      simpa using avgSize_one_le_maxTreeAvgSizeOne (isTree_subdividedStar (by omega : 4 ≤ n))
    linarith
  · obtain ⟨T, hT, hmax⟩ := exists_tree_avgSize_one_eq_max (by omega : 1 ≤ n)
    rw [← hmax]
    simpa using avgSize_one_lt_half_add_one_of_four_le hT (by simp; omega)

/-- For every $n > 8$, $\mathrm{maxTreeAvgSizeOne}(n) = n/2 + \delta_n$ for some
$0 < \delta_n < 1/2$. -/
theorem maxTreeAvgSizeOne_eq_half_add_delta {n : ℕ} (hn : 8 < n) :
    ∃ δ : ℚ, 0 < δ ∧ δ < 1 / 2 ∧ maxTreeAvgSizeOne n = (n : ℚ) / 2 + δ := by
  obtain ⟨hlo, hhi⟩ := maxTreeAvgSizeOne_bounds_of_eight_lt hn
  refine ⟨maxTreeAvgSizeOne n - (n : ℚ) / 2, by linarith, by linarith, by ring⟩

/-- Asymptotically as $n \to \infty$, $\mathrm{maxTreeAvgSizeOne}(n) - (n + 1)/2 \to 0$. -/
theorem tendsto_maxTreeAvgSizeOne_sub_upper :
    Filter.Tendsto (fun n : ℕ ↦ (maxTreeAvgSizeOne n : ℝ) - ((n : ℝ) + 1) / 2)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_avgSize_one_subdividedStar_sub tendsto_const_nhds ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨4, fun n hn ↦ ?_⟩
    have hle : avgSize (subdividedStar n) 1 ≤ maxTreeAvgSizeOne n := by
      simpa using avgSize_one_le_maxTreeAvgSizeOne (isTree_subdividedStar hn)
    have hle_r : (avgSize (subdividedStar n) 1 : ℝ) ≤ (maxTreeAvgSizeOne n : ℝ) := by
      exact_mod_cast hle
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨4, fun n hn ↦ ?_⟩
    obtain ⟨T, hT, hmax⟩ := exists_tree_avgSize_one_eq_max (by omega : 1 ≤ n)
    have hlt : avgSize T 1 < (((n : ℚ) + 1) / 2 : ℚ) := by
      simpa using avgSize_one_lt_half_add_one_of_four_le hT (by simp; omega)
    rw [hmax] at hlt
    have hlt_r : (maxTreeAvgSizeOne n : ℝ) < (((n : ℚ) + 1) / 2 : ℚ) := by exact_mod_cast hlt
    push_cast at hlt_r; linarith

/-- Asymptotically as $n \to \infty$, $\mathrm{maxTreeAvgSizeOne}(n) / (n / 2) \to 1$. -/
theorem tendsto_maxTreeAvgSizeOne_div_lower :
    Filter.Tendsto (fun n : ℕ ↦ (maxTreeAvgSizeOne n : ℝ) / ((n : ℝ) / 2))
      Filter.atTop (nhds 1) := by
  have hupper : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_nat_atTop_zero 1 zero_le_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨9, fun n hn ↦ ?_⟩
    obtain ⟨hlo, _⟩ := maxTreeAvgSizeOne_bounds_of_eight_lt (by omega : 8 < n)
    have hlo_r : (((n : ℚ) / 2 : ℚ) : ℝ) < (maxTreeAvgSizeOne n : ℝ) := by exact_mod_cast hlo
    push_cast at hlo_r
    have hpos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    rw [one_le_div₀ hpos]
    exact hlo_r.le
  · rw [Filter.eventually_atTop]
    refine ⟨9, fun n hn ↦ ?_⟩
    obtain ⟨_, hhi⟩ := maxTreeAvgSizeOne_bounds_of_eight_lt (by omega : 8 < n)
    have hhi_r : (maxTreeAvgSizeOne n : ℝ) < (((n : ℚ) + 1) / 2 : ℚ) := by exact_mod_cast hhi
    push_cast at hhi_r
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    have hdiv : ((maxTreeAvgSizeOne n : ℝ)) / ((n : ℝ) / 2) ≤
        (((n : ℝ) + 1) / 2) / ((n : ℝ) / 2) :=
      div_le_div_of_nonneg_right hhi_r.le hhalf_pos.le
    have heq : (((n : ℝ) + 1) / 2) / ((n : ℝ) / 2) = 1 + 1 / (n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hn_ne]
    linarith

/-- Asymptotically as $n \to \infty$, $\mathrm{maxTreeAvgSizeOne}(n) / ((n + 1) / 2) \to 1$. -/
theorem tendsto_maxTreeAvgSizeOne_div_upper :
    Filter.Tendsto (fun n : ℕ ↦ (maxTreeAvgSizeOne n : ℝ) / (((n : ℝ) + 1) / 2))
      Filter.atTop (nhds 1) := by
  have hshift : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_div_nat_atTop_zero 1 zero_le_one).comp (Filter.tendsto_add_atTop_nat 1)
  have hlower : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using tendsto_const_nhds.sub hshift
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨9, fun n hn ↦ ?_⟩
    obtain ⟨hlo, _⟩ := maxTreeAvgSizeOne_bounds_of_eight_lt (by omega : 8 < n)
    have hlo_r : (((n : ℚ) / 2 : ℚ) : ℝ) < (maxTreeAvgSizeOne n : ℝ) := by exact_mod_cast hlo
    push_cast at hlo_r
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
    have hdiv : ((n : ℝ) / 2) / (((n : ℝ) + 1) / 2) ≤
        (maxTreeAvgSizeOne n : ℝ) / (((n : ℝ) + 1) / 2) :=
      div_le_div_of_nonneg_right hlo_r.le hpos.le
    have heq : ((n : ℝ) / 2) / (((n : ℝ) + 1) / 2) = 1 - 1 / ((n : ℝ) + 1) := by
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1_ne]; ring
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨9, fun n hn ↦ ?_⟩
    obtain ⟨_, hhi⟩ := maxTreeAvgSizeOne_bounds_of_eight_lt (by omega : 8 < n)
    have hhi_r : (maxTreeAvgSizeOne n : ℝ) < (((n : ℚ) + 1) / 2 : ℚ) := by exact_mod_cast hhi
    push_cast at hhi_r
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
    rw [div_le_one₀ hpos]
    exact hhi_r.le

end MaxTreeAsymptotics

section TreeConjecture

/-- Conjecture of Dossou-Olory and Andriantiana (`arXiv:2510.23670`, Section 4): for every
$n \ge 4$, the subdivided star $R_n$ maximizes $av_1$ over all $n$-vertex trees. -/
def subdividedStarMaxTreeConjecture : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (T : SimpleGraph (Fin n)), T.IsTree →
    avgSize T 1 ≤ avgSize (subdividedStar n) 1

/-- Formulation of `subdividedStarMaxTreeConjecture` over arbitrary finite vertex types `V : Type u`
of cardinality $n$. -/
theorem subdividedStarMaxTreeConjecture_iff_forall_fintype.{u} :
    subdividedStarMaxTreeConjecture ↔
      ∀ (n : ℕ), 4 ≤ n → ∀ {V : Type u} [Fintype V] (T : SimpleGraph V),
        Fintype.card V = n → T.IsTree → avgSize T 1 ≤ avgSize (subdividedStar n) 1 := by
  constructor
  · intro hConj n hn V _ T hcard hT
    let e : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr hcard)
    let T' : SimpleGraph (Fin n) := T.comap e.symm
    have hiso : T ≃g T' := { toEquiv := e, map_rel_iff' := by intro a b; simp [T'] }
    rw [avgSize_iso hiso 1]
    exact hConj n hn T' (hiso.isTree_iff.mp hT)
  · intro hAll n hn T hT
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let T' : SimpleGraph (ULift.{u} (Fin n)) := T.comap e
    have hiso : T' ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
    rw [← avgSize_iso hiso 1]
    exact hAll n hn T' (by simp) (hiso.isTree_iff.mpr hT)

end TreeConjecture

end Papers.arxiv_2510_23670
