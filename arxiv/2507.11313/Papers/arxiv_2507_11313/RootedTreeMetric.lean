module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "Tree inference with varifold distances", arXiv:2507.11313 (v1),
   https://arxiv.org/abs/2507.11313. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.Geometry.Metric.TreeMetric.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Rooted Tree Hierarchy, Common Ancestor Decompositions, and Example Branching Tree

This module specializes the canonical rooted-tree and weighted-tree-metric APIs from
`PaperLib.Combinatorics.SimpleGraph.RootedTree`,
`PaperLib.Combinatorics.WeightedGraph.Metric`, and `PaperLib.Geometry.Metric.TreeMetric.Basic`
to the parent-child configurations ($i < j$, sequential triples $i < j < k$, branching triples
$i < j$ and $i < k$), lowest common ancestor path decompositions, and concrete 4-vertex branching
tree used in Maignant, Conrad, and von Tycowicz (`arXiv:2507.11313v1`).

## Main declarations

* `Papers.arxiv_2507_11313.IsParent`: Alias for `SimpleGraph.IsTree.IsChild` representing the
  rooted parent-child relation $i < j$.
* `Papers.arxiv_2507_11313.IsSequentialTriple`: Sequential triple $i < j < k$.
* `Papers.arxiv_2507_11313.IsBranchingTriple`: Branching triple $i < j$, $i < k$ ($j \neq k$).
* `Papers.arxiv_2507_11313.isChild_pair_classification`: Exhaustive four-way classification of
  pairs of distinct parent-child edges into sequential, branching, or vertex-disjoint pairs.
* `Papers.arxiv_2507_11313.exists_common_ancestor_uniquePath`: Existence of the lowest common
  ancestor splitting `hT.uniquePath i j` into `(hT.uniquePath m i).reverse.append
  (hT.uniquePath m j)` with support intersection $\{m\}$.
* `Papers.arxiv_2507_11313.isChild_getVert_uniquePath_of_mem_support`,
  `Papers.arxiv_2507_11313.uniquePath_getVert_pair_ne_of_ne`,
  `Papers.arxiv_2507_11313.uniquePath_getVert_pair_ne_of_common_ancestor`: Directed parent-child
  edge indexing along root-away tree paths.
* `Papers.arxiv_2507_11313.walk_weight_eq_sum_fin`: Indexed `Fin`-sum expansion of
  `SimpleGraph.Walk.weight`.
* `Papers.arxiv_2507_11313.exampleTree`: Concrete 4-vertex rooted branching tree on `Fin 4`.

## Source correspondence

* Section 2 (`GSI25-136.tex`, lines 73–137): rooted tree
  $T = (V, E, r)$, root-to-node paths, parent-child relation $i < j$, sequential nodes $i < j < k$,
  and branching nodes $i < j$, $i < k$.
* Section 4 (`GSI25-136.tex`, lines 165–289): common-ancestor decomposition and shortest-path sum
  representation along unique tree paths.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_11313

open SimpleGraph
open scoped BigOperators

variable {V : Type*} {T : SimpleGraph V}

/-! ### 1. Parent-Child, Sequential, and Branching Configurations -/

/-- In a tree `T` (`hT : T.IsTree`) with root `r`, `IsParent hT r i j` (denoted $i < j$ in the
paper) is the canonical rooted child relation `hT.IsChild r i j`. -/
abbrev IsParent (hT : T.IsTree) (r i j : V) : Prop :=
  hT.IsChild r i j

/-- Three vertices `i, j, k` form a sequential parent-child triple ($i < j < k$ in the paper) if
`i` is the parent of `j` and `j` is the parent of `k`. -/
def IsSequentialTriple (hT : T.IsTree) (r i j k : V) : Prop :=
  hT.IsChild r i j ∧ hT.IsChild r j k

theorem isSequentialTriple_def (hT : T.IsTree) (r i j k : V) :
    IsSequentialTriple hT r i j k = (hT.IsChild r i j ∧ hT.IsChild r j k) := by rfl

@[simp, grind =]
theorem isSequentialTriple_iff (hT : T.IsTree) (r i j k : V) :
    IsSequentialTriple hT r i j k ↔ hT.IsChild r i j ∧ hT.IsChild r j k := Iff.rfl

/-- Three vertices `i, j, k` form a branching triple ($i < j$ and $i < k$ with $j \neq k$) if `i`
is the common parent of two distinct children `j` and `k`. -/
def IsBranchingTriple (hT : T.IsTree) (r i j k : V) : Prop :=
  hT.IsChild r i j ∧ hT.IsChild r i k ∧ j ≠ k

theorem isBranchingTriple_def (hT : T.IsTree) (r i j k : V) :
    IsBranchingTriple hT r i j k = (hT.IsChild r i j ∧ hT.IsChild r i k ∧ j ≠ k) := by rfl

@[simp, grind =]
theorem isBranchingTriple_iff (hT : T.IsTree) (r i j k : V) :
    IsBranchingTriple hT r i j k ↔ hT.IsChild r i j ∧ hT.IsChild r i k ∧ j ≠ k := Iff.rfl

/-- Exhaustive four-way classification of any two distinct parent-child edges `(a₁, b₁)` and
`(a₂, b₂)` in a rooted tree `T`: either they form a sequential two-edge path
($a_1 < b_1 = a_2 < b_2$ or $a_2 < b_2 = a_1 < b_1$), or they branch from a common parent
($a_1 = a_2$ with $b_1 \neq b_2$), or they are vertex-disjoint. -/
theorem isChild_pair_classification (hT : T.IsTree) {r a₁ b₁ a₂ b₂ : V}
    (h₁ : hT.IsChild r a₁ b₁) (h₂ : hT.IsChild r a₂ b₂) (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    b₁ = a₂ ∨ b₂ = a₁ ∨ (a₁ = a₂ ∧ b₁ ≠ b₂) ∨ ({a₁, b₁} ∩ {a₂, b₂} : Set V) = ∅ := by
  by_cases hba₁ : b₁ = a₂
  · exact Or.inl hba₁
  by_cases hba₂ : b₂ = a₁
  · exact Or.inr (Or.inl hba₂)
  by_cases ha : a₁ = a₂
  · have hb : b₁ ≠ b₂ := fun hb ↦ hne (Prod.ext ha hb)
    exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hb : b₁ ≠ b₂ := fun hb ↦ ha (h₁.unique_parent (hb ▸ h₂))
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) (h | h)
    · exact ha h
    · exact hba₂ h.symm
    · exact hba₁ h
    · exact hb h

/-! ### 2. Indexed Walk Weights and Lowest Common Ancestor Decompositions -/

/-- The edge weight `Walk.weight w p` along a walk `p` equals the indexed sum over the `p.length`
consecutive vertex pairs `(p.getVert k.castSucc, p.getVert k.succ)`. -/
theorem walk_weight_eq_sum_fin (w : V → V → ℝ) {u v : V} (p : T.Walk u v) :
    p.weight w = ∑ k : Fin p.length, w (p.getVert k.castSucc) (p.getVert k.succ) := by
  induction p with
  | nil =>
    rw [Walk.weight_nil]
    exact (Finset.sum_empty (f := fun k : Fin 0 ↦ w _ _)).symm
  | cons h q ih =>
    rw [Walk.weight_cons, ih, Walk.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, zero_add,
      Walk.getVert_zero, Walk.getVert_cons_succ]

private theorem walk_append_cons {u v w z : V} (p : T.Walk u v) (hadj : T.Adj v w)
    (q : T.Walk w z) : p.append (Walk.cons hadj q) = (p.concat hadj).append q := by
  induction p with
  | nil => rfl
  | cons h p' ih => simp [Walk.concat, ih]

private theorem walk_support_eq_cons {u v : V} (p : T.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

private theorem isPath_of_append_left {u v w : V} {p : T.Walk u v} {q : T.Walk v w}
    (h : (p.append q).IsPath) : p.IsPath := by
  rw [Walk.isPath_append] at h
  exact h.1

private theorem isPath_append_cons_of_not_mem_support (hT : T.IsTree) {x i u k : V}
    {q : T.Walk x i} {p' : T.Walk u k} (hq : q.IsPath) (hp' : p'.IsPath)
    (hadj : T.Adj i u) (hu : u ∉ q.support) (hi : i ∉ p'.support) :
    (q.append (Walk.cons hadj p')).IsPath := by
  classical
  have hcons : (Walk.cons hadj p').IsPath := hp'.cons hi
  rw [Walk.isPath_append]
  refine ⟨hq, hcons.tail, List.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
  rw [Walk.support_cons, List.tail_cons] at hz₂
  let q₁ : T.Walk z i := q.dropUntil z hz₁
  let p₁ : T.Walk z u := (p'.takeUntil z hz₂).reverse
  have hu₁ : u ∉ q₁.support := fun h ↦ hu (q.support_dropUntil_subset_support hz₁ h)
  have hi₁ : i ∉ p₁.support := fun h ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at h
    exact hi (p'.support_takeUntil_subset_support hz₂ h)
  exact hi₁ (hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
    (hp'.takeUntil hz₂).reverse (hq.dropUntil hz₁) hadj.symm hu₁)

private theorem isPath_getVert_inj {u v : V} {q : T.Walk u v} (hq : q.IsPath)
    {i j : ℕ} (hi : i ≤ q.length) (hj : j ≤ q.length) (heq : q.getVert i = q.getVert j) :
    i = j := by
  induction q generalizing i j with
  | nil => rw [Walk.length_nil] at hi hj; omega
  | cons hadj q' ih =>
    rw [Walk.cons_isPath_iff] at hq
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        rw [Walk.getVert_zero, Walk.getVert_cons_succ] at heq
        exact (hq.2 (heq ▸ q'.getVert_mem_support j')).elim
    | succ i' =>
      cases j with
      | zero =>
        rw [Walk.getVert_cons_succ, Walk.getVert_zero] at heq
        exact (hq.2 (heq.symm ▸ q'.getVert_mem_support i')).elim
      | succ j' =>
        rw [Walk.getVert_cons_succ, Walk.getVert_cons_succ] at heq
        rw [Walk.length_cons] at hi hj
        exact congrArg Nat.succ
          (ih hq.1 (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) heq)

/-- If the root path `hT.uniquePath r u` splits as `(hT.uniquePath r m).append (Walk.cons hadj q')`,
then `m` is the parent of `w` (`hT.IsChild r m w`), `hT.uniquePath r w` extends `hT.uniquePath r m`
by `hadj`, and `hT.uniquePath r u` splits at `w` as `(hT.uniquePath r w).append q'`. -/
theorem isChild_of_uniquePath_eq_append_cons (hT : T.IsTree) {r m w u : V}
    (hadj : T.Adj m w) (q' : T.Walk w u)
    (hq : hT.uniquePath r u = (hT.uniquePath r m).append (Walk.cons hadj q')) :
    hT.IsChild r m w ∧ hT.uniquePath r w = (hT.uniquePath r m).concat hadj ∧
      hT.uniquePath r u = (hT.uniquePath r w).append q' := by
  have hconcat_app : hT.uniquePath r u = ((hT.uniquePath r m).concat hadj).append q' := by
    rw [hq, walk_append_cons]
  have hpath_concat : ((hT.uniquePath r m).concat hadj).IsPath :=
    isPath_of_append_left (hconcat_app ▸ hT.uniquePath_isPath r u)
  have hrw : hT.uniquePath r w = (hT.uniquePath r m).concat hadj :=
    (hT.uniquePath_eq_of_isPath hpath_concat).symm
  have hdist : T.dist r w = T.dist r m + 1 := by
    rw [← hT.uniquePath_length_eq_dist r w, ← hT.uniquePath_length_eq_dist r m, hrw,
      Walk.length_concat]
  exact ⟨hT.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, hdist⟩, hrw, by rwa [← hrw] at hconcat_app⟩

private theorem isChild_getVert_of_uniquePath_eq_append (hT : T.IsTree) {r m u : V}
    (q : T.Walk m u) (hq : hT.uniquePath r u = (hT.uniquePath r m).append q) (k : Fin q.length) :
    hT.IsChild r (q.getVert k.castSucc) (q.getVert k.succ) := by
  induction q with
  | nil => exact Fin.elim0 k
  | cons hadj q' ih =>
    obtain ⟨hmw, _, hq'⟩ := isChild_of_uniquePath_eq_append_cons hT hadj q' hq
    refine Fin.cases (by simpa using hmw) (fun k' ↦ ?_) k
    simpa [Fin.castSucc_succ, Walk.getVert_cons_succ] using ih hq' k'

/-- Along the unique tree path `hT.uniquePath m u` from any ancestor `m` of `u`, every consecutive
vertex step is a directed parent-child edge `hT.IsChild r`. -/
theorem isChild_getVert_uniquePath_of_mem_support (hT : T.IsTree) {r m u : V}
    (hm : hT.IsAncestor r m u) (k : Fin (hT.uniquePath m u).length) :
    hT.IsChild r ((hT.uniquePath m u).getVert k.castSucc) ((hT.uniquePath m u).getVert k.succ) :=
  isChild_getVert_of_uniquePath_eq_append hT (hT.uniquePath m u)
    (hT.uniquePath_append_of_mem_support hm).symm k

/-- Distinct step indices `k₁ ≠ k₂` along `hT.uniquePath m u` yield distinct directed edges. -/
theorem uniquePath_getVert_pair_ne_of_ne (hT : T.IsTree) (m u : V)
    {k₁ k₂ : Fin (hT.uniquePath m u).length} (hne : k₁ ≠ k₂) :
    (((hT.uniquePath m u).getVert k₁.castSucc, (hT.uniquePath m u).getVert k₁.succ) : V × V) ≠
      ((hT.uniquePath m u).getVert k₂.castSucc, (hT.uniquePath m u).getVert k₂.succ) :=
  fun heq ↦ hne (Fin.ext (isPath_getVert_inj (hT.uniquePath_isPath m u) k₁.isLt.le k₂.isLt.le
    (congrArg Prod.fst heq)))

private theorem exists_common_ancestor_aux (hT : T.IsTree) {r u i j : V}
    (p : T.Walk u i) (hp : p = hT.uniquePath u i)
    (hu_ri : hT.IsAncestor r u i) (hu_rj : hT.IsAncestor r u j) :
    ∃ m : V, hT.IsAncestor r m i ∧ hT.IsAncestor r m j ∧
      m ∈ (hT.uniquePath i j).support ∧
      hT.uniquePath i j = (hT.uniquePath m i).reverse.append (hT.uniquePath m j) ∧
      ∀ x, x ∈ (hT.uniquePath m i).support → x ∈ (hT.uniquePath m j).support → x = m := by
  induction p with
  | @nil u =>
    exact ⟨u, hu_ri, hu_rj, Walk.start_mem_support _, by simp, fun x hx _ ↦ by simpa using hx⟩
  | @cons u w i hadj p' ih =>
    have hcons_path : (Walk.cons hadj p').IsPath := hp ▸ hT.uniquePath_isPath u i
    obtain ⟨hp'_path, hu_not_mem⟩ := (Walk.cons_isPath_iff hadj p').mp hcons_path
    have hp'_eq : p' = hT.uniquePath w i := hT.uniquePath_eq_of_isPath hp'_path
    have h_ri_split : hT.uniquePath r i = (hT.uniquePath r u).append (Walk.cons hadj p') := by
      rw [hp, hT.uniquePath_append_of_mem_support hu_ri]
    have hw_ri : hT.IsAncestor r w i := by
      rw [SimpleGraph.IsTree.isAncestor_def, h_ri_split, Walk.mem_support_append_iff]
      exact Or.inr (List.mem_cons_of_mem u (Walk.start_mem_support p'))
    by_cases hw_rj : hT.IsAncestor r w j
    · exact ih hp'_eq hw_ri hw_rj
    · have hw_not_uj : w ∉ (hT.uniquePath u j).support := fun hw_uj ↦ hw_rj <| by
        rw [SimpleGraph.IsTree.isAncestor_def, ← hT.uniquePath_append_of_mem_support hu_rj,
          Walk.mem_support_append_iff]
        exact Or.inr hw_uj
      have hw_not_ju : w ∉ (hT.uniquePath j u).support := by
        rwa [← hT.uniquePath_reverse u j, Walk.support_reverse, List.mem_reverse]
      have hpath_ji : ((hT.uniquePath j u).append (Walk.cons hadj p')).IsPath :=
        isPath_append_cons_of_not_mem_support hT (hT.uniquePath_isPath j u) hp'_path
          hadj hw_not_ju hu_not_mem
      have hpath_ij : (((hT.uniquePath u i).reverse).append (hT.uniquePath u j)).IsPath := by
        have hrev := hpath_ji.reverse
        rwa [Walk.reverse_append, hp, hT.uniquePath_reverse j u] at hrev
      have h_ij_eq : hT.uniquePath i j = (hT.uniquePath u i).reverse.append (hT.uniquePath u j) :=
        (hT.uniquePath_eq_of_isPath hpath_ij).symm
      have hu_ij : u ∈ (hT.uniquePath i j).support := by
        rw [h_ij_eq, Walk.mem_support_append_iff]
        exact Or.inr (Walk.start_mem_support _)
      refine ⟨u, hu_ri, hu_rj, hu_ij, h_ij_eq, fun x hxi hxj ↦ ?_⟩
      rw [Walk.isPath_append] at hpath_ij
      have hxi_rev : x ∈ ((hT.uniquePath u i).reverse).support := by
        rwa [Walk.support_reverse, List.mem_reverse]
      rw [walk_support_eq_cons (hT.uniquePath u j)] at hxj
      rcases List.mem_cons.mp hxj with rfl | hxj_tail
      · rfl
      · exact (List.disjoint_left.mp hpath_ij.2.2 hxi_rev hxj_tail).elim

/-- For any two vertices `i, j` in a tree `T` rooted at `r`, there exists a lowest common ancestor
`m` lying on `hT.uniquePath i j` such that `hT.uniquePath i j = (hT.uniquePath m i).reverse.append
(hT.uniquePath m j)` and the paths from `m` to `i` and `j` intersect only at `m`. -/
theorem exists_common_ancestor_uniquePath (hT : T.IsTree) (r i j : V) :
    ∃ m : V, hT.IsAncestor r m i ∧ hT.IsAncestor r m j ∧
      m ∈ (hT.uniquePath i j).support ∧
      hT.uniquePath i j = (hT.uniquePath m i).reverse.append (hT.uniquePath m j) ∧
      ∀ x, x ∈ (hT.uniquePath m i).support → x ∈ (hT.uniquePath m j).support → x = m :=
  exists_common_ancestor_aux hT (hT.uniquePath r i) rfl
    (hT.isAncestor_root r i) (hT.isAncestor_root r j)

/-- If the tree paths from `m` to `i` and from `m` to `j` intersect only at `m`, then any edge
step along `hT.uniquePath m i` is distinct from any edge step along `hT.uniquePath m j`. -/
theorem uniquePath_getVert_pair_ne_of_common_ancestor (hT : T.IsTree) {m i j : V}
    (hinter : ∀ x, x ∈ (hT.uniquePath m i).support → x ∈ (hT.uniquePath m j).support → x = m)
    (k₁ : Fin (hT.uniquePath m i).length) (k₂ : Fin (hT.uniquePath m j).length) :
    (((hT.uniquePath m i).getVert k₁.castSucc, (hT.uniquePath m i).getVert k₁.succ) : V × V) ≠
      ((hT.uniquePath m j).getVert k₂.castSucc, (hT.uniquePath m j).getVert k₂.succ) := by
  intro heq
  have h2 : (hT.uniquePath m i).getVert k₁.succ = (hT.uniquePath m j).getVert k₂.succ :=
    congrArg Prod.snd heq
  have hmem₁ : (hT.uniquePath m i).getVert k₁.succ ∈ (hT.uniquePath m i).support :=
    Walk.getVert_mem_support _ _
  have hmem₂ : (hT.uniquePath m i).getVert k₁.succ ∈ (hT.uniquePath m j).support := by
    rw [h2]; exact Walk.getVert_mem_support _ _
  have hm : (hT.uniquePath m i).getVert k₁.succ = (hT.uniquePath m i).getVert 0 := by
    rw [Walk.getVert_zero]; exact hinter _ hmem₁ hmem₂
  exact Nat.succ_ne_zero k₁.val
    (isPath_getVert_inj (hT.uniquePath_isPath m i) (Nat.succ_le_of_lt k₁.isLt) (Nat.zero_le _) hm)

/-! ### 3. Concrete 4-Vertex Branching Tree on `Fin 4` -/

/-- Concrete 4-vertex branching tree on `Fin 4` rooted at `0`, with edges `{0, 1}`, `{1, 2}`,
and `{0, 3}`. This tree contains both a sequential 2-edge branch `0 - 1 - 2` and a branching fork
at the root `1 - 0 - 3`. -/
@[expose]
def exampleTree : SimpleGraph (Fin 4) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by revert h; fin_cases i <;> decide⟩

instance instDecidableRelExampleTreeAdj : DecidableRel exampleTree.Adj := fun i j ↦ by
  dsimp [exampleTree]
  infer_instance

/-- The 4-vertex graph `exampleTree` is connected. -/
theorem exampleTree_connected : exampleTree.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  fin_cases v
  · exact Reachable.refl 0
  · exact Adj.reachable (by decide : exampleTree.Adj 0 1)
  · exact (Adj.reachable (by decide : exampleTree.Adj 0 1)).trans
      (Adj.reachable (by decide : exampleTree.Adj 1 2))
  · exact Adj.reachable (by decide : exampleTree.Adj 0 3)

/-- The 4-vertex graph `exampleTree` is a tree. -/
theorem exampleTree_isTree : exampleTree.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨exampleTree_connected, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  decide

@[simp]
theorem dist_exampleTree_zero_one : exampleTree.dist 0 1 = 1 :=
  dist_eq_one_iff_adj.mpr (by decide)

@[simp]
theorem dist_exampleTree_zero_three : exampleTree.dist 0 3 = 1 :=
  dist_eq_one_iff_adj.mpr (by decide)

@[simp]
theorem dist_exampleTree_zero_two : exampleTree.dist 0 2 = 2 := by
  let p : exampleTree.Walk 0 2 :=
    Walk.cons (by decide : exampleTree.Adj 0 1)
      (Walk.cons (by decide : exampleTree.Adj 1 2) Walk.nil)
  have hp : p.IsPath := Walk.IsPath.mk' (by decide)
  rw [← exampleTree_isTree.uniquePath_length_eq_dist 0 2,
    ← exampleTree_isTree.uniquePath_eq_of_isPath hp]
  rfl

/-- Vertex `0` is the parent of vertex `1` in `exampleTree` rooted at `0`. -/
theorem isParent_exampleTree_zero_one : IsParent exampleTree_isTree 0 0 1 :=
  exampleTree_isTree.isChild_iff_adj_and_dist_eq.mpr ⟨by decide, by simp⟩

/-- Vertex `1` is the parent of vertex `2` in `exampleTree` rooted at `0`. -/
theorem isParent_exampleTree_one_two : IsParent exampleTree_isTree 0 1 2 :=
  exampleTree_isTree.isChild_iff_adj_and_dist_eq.mpr ⟨by decide, by simp⟩

/-- Vertex `0` is the parent of vertex `3` in `exampleTree` rooted at `0`. -/
theorem isParent_exampleTree_zero_three : IsParent exampleTree_isTree 0 0 3 :=
  exampleTree_isTree.isChild_iff_adj_and_dist_eq.mpr ⟨by decide, by simp⟩

/-- Complete characterization of the parent-child relation in `exampleTree` rooted at `0`. -/
theorem isParent_exampleTree_iff (i j : Fin 4) :
    IsParent exampleTree_isTree 0 i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3) := by
  rw [IsParent, exampleTree_isTree.isChild_iff_adj_and_dist_eq]
  fin_cases i <;> fin_cases j <;>
    simp +decide [dist_exampleTree_zero_one, dist_exampleTree_zero_two, dist_exampleTree_zero_three]

/-- Vertices `0, 1, 2` form a sequential parent-child triple ($0 < 1 < 2$) in `exampleTree`. -/
theorem isSequentialTriple_exampleTree_zero_one_two :
    IsSequentialTriple exampleTree_isTree 0 0 1 2 :=
  ⟨isParent_exampleTree_zero_one, isParent_exampleTree_one_two⟩

/-- Vertices `0, 1, 3` form a branching parent-child triple ($0 < 1$, $0 < 3$, $1 \neq 3$). -/
theorem isBranchingTriple_exampleTree_zero_one_three :
    IsBranchingTriple exampleTree_isTree 0 0 1 3 :=
  ⟨isParent_exampleTree_zero_one, isParent_exampleTree_zero_three, by decide⟩

end Papers.arxiv_2507_11313
