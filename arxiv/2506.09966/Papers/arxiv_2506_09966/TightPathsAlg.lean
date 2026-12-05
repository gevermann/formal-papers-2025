module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Balcázar, "Tight Paths and Tight
   Pairs in Weighted Directed Graphs", arXiv:2506.09966, https://arxiv.org/abs/2506.09966.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2506_09966.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Zip
import Mathlib.Tactic.Linarith

/-!
# Algorithm for Tight Paths in General Weighted Directed Graphs (Section 3)

This module formalizes Section 3 ("Algorithm for the general case") of José Luis Balcázar,
*Tight Paths and Tight Pairs in Weighted Directed Graphs* (`arXiv:2506.09966`), including
Algorithm 2 (`\label{a:tightpaths}`, `main.tex` L784–814) and its correctness proof (Subsection
3.1: Lemma 16 `\label{l:pathsTinG}`, Lemma 17 `\label{l:pathsGinT}`, and Theorem 18).

## Implementation note

In the Algorithm 2 pseudocode (`main.tex` L803), the push line prints
`push (v, d + d(v, u))` with the loop variables `v` and `u` swapped relative to L802, L838–843,
Lemma 16 (`main.tex` L870–894), and Algorithm 3 (`main.tex` L1071). Following the text and proof
of Lemma 16, each pushed stack entry stores the newly created tree node representing the
successor `u` together with its accumulated path cost `d + d(v, u)`.

## Main definitions

* `Papers.arxiv_2506_09966.PathTreeNode`: a node in the bookkeeping tree storing a graph vertex
  and an optional parent node index (`main.tex` L834–843).
* `Papers.arxiv_2506_09966.reconstructRev` and `reconstructPath`: upward parent-pointer walk
  and reconstructed path from the root (`main.tex` L807, L841–843, L906–907).
* `Papers.arxiv_2506_09966.TightPathState`, `tightPathsStep`, `tightPathsRun`,
  `tightPathsFinalState`, `tightPathsAlg`, `tightPathsAllAlg`: Algorithm 2 (`\label{a:tightpaths}`,
  `main.tex` L784–814), terminating via a well-founded edge-budget potential without fuel.

## Main results

* `Papers.arxiv_2506_09966.tightPathsStep_push_spec` and `tightPathsRun_tree_prefix`: Lemma 16
  (`\label{l:pathsTinG}`, `main.tex` L870–900).
* `Papers.arxiv_2506_09966.tightPathsAlg_tree_complete`: Lemma 17 (`\label{l:pathsGinT}`,
  `main.tex` L902–927).
* `Papers.arxiv_2506_09966.tightPathsAlg_correct` and `tightPathsAllAlg_correct`: Theorem 18
  (`main.tex` L929–958).
-/

public section

namespace Papers.arxiv_2506_09966

open TauCeti

/-- A node of the bookkeeping tree maintained by Algorithm 2 (`main.tex` L834–843). Each node
records a graph vertex together with a pointer (index) to its parent node in the tree, or `none`
at the root (index `0`). -/
@[ext]
structure PathTreeNode (V : Type*) where
  /-- Graph vertex represented by this tree node. -/
  vertex : V
  /-- Parent index in the tree (`none` for the root node). -/
  parent : Option ℕ

/-- State of the `while` loop in Algorithm 2 (`main.tex` L793–808). -/
@[ext]
structure TightPathState (V : Type*) where
  /-- Bookkeeping tree of explored path prefixes (index `0` is the root). -/
  tree : List (PathTreeNode V)
  /-- Stack of `(treeNodeIndex, pathCost)` entries awaiting expansion. -/
  stack : List (ℕ × ℝ)
  /-- Accumulated set `R` of tight paths (as vertex lists) starting at the root. -/
  results : Finset (List V)

section TreeReconstruction

variable {V : Type*}

/-- Walk parent pointers upward from tree node `nid`, bounded by `fuel` steps. On any valid tree
where parent indices strictly decrease, `fuel = nid + 1` always reaches the root. -/
def reconstructRevAux (tree : List (PathTreeNode V)) : ℕ → ℕ → List V
  | 0, _ => []
  | fuel + 1, nid =>
    match tree[nid]? with
    | none => []
    | some node =>
      match node.parent with
      | none => [node.vertex]
      | some pid => node.vertex :: reconstructRevAux tree fuel pid

/-- Sequence of graph vertices obtained by following parent pointers upward from tree node `nid`
to the root (`main.tex` L906–907). -/
def reconstructRev (tree : List (PathTreeNode V)) (nid : ℕ) : List V :=
  reconstructRevAux tree (nid + 1) nid

/-- Path from the root to tree node `nid` reconstructed from parent pointers (`main.tex` L807,
L841–843). -/
def reconstructPath (tree : List (PathTreeNode V)) (nid : ℕ) : List V :=
  (reconstructRev tree nid).reverse

/-- Accumulated path cost computed by walking parent pointers upward from `nid` to the root. -/
def nodeCostAux (G : WeightedDigraph V) (tree : List (PathTreeNode V)) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | fuel + 1, nid =>
    match tree[nid]? with
    | none => 0
    | some node =>
      match node.parent with
      | none => 0
      | some pid =>
        match tree[pid]? with
        | none => 0
        | some pnode => nodeCostAux G tree fuel pid + G.cost pnode.vertex node.vertex

/-- Cost of the path in `G` represented by tree node `nid`. -/
def nodeCost (G : WeightedDigraph V) (tree : List (PathTreeNode V)) (nid : ℕ) : ℝ :=
  nodeCostAux G tree (nid + 1) nid

/-- Validity invariant for the bookkeeping tree `tree` rooted at `root`: node `0` is `⟨root, none⟩`
and every node `i > 0` points to a strictly earlier parent `pid < i` connected by a directed edge
in `G`. -/
def IsValidTree (G : WeightedDigraph V) (root : V) (tree : List (PathTreeNode V)) : Prop :=
  (∃ h0 : 0 < tree.length, tree[0] = ⟨root, none⟩) ∧
    ∀ i (hi : i < tree.length), 0 < i →
      ∃ pid, ∃ hpid : pid < i,
        tree[i].parent = some pid ∧ G.Adj tree[pid].vertex tree[i].vertex

private theorem reconstructRevAux_eq_of_ge {G : WeightedDigraph V} {root : V}
    {tree : List (PathTreeNode V)} (ht : IsValidTree G root tree) :
    ∀ nid, nid < tree.length → ∀ fuel, nid + 1 ≤ fuel →
      reconstructRevAux tree fuel nid = reconstructRev tree nid := by
  intro nid
  induction nid using Nat.strong_induction_on with
  | _ nid ih =>
    intro hnid fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold reconstructRev reconstructRevAux
      rw [List.getElem?_eq_getElem hnid]
      dsimp only
      rcases Nat.eq_zero_or_pos nid with rfl | hpos
      · obtain ⟨_, h0⟩ := ht.1
        rw [h0]
      · obtain ⟨pid, hpid, hpar, _⟩ := ht.2 nid hnid hpos
        rw [hpar]
        dsimp only
        have h1 : reconstructRevAux tree fuel' pid = reconstructRev tree pid :=
          ih pid hpid (hpid.trans hnid) fuel' (by omega)
        have h2 : reconstructRevAux tree nid pid = reconstructRev tree pid :=
          ih pid hpid (hpid.trans hnid) nid (by omega)
        rw [h1, h2]

/-- On a valid tree, `reconstructRev` at the root returns `[root]`. -/
theorem reconstructRev_zero {G : WeightedDigraph V} {root : V}
    {tree : List (PathTreeNode V)} (ht : IsValidTree G root tree) :
    reconstructRev tree 0 = [root] := by
  obtain ⟨h0, hroot⟩ := ht.1
  unfold reconstructRev reconstructRevAux
  rw [List.getElem?_eq_getElem h0, hroot]

/-- On a valid tree, `reconstructRev` at a non-root node `nid` with parent `pid < nid` prepends
`tree[nid].vertex` to `reconstructRev tree pid`. -/
theorem reconstructRev_of_parent {G : WeightedDigraph V} {root : V}
    {tree : List (PathTreeNode V)} (ht : IsValidTree G root tree) {nid pid : ℕ}
    (hnid : nid < tree.length) (hpid : pid < nid) (hpar : tree[nid].parent = some pid) :
    reconstructRev tree nid = tree[nid].vertex :: reconstructRev tree pid := by
  unfold reconstructRev
  rw [reconstructRevAux, List.getElem?_eq_getElem hnid]
  dsimp only
  rw [hpar]
  dsimp only
  congr 1
  exact reconstructRevAux_eq_of_ge ht pid (hpid.trans hnid) nid (by omega)

/-- On a valid tree, `reconstructPath` at the root returns `[root]`. -/
theorem reconstructPath_zero {G : WeightedDigraph V} {root : V}
    {tree : List (PathTreeNode V)} (ht : IsValidTree G root tree) :
    reconstructPath tree 0 = [root] := by
  simp [reconstructPath, reconstructRev_zero ht]

/-- On a valid tree, `reconstructPath` at `nid` with parent `pid < nid` appends `tree[nid].vertex`
to `reconstructPath tree pid`. -/
theorem reconstructPath_of_parent {G : WeightedDigraph V} {root : V}
    {tree : List (PathTreeNode V)} (ht : IsValidTree G root tree) {nid pid : ℕ}
    (hnid : nid < tree.length) (hpid : pid < nid) (hpar : tree[nid].parent = some pid) :
    reconstructPath tree nid = reconstructPath tree pid ++ [tree[nid].vertex] := by
  simp [reconstructPath, reconstructRev_of_parent ht hnid hpid hpar]

private theorem nodeCostAux_eq_of_ge {G : WeightedDigraph V} {root : V}
    {tree : List (PathTreeNode V)} (ht : IsValidTree G root tree) :
    ∀ nid, nid < tree.length → ∀ fuel, nid + 1 ≤ fuel →
      nodeCostAux G tree fuel nid = nodeCost G tree nid := by
  intro nid
  induction nid using Nat.strong_induction_on with
  | _ nid ih =>
    intro hnid fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold nodeCost nodeCostAux
      rw [List.getElem?_eq_getElem hnid]
      dsimp only
      rcases Nat.eq_zero_or_pos nid with rfl | hpos
      · obtain ⟨_, h0⟩ := ht.1
        rw [h0]
      · obtain ⟨pid, hpid, hpar, _⟩ := ht.2 nid hnid hpos
        rw [hpar]
        dsimp only
        rw [List.getElem?_eq_getElem (hpid.trans hnid)]
        dsimp only
        have h1 : nodeCostAux G tree fuel' pid = nodeCost G tree pid :=
          ih pid hpid (hpid.trans hnid) fuel' (by omega)
        have h2 : nodeCostAux G tree nid pid = nodeCost G tree pid :=
          ih pid hpid (hpid.trans hnid) nid (by omega)
        rw [h1, h2]

/-- On a valid tree, the root has path cost `0`. -/
theorem nodeCost_zero {G : WeightedDigraph V} {root : V}
    {tree : List (PathTreeNode V)} (ht : IsValidTree G root tree) :
    nodeCost G tree 0 = 0 := by
  obtain ⟨h0, hroot⟩ := ht.1
  unfold nodeCost nodeCostAux
  rw [List.getElem?_eq_getElem h0, hroot]

/-- On a valid tree, the path cost at `nid` with parent `pid < nid` equals
`nodeCost G tree pid + G.cost tree[pid].vertex tree[nid].vertex`. -/
theorem nodeCost_of_parent {G : WeightedDigraph V} {root : V}
    {tree : List (PathTreeNode V)} (ht : IsValidTree G root tree) {nid pid : ℕ}
    (hnid : nid < tree.length) (hpid : pid < nid) (hpar : tree[nid].parent = some pid) :
    nodeCost G tree nid =
      nodeCost G tree pid + G.cost tree[pid].vertex tree[nid].vertex := by
  unfold nodeCost
  rw [nodeCostAux, List.getElem?_eq_getElem hnid]
  dsimp only
  rw [hpar]
  dsimp only
  rw [List.getElem?_eq_getElem (hpid.trans hnid)]
  dsimp only
  congr 1
  exact nodeCostAux_eq_of_ge ht pid (hpid.trans hnid) nid (by omega)

/-- Appending new nodes to a valid tree preserves `reconstructRev` for all existing nodes. -/
theorem reconstructRev_append {G : WeightedDigraph V} {root : V}
    {tree extra : List (PathTreeNode V)} (ht : IsValidTree G root tree)
    {nid : ℕ} (hnid : nid < tree.length) :
    reconstructRev (tree ++ extra) nid = reconstructRev tree nid := by
  have hsame : ∀ k, k < tree.length → ∀ fuel, k + 1 ≤ fuel →
      reconstructRevAux (tree ++ extra) fuel k = reconstructRevAux tree fuel k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro hk fuel hfuel
      cases fuel with
      | zero => omega
      | succ fuel' =>
        have hk' : k < (tree ++ extra).length := by simp; omega
        rw [reconstructRevAux, reconstructRevAux,
          List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk,
          List.getElem_append_left hk]
        dsimp only
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · obtain ⟨_, h0⟩ := ht.1
          rw [h0]
        · obtain ⟨pk, hpk, hpkpar, _⟩ := ht.2 k hk hkpos
          rw [hpkpar]
          dsimp only
          congr 1
          exact ihk pk hpk (hpk.trans hk) fuel' (by omega)
  exact hsame nid hnid (nid + 1) le_rfl

/-- Appending new nodes to a valid tree preserves `reconstructPath` for all existing nodes. -/
theorem reconstructPath_append {G : WeightedDigraph V} {root : V}
    {tree extra : List (PathTreeNode V)} (ht : IsValidTree G root tree)
    {nid : ℕ} (hnid : nid < tree.length) :
    reconstructPath (tree ++ extra) nid = reconstructPath tree nid := by
  simp [reconstructPath, reconstructRev_append ht hnid]

/-- Appending new nodes to a valid tree preserves `nodeCost` for all existing nodes. -/
theorem nodeCost_append {G : WeightedDigraph V} {root : V}
    {tree extra : List (PathTreeNode V)} (ht : IsValidTree G root tree)
    {nid : ℕ} (hnid : nid < tree.length) :
    nodeCost G (tree ++ extra) nid = nodeCost G tree nid := by
  have hsame : ∀ k, k < tree.length → ∀ fuel, k + 1 ≤ fuel →
      nodeCostAux G (tree ++ extra) fuel k = nodeCostAux G tree fuel k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro hk fuel hfuel
      cases fuel with
      | zero => omega
      | succ fuel' =>
        have hk' : k < (tree ++ extra).length := by simp; omega
        rw [nodeCostAux, nodeCostAux,
          List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk,
          List.getElem_append_left hk]
        dsimp only
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · obtain ⟨_, h0⟩ := ht.1
          rw [h0]
        · obtain ⟨pk, hpk, hpkpar, _⟩ := ht.2 k hk hkpos
          have hpk' : pk < (tree ++ extra).length := by simp; omega
          rw [hpkpar]
          dsimp only
          rw [List.getElem?_eq_getElem hpk', List.getElem?_eq_getElem (hpk.trans hk),
            List.getElem_append_left (hpk.trans hk)]
          dsimp only
          congr 1
          exact ihk pk hpk (hpk.trans hk) fuel' (by omega)
  exact hsame nid hnid (nid + 1) le_rfl

/-- Every node `nid` in a valid tree represents a genuine walk in `G` from `root` to
`tree[nid].vertex` whose vertex list is `reconstructPath tree nid` and whose cost is
`nodeCost G tree nid`. -/
theorem exists_walk_of_validTree {G : WeightedDigraph V} {root : V}
    {tree : List (PathTreeNode V)} (ht : IsValidTree G root tree) :
    ∀ nid (hnid : nid < tree.length),
      ∃ p : G.Walk root tree[nid].vertex,
        p.vertices = reconstructPath tree nid ∧ G.pathCost p = nodeCost G tree nid := by
  intro nid
  induction nid using Nat.strong_induction_on with
  | _ nid ih =>
    intro hnid
    rcases Nat.eq_zero_or_pos nid with rfl | hpos
    · obtain ⟨_, h0⟩ := ht.1
      have hv : tree[0].vertex = root := by rw [h0]
      rw [hv]
      refine ⟨ArrowWalk.nil root, ?_, ?_⟩
      · simp [reconstructPath_zero ht]
      · simp [nodeCost_zero ht]
    · obtain ⟨pid, hpid, hpar, hadj⟩ := ht.2 nid hnid hpos
      obtain ⟨p, hpv, hpc⟩ := ih pid hpid (hpid.trans hnid)
      refine ⟨p.cons ⟨hadj⟩, ?_, ?_⟩
      · rw [ArrowWalk.vertices_cons, List.concat_eq_append, hpv,
          reconstructPath_of_parent ht hnid hpid hpar]
      · rw [WeightedDigraph.pathCost_cons, hpc, nodeCost_of_parent ht hnid hpid hpar]

end TreeReconstruction

/-! ### Algorithm 2 (`a:tightpaths`, `main.tex` L784–814) -/

section TightPathsAlgorithm

private noncomputable def minEdgeCost {V : Type*} [Finite V] (G : WeightedDigraph V) : ℝ :=
  G.exists_pos_le_cost.choose

private theorem minEdgeCost_pos {V : Type*} [Finite V] (G : WeightedDigraph V) :
    0 < minEdgeCost G :=
  G.exists_pos_le_cost.choose_spec.1

private theorem minEdgeCost_le {V : Type*} [Finite V] (G : WeightedDigraph V) {u v : V}
    (h : G.Adj u v) : minEdgeCost G ≤ G.cost u v :=
  G.exists_pos_le_cost.choose_spec.2 h

private theorem map_snd_zipIdx {α : Type*} (l : List α) (n : ℕ) :
    (l.zipIdx n).map Prod.snd = List.range' n l.length := by
  induction l generalizing n with
  | nil => simp
  | cons a t ih =>
    simp [List.zipIdx_cons, List.range'_succ, ih]

private noncomputable def edgeBudget (γ m d : ℝ) : ℕ :=
  Nat.floor ((γ - d) / m)

private noncomputable def stackPotential (M : ℕ) (γ m : ℝ) (stack : List (ℕ × ℝ)) : ℕ :=
  (stack.map fun e ↦ (M + 1) ^ edgeBudget γ m e.2).sum

private theorem edgeBudget_succ_le {γ m d c : ℝ} (hm : 0 < m) (hc : m ≤ c) (hle : d + c ≤ γ) :
    edgeBudget γ m (d + c) + 1 ≤ edgeBudget γ m d := by
  unfold edgeBudget
  have hnn : 0 ≤ (γ - (d + c)) / m := div_nonneg (by linarith) hm.le
  have h1 : (γ - (d + c)) / m + 1 ≤ (γ - d) / m := by
    have ha : γ - (d + c) ≤ γ - d - m := by linarith
    have hb : (γ - (d + c)) / m ≤ (γ - d - m) / m := div_le_div_of_nonneg_right ha hm.le
    have hdiv : (γ - d - m) / m = (γ - d) / m - 1 := by
      rw [sub_div, div_self hm.ne']
    linarith
  have h2 : (Nat.floor ((γ - (d + c)) / m) : ℝ) + 1 ≤ (γ - d) / m := by
    linarith [Nat.floor_le hnn]
  exact Nat.le_floor (by push_cast; exact h2)

/-- Initial state of Algorithm 2 (`main.tex` L793–795): tree containing only `root` at index `0`,
stack `[(0, 0)]`, and empty result set `∅`. -/
def tightPathsInit {V : Type*} (root : V) : TightPathState V :=
  ⟨[⟨root, none⟩], [(0, 0)], ∅⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single iteration of the `while` loop in Algorithm 2 (`main.tex` L797–808), scanning candidate
successors in `verts`. -/
noncomputable def tightPathsStep (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) (st : TightPathState V) : TightPathState V := by
  classical
  exact match st.stack with
  | [] => st
  | (pid, d) :: rest =>
    let v := (st.tree[pid]?).elim root PathTreeNode.vertex
    let extSuccs := verts.filter fun u ↦ G.Adj v u ∧ d + G.cost v u ≤ γ
    let base := st.tree.length
    let newNodes := extSuccs.map fun u ↦ PathTreeNode.mk u (some pid)
    let newPushes := (extSuccs.zipIdx base).map fun p ↦ (p.2, d + G.cost v p.1)
    let newResults :=
      if extSuccs.isEmpty ∧ (γ : WithTop ℝ) < G.minPredCost root + (d : WithTop ℝ) then
        insert (reconstructPath st.tree pid) st.results
      else st.results
    ⟨st.tree ++ newNodes, newPushes.reverse ++ rest, newResults⟩

private theorem list_sum_le_length_mul {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ B := h a (List.mem_cons_self ..)
    have ht : t.sum ≤ t.length * B := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem stackPotential_tightPathsStep_lt (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) (st : TightPathState V) (hne : st.stack ≠ []) :
    stackPotential verts.length γ (minEdgeCost G) (tightPathsStep G root γ verts st).stack <
      stackPotential verts.length γ (minEdgeCost G) st.stack := by
  classical
  cases hstack : st.stack with
  | nil => exact absurd hstack hne
  | cons head rest =>
    rcases head with ⟨pid, d⟩
    simp only [tightPathsStep, hstack]
    set v := (st.tree[pid]?).elim root PathTreeNode.vertex
    set extSuccs := verts.filter fun u ↦ G.Adj v u ∧ d + G.cost v u ≤ γ
    set newPushes := (extSuccs.zipIdx st.tree.length).map fun p ↦ (p.2, d + G.cost v p.1)
    set M := verts.length
    have hpot_lhs : stackPotential M γ (minEdgeCost G) (newPushes.reverse ++ rest) =
        stackPotential M γ (minEdgeCost G) newPushes + stackPotential M γ (minEdgeCost G) rest := by
      simp [stackPotential, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
    have hpot_rhs : stackPotential M γ (minEdgeCost G) ((pid, d) :: rest) =
        (M + 1) ^ edgeBudget γ (minEdgeCost G) d + stackPotential M γ (minEdgeCost G) rest := by
      simp [stackPotential]
    rw [hpot_lhs, hpot_rhs]
    suffices hlt : stackPotential M γ (minEdgeCost G) newPushes <
        (M + 1) ^ edgeBudget γ (minEdgeCost G) d by omega
    cases hext : extSuccs with
    | nil =>
      have hnp : newPushes = [] := by simp [newPushes, hext]
      rw [hnp]
      simp [stackPotential]
    | cons u₀ us =>
      have hu₀_mem : u₀ ∈ extSuccs := by rw [hext]; exact List.mem_cons_self ..
      have hu₀_prop : G.Adj v u₀ ∧ d + G.cost v u₀ ≤ γ :=
        (List.mem_filter.mp hu₀_mem).2 |> of_decide_eq_true
      have hb_pos : 1 ≤ edgeBudget γ (minEdgeCost G) d := by
        have h1 := edgeBudget_succ_le (minEdgeCost_pos G) (minEdgeCost_le G hu₀_prop.1) hu₀_prop.2
        omega
      set b := edgeBudget γ (minEdgeCost G) d - 1
      have hb_eq : edgeBudget γ (minEdgeCost G) d = b + 1 := by omega
      have hbound : ∀ x ∈ newPushes.map (fun e ↦ (M + 1) ^ edgeBudget γ (minEdgeCost G) e.2),
          x ≤ (M + 1) ^ b := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨e, he, rfl⟩ := hx
        rw [List.mem_map] at he
        obtain ⟨p, hp, rfl⟩ := he
        have hzip_spec := List.mem_zipIdx hp
        have hp_mem : p.1 ∈ extSuccs := by
          have hlt_idx : p.2 - st.tree.length < extSuccs.length := by omega
          exact hzip_spec.2.2 ▸ List.getElem_mem hlt_idx
        have hp_prop : G.Adj v p.1 ∧ d + G.cost v p.1 ≤ γ :=
          (List.mem_filter.mp hp_mem).2 |> of_decide_eq_true
        have hstep :=
          edgeBudget_succ_le (minEdgeCost_pos G) (minEdgeCost_le G hp_prop.1) hp_prop.2
        exact Nat.pow_le_pow_right (Nat.succ_pos M) (by dsimp only; omega)
      have hsum_le : stackPotential M γ (minEdgeCost G) newPushes ≤
          newPushes.length * (M + 1) ^ b := by
        simpa [stackPotential, List.length_map] using list_sum_le_length_mul hbound
      have hlen_le : newPushes.length ≤ M := by
        have h1 : newPushes.length = extSuccs.length := by simp [newPushes]
        have h2 : extSuccs.length ≤ verts.length := List.length_filter_le ..
        omega
      calc
        stackPotential M γ (minEdgeCost G) newPushes ≤ newPushes.length * (M + 1) ^ b := hsum_le
        _ ≤ M * (M + 1) ^ b := Nat.mul_le_mul_right _ hlen_le
        _ < (M + 1) * (M + 1) ^ b :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self M) (Nat.pow_pos (Nat.succ_pos M))
        _ = (M + 1) ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ = (M + 1) ^ edgeBudget γ (minEdgeCost G) d := by rw [hb_eq]

/-- Well-founded execution of the `while` loop of Algorithm 2 until the stack becomes empty
(`main.tex` L797–808). Terminates unconditionally via `stackPotential` without any fuel bound. -/
noncomputable def tightPathsRun (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) (st : TightPathState V) : TightPathState V :=
  if st.stack = [] then st
  else tightPathsRun G root γ verts (tightPathsStep G root γ verts st)
termination_by stackPotential verts.length γ (minEdgeCost G) st.stack
decreasing_by exact stackPotential_tightPathsStep_lt G root γ verts st (by assumption)

/-- Final state (tree, empty stack, and result set `R`) produced by Algorithm 2 starting from
`root` (`main.tex` L784–810). -/
noncomputable def tightPathsFinalState (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) : TightPathState V :=
  tightPathsRun G root γ verts (tightPathsInit root)

/-- **Algorithm 2 (`a:tightpaths`, `main.tex` L784–814)**: Set `R` of tight paths (as vertex
lists) in `G` for threshold `γ` starting at `root`. -/
noncomputable def tightPathsAlg (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) : Finset (List V) :=
  (tightPathsFinalState G root γ verts).results

/-- Full tight-paths algorithm running Algorithm 2 from every vertex as root (`main.tex`
L774–775). -/
noncomputable def tightPathsAllAlg (G : WeightedDigraph V) [DecidableRel G.Adj]
    (γ : ℝ) (verts : List V) : Finset (List V) :=
  Finset.univ.biUnion fun root ↦ tightPathsAlg G root γ verts

private theorem tightPathsRun_invariant (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) {P : TightPathState V → Prop}
    (hstep : ∀ st, st.stack ≠ [] → P st → P (tightPathsStep G root γ verts st)) :
    ∀ st, P st →
      P (tightPathsRun G root γ verts st) ∧ (tightPathsRun G root γ verts st).stack = [] := by
  intro st hst
  induction hpot : stackPotential verts.length γ (minEdgeCost G) st.stack
      using Nat.strong_induction_on generalizing st with
  | _ n ih =>
    rw [tightPathsRun]
    split_ifs with hempty
    · exact ⟨hst, hempty⟩
    · have hlt := stackPotential_tightPathsStep_lt G root γ verts st hempty
      rw [hpot] at hlt
      exact ih _ hlt _ (hstep st hempty hst) rfl

/-- Links are never removed from the bookkeeping tree across one step (`main.tex` L894). -/
theorem tightPathsStep_tree_prefix (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) (st : TightPathState V) :
    st.tree <+: (tightPathsStep G root γ verts st).tree := by
  classical
  cases hstack : st.stack with
  | nil =>
    simp [tightPathsStep, hstack]
  | cons head rest =>
    rcases head with ⟨pid, d⟩
    simp only [tightPathsStep, hstack]
    exact List.prefix_append st.tree _

/-- Links are never removed from the bookkeeping tree throughout execution of Algorithm 2
(`main.tex` L894). -/
theorem tightPathsRun_tree_prefix (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) (st : TightPathState V) :
    st.tree <+: (tightPathsRun G root γ verts st).tree := by
  have h := tightPathsRun_invariant G root γ verts (P := fun s ↦ st.tree <+: s.tree)
    (fun s _ hs ↦ hs.trans (tightPathsStep_tree_prefix G root γ verts s)) st (List.prefix_refl _)
  exact h.1

/-- Loop invariant for Algorithm 2 (`main.tex` §3.1). -/
def TightPathInv (G : WeightedDigraph V) (root : V) (γ : ℝ) (st : TightPathState V) : Prop :=
  IsValidTree G root st.tree ∧
  (∀ i, i < st.tree.length → nodeCost G st.tree i ≤ γ) ∧
  (∀ e ∈ st.stack, e.1 < st.tree.length) ∧
  (st.stack.map Prod.fst).Nodup ∧
  (∀ e ∈ st.stack, e.2 = nodeCost G st.tree e.1) ∧
  (∀ i (hi : i < st.tree.length), i ∉ st.stack.map Prod.fst →
    ∀ u, G.Adj st.tree[i].vertex u →
      nodeCost G st.tree i + G.cost st.tree[i].vertex u ≤ γ →
      ∃ j, ∃ hj : j < st.tree.length, st.tree[j] = ⟨u, some i⟩) ∧
  (∀ i (hi : i < st.tree.length), i ∉ st.stack.map Prod.fst →
    (∀ u, G.Adj st.tree[i].vertex u → γ < nodeCost G st.tree i + G.cost st.tree[i].vertex u) →
    (∀ u₀, G.Adj u₀ root → γ < G.cost u₀ root + nodeCost G st.tree i) →
    reconstructPath st.tree i ∈ st.results) ∧
  (∀ l ∈ st.results, ∃ v, ∃ p : G.Walk root v, p.vertices = l ∧ G.IsTightPath γ p)

omit [Fintype V] [DecidableEq V] in
private theorem tightPathInv_init (G : WeightedDigraph V) (root : V) {γ : ℝ} (hγ : 0 ≤ γ) :
    TightPathInv G root γ (tightPathsInit root) := by
  have hvalid : IsValidTree G root [⟨root, none⟩] := by
    refine ⟨⟨Nat.zero_lt_one, rfl⟩, fun i hi hpos ↦ ?_⟩
    simp only [List.length_singleton] at hi
    omega
  refine ⟨hvalid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by simp only [tightPathsInit, List.length_singleton] at hi; omega
    subst hi0
    simpa [tightPathsInit, nodeCost_zero hvalid] using hγ
  · intro e he
    simp only [tightPathsInit, List.mem_singleton] at he
    rw [he]
    simp [tightPathsInit]
  · simp [tightPathsInit]
  · intro e he
    simp only [tightPathsInit, List.mem_singleton] at he
    rw [he]
    simp [tightPathsInit, nodeCost_zero hvalid]
  · intro i hi hnot
    have hi0 : i = 0 := by simp [tightPathsInit] at hi; omega
    subst hi0
    simp [tightPathsInit] at hnot
  · intro i hi hnot
    have hi0 : i = 0 := by simp [tightPathsInit] at hi; omega
    subst hi0
    simp [tightPathsInit] at hnot
  · intro l hl
    simp [tightPathsInit] at hl

/-- **Lemma 16 (`l:pathsTinG`, `main.tex` L870–900)**: Whenever a valid state pops `(pid, d')`
(representing vertex `u = st.tree[pid].vertex`) and pushes `(nid, d)` (representing successor
`v`), then in the updated tree `st'.tree`:
1. there is a path in `G` from `root` to `v` of total cost `d`,
2. that path ends with the edge `(u, v)`,
3. `d ≤ γ`, and `st'.tree` (as well as every later tree extending it) records a parent link from
   `nid` to `pid`. -/
theorem tightPathsStep_push_spec (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) (verts : List V) {st : TightPathState V}
    (hinv : TightPathInv G root γ st) {pid : ℕ} {d' : ℝ} {rest : List (ℕ × ℝ)}
    (hstack : st.stack = (pid, d') :: rest) {nid : ℕ} {d : ℝ}
    (hpushed : (nid, d) ∈ (tightPathsStep G root γ verts st).stack ∧ nid ≥ st.tree.length) :
    let st' := tightPathsStep G root γ verts st
    ∃ hpid : pid < st.tree.length,
    ∃ hnid : nid < st'.tree.length,
    ∃ hEdge : G.Adj st.tree[pid].vertex st'.tree[nid].vertex,
    ∃ pPrev : G.Walk root st.tree[pid].vertex,
      (pPrev.cons ⟨hEdge⟩).vertices = reconstructPath st'.tree nid ∧
      G.pathCost (pPrev.cons ⟨hEdge⟩) = d ∧
      d ≤ γ ∧
      st'.tree[nid].parent = some pid ∧
      ∀ finalTree, st'.tree <+: finalTree →
        finalTree[nid]? = some ⟨st'.tree[nid].vertex, some pid⟩ := by
  classical
  rcases hinv with ⟨hvalid, hcost_le, hstack_lt, -, hstack_cost, -, -, -⟩
  have hpid : pid < st.tree.length :=
    hstack_lt (pid, d') (by rw [hstack]; exact List.mem_cons_self ..)
  have hd' : d' = nodeCost G st.tree pid :=
    hstack_cost (pid, d') (by rw [hstack]; exact List.mem_cons_self ..)
  set v := st.tree[pid].vertex
  have hv_eq : (st.tree[pid]?).elim root PathTreeNode.vertex = v := by
    rw [List.getElem?_eq_getElem hpid]
    rfl
  set extSuccs := verts.filter fun u ↦ G.Adj v u ∧ d' + G.cost v u ≤ γ
  set newNodes := extSuccs.map fun u ↦ PathTreeNode.mk u (some pid)
  set newPushes := (extSuccs.zipIdx st.tree.length).map fun p ↦ (p.2, d' + G.cost v p.1)
  have hst'_tree : (tightPathsStep G root γ verts st).tree = st.tree ++ newNodes := by
    simp only [tightPathsStep, hstack, hv_eq, extSuccs, newNodes]
  have hst'_stack : (tightPathsStep G root γ verts st).stack = newPushes.reverse ++ rest := by
    simp only [tightPathsStep, hstack, hv_eq, extSuccs, newPushes]
  have hmem_new : (nid, d) ∈ newPushes := by
    rw [hst'_stack, List.mem_append, List.mem_reverse] at hpushed
    rcases hpushed.1 with h | hrest
    · exact h
    · exfalso
      have hlt := hstack_lt (nid, d) (by rw [hstack]; exact List.mem_cons_of_mem _ hrest)
      omega
  rw [List.mem_map] at hmem_new
  obtain ⟨⟨u, idx⟩, hzip, hp_eq⟩ := hmem_new
  have hidx_eq : idx = nid := congrArg Prod.fst hp_eq
  have hd_eq : d' + G.cost v u = d := congrArg Prod.snd hp_eq
  subst idx
  have hzip_spec := List.mem_zipIdx hzip
  have hk_lt : nid - st.tree.length < extSuccs.length := by omega
  have hu_get : extSuccs[nid - st.tree.length] = u := hzip_spec.2.2.symm
  have hu_mem : u ∈ extSuccs := hu_get ▸ List.getElem_mem hk_lt
  have hu_prop : G.Adj v u ∧ d' + G.cost v u ≤ γ :=
    (List.mem_filter.mp hu_mem).2 |> of_decide_eq_true
  have hnid_lt : nid < (tightPathsStep G root γ verts st).tree.length := by
    rw [hst'_tree, List.length_append, List.length_map]
    omega
  have hnode_eq : (tightPathsStep G root γ verts st).tree[nid] = ⟨u, some pid⟩ := by
    simp only [hst'_tree]
    rw [List.getElem_append_right (by omega)]
    simp [newNodes, hu_get]
  have hvalid' : IsValidTree G root (tightPathsStep G root γ verts st).tree := by
    rw [hst'_tree]
    refine ⟨?_, ?_⟩
    · obtain ⟨h0, hroot⟩ := hvalid.1
      refine ⟨by simp; omega, ?_⟩
      rw [List.getElem_append_left h0, hroot]
    · intro i hi hpos
      by_cases hilt : i < st.tree.length
      · obtain ⟨p', hp', hpar', hadj'⟩ := hvalid.2 i hilt hpos
        refine ⟨p', hp', ?_, ?_⟩
        · rw [List.getElem_append_left hilt]; exact hpar'
        · rw [List.getElem_append_left (hp'.trans hilt), List.getElem_append_left hilt]
          exact hadj'
      · have hk' : i - st.tree.length < extSuccs.length := by
          rw [List.length_append, List.length_map] at hi
          omega
        have hi_eq : (st.tree ++ newNodes)[i] = ⟨extSuccs[i - st.tree.length], some pid⟩ := by
          rw [List.getElem_append_right (by omega)]
          simp [newNodes]
        have hmem_i : extSuccs[i - st.tree.length] ∈ extSuccs := List.getElem_mem hk'
        have hadj_i : G.Adj v extSuccs[i - st.tree.length] :=
          ((List.mem_filter.mp hmem_i).2 |> of_decide_eq_true).1
        refine ⟨pid, by omega, ?_, ?_⟩
        · rw [hi_eq]
        · rw [List.getElem_append_left hpid, hi_eq]
          exact hadj_i
  obtain ⟨pPrev, hpPrev_v, hpPrev_c⟩ := exists_walk_of_validTree hvalid pid hpid
  have hEdge : G.Adj st.tree[pid].vertex (tightPathsStep G root γ verts st).tree[nid].vertex := by
    rw [hnode_eq]
    exact hu_prop.1
  refine ⟨hpid, hnid_lt, hEdge, pPrev, ?_, ?_, by linarith [hu_prop.2], by rw [hnode_eq], ?_⟩
  · have hpar_nid : (tightPathsStep G root γ verts st).tree[nid].parent = some pid := by
      rw [hnode_eq]
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, hpPrev_v,
      reconstructPath_of_parent hvalid' hnid_lt (by omega) hpar_nid]
    congr 1
    rw [hst'_tree]
    exact (reconstructPath_append hvalid hpid).symm
  · rw [WeightedDigraph.pathCost_cons, hpPrev_c, ← hd', hnode_eq, hd_eq]
  · intro finalTree hpref
    obtain ⟨suffix, rfl⟩ := hpref
    rw [List.getElem?_append_left hnid_lt, List.getElem?_eq_getElem hnid_lt, hnode_eq]

private theorem tightPathInv_step (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) (γ : ℝ) {verts : List V} (hverts : ∀ u : V, u ∈ verts)
    (st : TightPathState V) (hne : st.stack ≠ []) (hinv : TightPathInv G root γ st) :
    TightPathInv G root γ (tightPathsStep G root γ verts st) := by
  classical
  cases hstack : st.stack with
  | nil => exact absurd hstack hne
  | cons head rest =>
    rcases head with ⟨pid, d⟩
    rcases hinv with
      ⟨hvalid, hcost_le, hstack_lt, hstack_nodup, hstack_cost, hdone_exp, hdone_res, hres_sound⟩
    have hpid : pid < st.tree.length :=
      hstack_lt (pid, d) (by rw [hstack]; exact List.mem_cons_self ..)
    have hd : d = nodeCost G st.tree pid :=
      hstack_cost (pid, d) (by rw [hstack]; exact List.mem_cons_self ..)
    have hpid_not_rest : pid ∉ rest.map Prod.fst := by
      rw [hstack, List.map_cons, List.nodup_cons] at hstack_nodup
      exact hstack_nodup.1
    have hrest_nodup : (rest.map Prod.fst).Nodup := by
      rw [hstack, List.map_cons, List.nodup_cons] at hstack_nodup
      exact hstack_nodup.2
    set v := st.tree[pid].vertex
    have hv_eq : (st.tree[pid]?).elim root PathTreeNode.vertex = v := by
      rw [List.getElem?_eq_getElem hpid]
      rfl
    set extSuccs := verts.filter fun u ↦ G.Adj v u ∧ d + G.cost v u ≤ γ
    set newNodes := extSuccs.map fun u ↦ PathTreeNode.mk u (some pid)
    set newPushes := (extSuccs.zipIdx st.tree.length).map fun p ↦ (p.2, d + G.cost v p.1)
    set st' := tightPathsStep G root γ verts st
    have hst'_tree : st'.tree = st.tree ++ newNodes := by
      simp only [st', tightPathsStep, hstack, hv_eq, extSuccs, newNodes]
    have hst'_stack : st'.stack = newPushes.reverse ++ rest := by
      simp only [st', tightPathsStep, hstack, hv_eq, extSuccs, newPushes]
    have hst'_res : st'.results =
        if extSuccs.isEmpty ∧ (γ : WithTop ℝ) < G.minPredCost root + (d : WithTop ℝ) then
          insert (reconstructPath st.tree pid) st.results
        else st.results := by
      simp only [st', tightPathsStep, hstack, hv_eq, extSuccs]
    have hlen_tree : st'.tree.length = st.tree.length + extSuccs.length := by
      rw [hst'_tree, List.length_append, List.length_map]
    have hget_new : ∀ i (hi : i < st'.tree.length), st.tree.length ≤ i →
        ∃ hk : i - st.tree.length < extSuccs.length,
          st'.tree[i] = ⟨extSuccs[i - st.tree.length], some pid⟩ ∧
          G.Adj v extSuccs[i - st.tree.length] ∧
          d + G.cost v extSuccs[i - st.tree.length] ≤ γ := by
      intro i hi hge
      have hk : i - st.tree.length < extSuccs.length := by omega
      have hmem : extSuccs[i - st.tree.length] ∈ extSuccs := List.getElem_mem hk
      have hprop : G.Adj v extSuccs[i - st.tree.length] ∧
          d + G.cost v extSuccs[i - st.tree.length] ≤ γ :=
        (List.mem_filter.mp hmem).2 |> of_decide_eq_true
      refine ⟨hk, ?_, hprop.1, hprop.2⟩
      simp only [hst'_tree]
      rw [List.getElem_append_right hge]
      simp [newNodes]
    -- 1. Valid tree
    have hvalid' : IsValidTree G root st'.tree := by
      refine ⟨?_, ?_⟩
      · obtain ⟨h0, hroot⟩ := hvalid.1
        refine ⟨by omega, ?_⟩
        simp only [hst'_tree]
        rw [List.getElem_append_left h0, hroot]
      · intro i hi hpos
        by_cases hilt : i < st.tree.length
        · obtain ⟨p', hp', hpar', hadj'⟩ := hvalid.2 i hilt hpos
          refine ⟨p', hp', ?_, ?_⟩
          · simp only [hst'_tree]; rw [List.getElem_append_left hilt]; exact hpar'
          · simp only [hst'_tree]
            rw [List.getElem_append_left (hp'.trans hilt), List.getElem_append_left hilt]
            exact hadj'
        · obtain ⟨hk, hnode, hadj, _⟩ := hget_new i hi (by omega)
          refine ⟨pid, by omega, by rw [hnode], ?_⟩
          have hp_eq : st'.tree[pid].vertex = v := by
            simp only [hst'_tree]; rw [List.getElem_append_left hpid]
          rw [hp_eq, hnode]
          exact hadj
    -- Helper: cost of every node in `st'.tree`
    have hcost_new : ∀ i (hi : i < st'.tree.length), st.tree.length ≤ i →
        nodeCost G st'.tree i = d + G.cost v st'.tree[i].vertex := by
      intro i hi hge
      obtain ⟨_, hnode, _, _⟩ := hget_new i hi hge
      have hpar : st'.tree[i].parent = some pid := by rw [hnode]
      rw [nodeCost_of_parent hvalid' hi (by omega) hpar]
      have hpc : nodeCost G st'.tree pid = d := by
        rw [hst'_tree, nodeCost_append hvalid hpid, hd]
      have hpv : st'.tree[pid].vertex = v := by
        simp only [hst'_tree]; rw [List.getElem_append_left hpid]
      rw [hpc, hpv]
    -- 2. Cost bounded by `γ`
    have hcost_le' : ∀ i, i < st'.tree.length → nodeCost G st'.tree i ≤ γ := by
      intro i hi
      by_cases hilt : i < st.tree.length
      · rw [hst'_tree, nodeCost_append hvalid hilt]
        exact hcost_le i hilt
      · obtain ⟨_, hnode, _, hle⟩ := hget_new i hi (by omega)
        rw [hcost_new i hi (by omega), hnode]
        exact hle
    -- Helper: indices of `newPushes` are `st.tree.length .. st.tree.length + extSuccs.length - 1`
    have hnewPushes_fst : newPushes.map Prod.fst = List.range' st.tree.length extSuccs.length := by
      have h1 : newPushes.map Prod.fst = (extSuccs.zipIdx st.tree.length).map Prod.snd := by
        simp [newPushes, Function.comp_def]
      rw [h1]
      exact map_snd_zipIdx extSuccs st.tree.length
    -- 3. Stack indices `< st'.tree.length`
    have hstack_lt' : ∀ e ∈ st'.stack, e.1 < st'.tree.length := by
      intro e he
      rw [hst'_stack, List.mem_append, List.mem_reverse] at he
      rcases he with hnew | hrest
      · have hmem : e.1 ∈ newPushes.map Prod.fst := List.mem_map_of_mem hnew
        rw [hnewPushes_fst, List.mem_range'] at hmem
        omega
      · have hlt := hstack_lt e (by rw [hstack]; exact List.mem_cons_of_mem _ hrest)
        omega
    -- 4. Stack node indices `Nodup`
    have hstack_nodup' : (st'.stack.map Prod.fst).Nodup := by
      rw [hst'_stack, List.map_append, List.map_reverse, hnewPushes_fst, List.nodup_append]
      refine ⟨List.nodup_reverse.mpr (List.nodup_range' ..), hrest_nodup, fun a ha b hb hab ↦ ?_⟩
      subst hab
      rw [List.mem_reverse, List.mem_range'] at ha
      rw [List.mem_map] at hb
      obtain ⟨e, he, rfl⟩ := hb
      have hlt := hstack_lt e (by rw [hstack]; exact List.mem_cons_of_mem _ he)
      omega
    -- 5. Stack costs equal `nodeCost`
    have hstack_cost' : ∀ e ∈ st'.stack, e.2 = nodeCost G st'.tree e.1 := by
      intro e he
      rw [hst'_stack, List.mem_append, List.mem_reverse] at he
      rcases he with hnew | hrest
      · rw [List.mem_map] at hnew
        obtain ⟨⟨u, idx⟩, hzip, rfl⟩ := hnew
        have hzip_spec := List.mem_zipIdx hzip
        have hge : st.tree.length ≤ idx := hzip_spec.1
        have hlt_idx : idx < st'.tree.length := by omega
        have hnode : st'.tree[idx] = ⟨u, some pid⟩ := by
          obtain ⟨_, hn, _, _⟩ := hget_new idx hlt_idx hge
          rw [hn, ← hzip_spec.2.2]
        rw [hcost_new idx hlt_idx hge, hnode]
      · have hlt := hstack_lt e (by rw [hstack]; exact List.mem_cons_of_mem _ hrest)
        rw [hst'_tree, nodeCost_append hvalid hlt]
        exact hstack_cost e (by rw [hstack]; exact List.mem_cons_of_mem _ hrest)
    -- Helper: any `i < st'.tree.length` not in `st'.stack.map Prod.fst` is `< st.tree.length`
    have hnot_stack_lt : ∀ i, i < st'.tree.length → i ∉ st'.stack.map Prod.fst →
        i < st.tree.length := by
      intro i hi hnot
      by_contra hge
      apply hnot
      rw [hst'_stack, List.map_append, List.mem_append, List.map_reverse, List.mem_reverse,
        hnewPushes_fst, List.mem_range']
      left
      exact ⟨i - st.tree.length, by omega, by omega⟩
    -- 6. Expansion completeness for popped nodes
    have hdone_exp' : ∀ i (hi : i < st'.tree.length), i ∉ st'.stack.map Prod.fst →
        ∀ u, G.Adj st'.tree[i].vertex u →
          nodeCost G st'.tree i + G.cost st'.tree[i].vertex u ≤ γ →
          ∃ j, ∃ hj : j < st'.tree.length, st'.tree[j] = ⟨u, some i⟩ := by
      intro i hi hnot u hadj hle
      have hilt : i < st.tree.length := hnot_stack_lt i hi hnot
      have hiv : st'.tree[i].vertex = st.tree[i].vertex := by
        simp only [hst'_tree]; rw [List.getElem_append_left hilt]
      have hic : nodeCost G st'.tree i = nodeCost G st.tree i := by
        rw [hst'_tree, nodeCost_append hvalid hilt]
      rw [hiv] at hadj hle
      rw [hic] at hle
      by_cases hipid : i = pid
      · subst hipid
        rw [← hd] at hle
        have hu_mem : u ∈ extSuccs :=
          List.mem_filter.mpr ⟨hverts u, decide_eq_true ⟨hadj, hle⟩⟩
        obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hu_mem
        refine ⟨st.tree.length + k, by omega, ?_⟩
        simp only [hst'_tree]
        rw [List.getElem_append_right (by omega)]
        simp [newNodes, hku]
      · have hnot_old : i ∉ st.stack.map Prod.fst := by
          rw [hstack, List.map_cons, List.mem_cons]
          rintro (rfl | hrest)
          · exact hipid rfl
          · apply hnot
            rw [hst'_stack, List.map_append, List.mem_append]
            exact Or.inr hrest
        obtain ⟨j, hj, hnode_j⟩ := hdone_exp i hilt hnot_old u hadj hle
        refine ⟨j, by omega, ?_⟩
        simp only [hst'_tree]
        rw [List.getElem_append_left hj, hnode_j]
    -- 7. Result completeness for popped nodes
    have hdone_res' : ∀ i (hi : i < st'.tree.length), i ∉ st'.stack.map Prod.fst →
        (∀ u, G.Adj st'.tree[i].vertex u →
          γ < nodeCost G st'.tree i + G.cost st'.tree[i].vertex u) →
        (∀ u₀, G.Adj u₀ root → γ < G.cost u₀ root + nodeCost G st'.tree i) →
        reconstructPath st'.tree i ∈ st'.results := by
      intro i hi hnot hright hleft
      have hilt : i < st.tree.length := hnot_stack_lt i hi hnot
      have hiv : st'.tree[i].vertex = st.tree[i].vertex := by
        simp only [hst'_tree]; rw [List.getElem_append_left hilt]
      have hic : nodeCost G st'.tree i = nodeCost G st.tree i := by
        rw [hst'_tree, nodeCost_append hvalid hilt]
      have hir : reconstructPath st'.tree i = reconstructPath st.tree i := by
        rw [hst'_tree, reconstructPath_append hvalid hilt]
      rw [hir]
      rw [hiv, hic] at hright
      rw [hic] at hleft
      by_cases hipid : i = pid
      · subst hipid
        rw [← hd] at hright hleft
        have hempty : extSuccs.isEmpty = true := by
          rw [List.isEmpty_iff]
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro u hu
          have hprop : G.Adj v u ∧ d + G.cost v u ≤ γ :=
            (List.mem_filter.mp hu).2 |> of_decide_eq_true
          linarith [hright u hprop.1]
        have hd0 : (γ : WithTop ℝ) < G.minPredCost root + (d : WithTop ℝ) :=
          (G.lt_minPredCost_add_iff root d γ).mpr hleft
        rw [hst'_res]
        split_ifs with hcond
        · exact Finset.mem_insert_self ..
        · exact absurd ⟨hempty, hd0⟩ hcond
      · have hnot_old : i ∉ st.stack.map Prod.fst := by
          rw [hstack, List.map_cons, List.mem_cons]
          rintro (rfl | hrest)
          · exact hipid rfl
          · apply hnot
            rw [hst'_stack, List.map_append, List.mem_append]
            exact Or.inr hrest
        have hmem_old : reconstructPath st.tree i ∈ st.results :=
          hdone_res i hilt hnot_old hright hleft
        rw [hst'_res]
        split_ifs
        · exact Finset.mem_insert_of_mem hmem_old
        · exact hmem_old
    -- 8. Result soundness
    have hres_sound' : ∀ l ∈ st'.results,
        ∃ w, ∃ p : G.Walk root w, p.vertices = l ∧ G.IsTightPath γ p := by
      intro l hl
      rw [hst'_res] at hl
      split_ifs at hl with hcond
      · rw [Finset.mem_insert] at hl
        rcases hl with rfl | hold
        · obtain ⟨p, hpv, hpc⟩ := exists_walk_of_validTree hvalid pid hpid
          refine ⟨v, p, hpv, (G.isTightPath_iff γ p).mpr ⟨?_, ?_, ?_⟩⟩
          · rw [hpc]; exact hcost_le pid hpid
          · rw [hpc, ← hd]
            exact (G.lt_minPredCost_add_iff root d γ).mp hcond.2
          · intro u hadj
            rw [hpc, ← hd]
            by_contra hle
            push Not at hle
            have hu_mem : u ∈ extSuccs :=
              List.mem_filter.mpr ⟨hverts u, decide_eq_true ⟨hadj, hle⟩⟩
            have hnil : extSuccs = [] := List.isEmpty_iff.mp hcond.1
            rw [hnil] at hu_mem
            exact List.not_mem_nil hu_mem
        · exact hres_sound l hold
      · exact hres_sound l hl
    exact ⟨hvalid', hcost_le', hstack_lt', hstack_nodup', hstack_cost',
      hdone_exp', hdone_res', hres_sound'⟩

private theorem tightPathsFinalState_invariant (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) {γ : ℝ} (hγ : 0 ≤ γ) {verts : List V} (hverts : ∀ u : V, u ∈ verts) :
    TightPathInv G root γ (tightPathsFinalState G root γ verts) ∧
      (tightPathsFinalState G root γ verts).stack = [] :=
  tightPathsRun_invariant G root γ verts (tightPathInv_step G root γ hverts)
    (tightPathsInit root) (tightPathInv_init G root hγ)

/-- **Lemma 17 (`l:pathsGinT`, `main.tex` L902–927)**: In the final tree `T` of Algorithm 2,
every path in `G` starting at `root` of total cost at most `γ` ending at `v` has its reversal
appearing as the upward sequence of parent pointers in `T` from some tree node representing `v`
to the root. -/
theorem tightPathsAlg_tree_complete (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) {γ : ℝ} (hγ : 0 ≤ γ) {verts : List V} (hverts : ∀ u : V, u ∈ verts)
    {v : V} (p : G.Walk root v) (hcost : G.pathCost p ≤ γ) :
    let T := (tightPathsFinalState G root γ verts).tree
    ∃ nid, ∃ hnid : nid < T.length,
      T[nid].vertex = v ∧ reconstructRev T nid = p.vertices.reverse := by
  obtain ⟨⟨hvalid, -, -, -, -, hdone_exp, -, -⟩, hempty⟩ :=
    tightPathsFinalState_invariant G root hγ hverts
  set T := (tightPathsFinalState G root γ verts).tree
  induction p with
  | nil =>
    obtain ⟨h0, hroot⟩ := hvalid.1
    refine ⟨0, h0, by rw [hroot], ?_⟩
    simp [reconstructRev_zero hvalid]
  | @cons u w p e ih =>
    change G.Walk root u at p
    change G.toDigraph.AdjHom u w at e
    have hp_le : G.pathCost p ≤ γ := by
      rw [WeightedDigraph.pathCost_cons] at hcost
      linarith [G.cost_pos e.down]
    obtain ⟨pid, hpid, hpv, hrev⟩ := ih hp_le
    obtain ⟨p', hp'v, hp'c⟩ := exists_walk_of_validTree hvalid pid hpid
    have hverts_eq : p'.vertices = p.vertices := by
      rw [hp'v, reconstructPath, hrev, List.reverse_reverse]
    have hp'_eq : p' = hpv.symm ▸ p := by
      have hp_cast : (hpv.symm ▸ p : G.Walk root T[pid].vertex).vertices = p.vertices := by
        cases hpv; rfl
      exact ArrowWalk.vertices_injective (hverts_eq.trans hp_cast.symm)
    have hnc : nodeCost G T pid = G.pathCost p := by
      rw [← hp'c, hp'_eq]
      cases hpv; rfl
    have hstep_le : nodeCost G T pid + G.cost T[pid].vertex w ≤ γ := by
      rw [hnc, hpv]
      simpa [WeightedDigraph.pathCost_cons] using hcost
    have hnot : pid ∉ (tightPathsFinalState G root γ verts).stack.map Prod.fst := by
      rw [hempty]; simp
    have hadj : G.Adj T[pid].vertex w := hpv.symm ▸ e.down
    obtain ⟨nid, hnid, hnode⟩ := hdone_exp pid hpid hnot w hadj hstep_le
    have hpid_lt_nid : pid < nid := by
      rcases Nat.eq_zero_or_pos nid with rfl | hpos
      · obtain ⟨_, h0⟩ := hvalid.1
        rw [h0] at hnode
        cases hnode
      · obtain ⟨p0, hp0, hpar0, _⟩ := hvalid.2 nid hnid hpos
        rw [hnode] at hpar0
        have hp0_eq : p0 = pid := Option.some.inj hpar0.symm
        omega
    refine ⟨nid, hnid, by rw [hnode], ?_⟩
    have hpar_nid : T[nid].parent = some pid := by rw [hnode]
    rw [reconstructRev_of_parent hvalid hnid hpid_lt_nid hpar_nid, hnode, hrev,
      ArrowWalk.vertices_cons, List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append]

/-- **Theorem 18 (`main.tex` L929–958)**: At the end of Algorithm 2, the output set `R` contains
exactly the tight paths in `G` for threshold `γ ≥ 0` that start at `root`. -/
theorem tightPathsAlg_correct (G : WeightedDigraph V) [DecidableRel G.Adj]
    (root : V) {γ : ℝ} (hγ : 0 ≤ γ) {verts : List V} (hverts : ∀ u : V, u ∈ verts)
    (l : List V) :
    l ∈ tightPathsAlg G root γ verts ↔
      ∃ v, ∃ p : G.Walk root v, p.vertices = l ∧ G.IsTightPath γ p := by
  obtain ⟨⟨hvalid, -, -, -, -, -, hdone_res, hres_sound⟩, hempty⟩ :=
    tightPathsFinalState_invariant G root hγ hverts
  constructor
  · exact hres_sound l
  · rintro ⟨v, p, rfl, htight⟩
    obtain ⟨hcost, hleft, hright⟩ := (G.isTightPath_iff γ p).mp htight
    obtain ⟨nid, hnid, hv_eq, hrev⟩ := tightPathsAlg_tree_complete G root hγ hverts p hcost
    set T := (tightPathsFinalState G root γ verts).tree
    obtain ⟨p', hp'v, hp'c⟩ := exists_walk_of_validTree hvalid nid hnid
    have hrec : reconstructPath T nid = p.vertices := by
      rw [reconstructPath, hrev, List.reverse_reverse]
    have hp'_eq : p' = hv_eq.symm ▸ p := by
      have hp_cast : (hv_eq.symm ▸ p : G.Walk root T[nid].vertex).vertices = p.vertices := by
        cases hv_eq; rfl
      exact ArrowWalk.vertices_injective (hp'v.trans (hrec.trans hp_cast.symm))
    have hnc : nodeCost G T nid = G.pathCost p := by
      rw [← hp'c, hp'_eq]
      cases hv_eq; rfl
    have hnot : nid ∉ (tightPathsFinalState G root γ verts).stack.map Prod.fst := by
      rw [hempty]; simp
    rw [← hrec]
    apply hdone_res nid hnid hnot
    · intro u hadj
      rw [hnc, hv_eq]
      exact hright u (hv_eq ▸ hadj)
    · intro u₀ hadj
      rw [hnc]
      exact hleft u₀ hadj

/-- Running Algorithm 2 over all root vertices yields the exact set of all tight paths in `G` for
threshold `γ ≥ 0` (`main.tex` L774–775, L929–932). -/
theorem tightPathsAllAlg_correct (G : WeightedDigraph V) [DecidableRel G.Adj]
    {γ : ℝ} (hγ : 0 ≤ γ) {verts : List V} (hverts : ∀ u : V, u ∈ verts) (l : List V) :
    l ∈ tightPathsAllAlg G γ verts ↔
      ∃ u v, ∃ p : G.Walk u v, p.vertices = l ∧ G.IsTightPath γ p := by
  simp only [tightPathsAllAlg, Finset.mem_biUnion, Finset.mem_univ, true_and,
    tightPathsAlg_correct G _ hγ hverts]

end TightPathsAlgorithm

end Papers.arxiv_2506_09966
