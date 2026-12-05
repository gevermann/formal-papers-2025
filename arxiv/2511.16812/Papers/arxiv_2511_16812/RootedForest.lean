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

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Linear-Time Rooted Forest Decomposition

Constructs a canonical rooted forest decomposition (`RootedForest F`) for any acyclic graph
`F : SimpleGraph (Fin n)` given its adjacency lists, rooting each tree component at its leftmost
(minimum-index) bar in `O(n + |E(F)|)` time in `TimeM ℕ`.

Provides:
- `RootedForest`: parent pointers, child lists, post-order traversal (`idxOf c < idxOf p`),
  minimum-vertex root property (`rootOf v ≤ v`), and subtree partition lemmas (`subtreeVerts`,
  `subtreeVerts_disjoint_children`, `biUnion_roots_subtreeVerts`).
- `buildRootedForest`: explicit DFS forest builder in `TimeM ℕ` with exact `O(n + ∑ deg)` time
  bound and full correctness proof for every acyclic graph `F`.

Reused by both `ForestDL` (Theorem 1) and `ForestPlusDL` (Theorem 2).
-/

public section

open Cslib.Algorithms.Lean
open SimpleGraph

namespace Papers.arxiv_2511_16812

/-! ### 1. Rooted Forest Structure and Subtree Partition Lemmas -/

/-- A rooted forest representation of an acyclic simple graph `F` on `Fin n`, with every connected
component rooted at its leftmost (minimum-index) vertex and a post-order traversal list. -/
structure RootedForest {n : ℕ} (F : SimpleGraph (Fin n)) where
  /-- Parent of each vertex (`none` iff the vertex is a component root). -/
  parent : Fin n → Option (Fin n)
  /-- Duplicate-free list of children of each vertex. -/
  children : Fin n → List (Fin n)
  /-- Post-order listing of all vertices: every child appears strictly before its parent. -/
  postOrder : List (Fin n)
  /-- `postOrder` has no duplicates. -/
  postOrder_nodup : postOrder.Nodup
  /-- Every vertex appears in `postOrder`. -/
  mem_postOrder : ∀ v : Fin n, v ∈ postOrder
  /-- `children v` has no duplicates. -/
  children_nodup : ∀ v : Fin n, (children v).Nodup
  /-- `c ∈ children u` iff `parent c = some u`. -/
  mem_children_iff : ∀ u c : Fin n, c ∈ children u ↔ parent c = some u
  /-- Every parent-child pair is an edge of `F`. -/
  adj_of_parent : ∀ {c p : Fin n}, parent c = some p → F.Adj p c
  /-- Every edge of `F` is oriented as a parent-child pair. -/
  parent_of_adj : ∀ {u v : Fin n}, F.Adj u v → parent v = some u ∨ parent u = some v
  /-- Post-order property: every child precedes its parent in `postOrder`. -/
  idx_lt_of_parent : ∀ {c p : Fin n}, parent c = some p →
    postOrder.idxOf c < postOrder.idxOf p
  /-- Component-minimum root property: for every `v`, there is a root `r ≤ v` connected to `v` in
  `F` (equivalently, each component's root is its minimum vertex). -/
  root_le_of_reachable : ∀ {r v : Fin n}, parent r = none → F.Reachable r v → r ≤ v

namespace RootedForest

variable {n : ℕ} {F : SimpleGraph (Fin n)} (rf : RootedForest F)

/-- Set of root vertices (those with `parent = none`). -/
def roots : Finset (Fin n) :=
  Finset.univ.filter fun v => rf.parent v = none

lemma mem_roots {v : Fin n} : v ∈ rf.roots ↔ rf.parent v = none := by
  simp [roots]

/-- Vertices in the rooted subtree `T_v` below `v` (including `v`). -/
def subtreeVerts (rf : RootedForest F) (v : Fin n) : Finset (Fin n) :=
  insert v ((rf.children v).attach.toFinset.biUnion fun ⟨c, hc⟩ =>
    have : rf.postOrder.idxOf c < rf.postOrder.idxOf v :=
      rf.idx_lt_of_parent ((rf.mem_children_iff v c).1 hc)
    subtreeVerts rf c)
termination_by rf.postOrder.idxOf v

lemma subtreeVerts_eq (v : Fin n) :
    rf.subtreeVerts v =
      insert v ((rf.children v).toFinset.biUnion fun c => rf.subtreeVerts c) := by
  rw [subtreeVerts]
  congr 1
  ext x
  simp

lemma self_mem_subtreeVerts (v : Fin n) : v ∈ rf.subtreeVerts v := by
  rw [rf.subtreeVerts_eq]
  exact Finset.mem_insert_self _ _

lemma subtreeVerts_subset_of_parent {c p : Fin n} (h : rf.parent c = some p) :
    rf.subtreeVerts c ⊆ rf.subtreeVerts p := by
  intro x hx
  rw [rf.subtreeVerts_eq p]
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, ?_, hx⟩)
  exact List.mem_toFinset.2 ((rf.mem_children_iff p c).2 h)

lemma idx_le_of_mem_subtreeVerts {v x : Fin n} (hx : x ∈ rf.subtreeVerts v) :
    rf.postOrder.idxOf x ≤ rf.postOrder.idxOf v := by
  generalize hk : rf.postOrder.idxOf v = k
  induction k using Nat.strong_induction_on generalizing v x with
  | ind k ih =>
    rw [rf.subtreeVerts_eq] at hx
    rcases Finset.mem_insert.1 hx with rfl | hmem
    · exact hk.le
    · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hmem
      have hcp : rf.parent c = some v := (rf.mem_children_iff v c).1 (List.mem_toFinset.1 hc)
      have hlt : rf.postOrder.idxOf c < k := hk ▸ rf.idx_lt_of_parent hcp
      exact (ih (rf.postOrder.idxOf c) hlt hxc rfl).trans (Nat.le_of_lt hlt)

lemma mem_subtreeVerts_iff_eq_or_child {v x : Fin n} :
    x ∈ rf.subtreeVerts v ↔ x = v ∨ ∃ c ∈ rf.children v, x ∈ rf.subtreeVerts c := by
  rw [rf.subtreeVerts_eq]
  simp only [Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset]

lemma self_not_mem_child_subtreeVerts {v c : Fin n} (hc : c ∈ rf.children v) :
    v ∉ rf.subtreeVerts c := by
  intro hv
  have hle := rf.idx_le_of_mem_subtreeVerts hv
  have hlt := rf.idx_lt_of_parent ((rf.mem_children_iff v c).1 hc)
  omega

lemma parent_mem_subtreeVerts_of_mem_ne {v x p : Fin n}
    (hx : x ∈ rf.subtreeVerts v) (hne : x ≠ v) (hp : rf.parent x = some p) :
    p ∈ rf.subtreeVerts v := by
  generalize hk : rf.postOrder.idxOf v = k
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hx with rfl | ⟨c, hc, hxc⟩
    · exact (hne rfl).elim
    · by_cases hxc_eq : x = c
      · subst hxc_eq
        have hpc : rf.parent x = some v := (rf.mem_children_iff v x).1 hc
        rw [hpc] at hp
        have : p = v := Option.some.inj hp.symm
        subst this
        exact rf.self_mem_subtreeVerts p
      · have hcp : rf.parent c = some v := (rf.mem_children_iff v c).1 hc
        have hlt : rf.postOrder.idxOf c < k := hk ▸ rf.idx_lt_of_parent hcp
        exact rf.subtreeVerts_subset_of_parent hcp (ih (rf.postOrder.idxOf c) hlt hxc hxc_eq rfl)

/-- Every vertex in `T_v` is reachable from `v` in `F`. -/
lemma reachable_of_mem_subtreeVerts {v x : Fin n} (hx : x ∈ rf.subtreeVerts v) :
    F.Reachable v x := by
  generalize hk : rf.postOrder.idxOf v = k
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hx with rfl | ⟨c, hc, hxc⟩
    · exact SimpleGraph.Reachable.refl x
    · have hcp : rf.parent c = some v := (rf.mem_children_iff v c).1 hc
      have hlt : rf.postOrder.idxOf c < k := hk ▸ rf.idx_lt_of_parent hcp
      exact (SimpleGraph.Adj.reachable (rf.adj_of_parent hcp)).trans
        (ih (rf.postOrder.idxOf c) hlt hxc rfl)

lemma subtreeVerts_subset_of_mem {v u : Fin n} (hu : u ∈ rf.subtreeVerts v) :
    rf.subtreeVerts u ⊆ rf.subtreeVerts v := by
  generalize hk : rf.postOrder.idxOf v = k
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hu with rfl | ⟨c, hc, huc⟩
    · exact Finset.Subset.refl _
    · have hcp : rf.parent c = some v := (rf.mem_children_iff v c).1 hc
      have hlt : rf.postOrder.idxOf c < k := hk ▸ rf.idx_lt_of_parent hcp
      exact (ih (rf.postOrder.idxOf c) hlt huc rfl).trans (rf.subtreeVerts_subset_of_parent hcp)

/-- If `x ∈ T_u` and `x ∈ T_v`, then either `u ∈ T_v` or `v ∈ T_u`. -/
lemma mem_subtreeVerts_comparable {u v x : Fin n}
    (hu : x ∈ rf.subtreeVerts u) (hv : x ∈ rf.subtreeVerts v) :
    u ∈ rf.subtreeVerts v ∨ v ∈ rf.subtreeVerts u := by
  generalize hk : n - rf.postOrder.idxOf x = k
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hxu : x = u
    · subst hxu; exact Or.inl hv
    · by_cases hxv : x = v
      · subst hxv; exact Or.inr hu
      · cases hp : rf.parent x with
        | none =>
          rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hu with rfl | ⟨c, hc, hxc⟩
          · exact (hxu rfl).elim
          · -- A root cannot be a strict descendant of any vertex.
            exfalso
            have hpar : ∀ {w y : Fin n}, y ∈ rf.subtreeVerts w → y ≠ w → rf.parent y ≠ none := by
              intro w y hy hne
              generalize hm : rf.postOrder.idxOf w = m
              induction m using Nat.strong_induction_on generalizing w with
              | ind m ihm =>
                rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hy with rfl | ⟨c', hc', hyc'⟩
                · exact (hne rfl).elim
                · by_cases hyc : y = c'
                  · subst hyc; rw [(rf.mem_children_iff w y).1 hc']; simp
                  · have hlt' : rf.postOrder.idxOf c' < m :=
                      hm ▸ rf.idx_lt_of_parent ((rf.mem_children_iff w c').1 hc')
                    exact ihm _ hlt' hyc' hyc rfl
            exact hpar hu hxu hp
        | some p =>
          have hpu := rf.parent_mem_subtreeVerts_of_mem_ne hu hxu hp
          have hpv := rf.parent_mem_subtreeVerts_of_mem_ne hv hxv hp
          have hidx_lt : rf.postOrder.idxOf x < rf.postOrder.idxOf p := rf.idx_lt_of_parent hp
          have hp_lt_len : rf.postOrder.idxOf p < n := by
            have hlen : rf.postOrder.length = n := by
              rw [← List.toFinset_card_of_nodup rf.postOrder_nodup]
              have htop : rf.postOrder.toFinset = Finset.univ := by
                ext z; simp [rf.mem_postOrder]
              rw [htop, Finset.card_univ, Fintype.card_fin]
            exact lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (rf.mem_postOrder p)) hlen
          exact ih (n - rf.postOrder.idxOf p) (by omega) hpu hpv rfl

/-- Distinct children of `v` have pairwise disjoint subtrees. -/
lemma disjoint_subtreeVerts_children {v c₁ c₂ : Fin n}
    (hc₁ : c₁ ∈ rf.children v) (hc₂ : c₂ ∈ rf.children v) (hne : c₁ ≠ c₂) :
    Disjoint (rf.subtreeVerts c₁) (rf.subtreeVerts c₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have hp₁ : rf.parent c₁ = some v := (rf.mem_children_iff v c₁).1 hc₁
  have hp₂ : rf.parent c₂ = some v := (rf.mem_children_iff v c₂).1 hc₂
  rcases rf.mem_subtreeVerts_comparable hx₁ hx₂ with h12 | h21
  · have hv₂ := rf.parent_mem_subtreeVerts_of_mem_ne h12 hne hp₁
    exact rf.self_not_mem_child_subtreeVerts hc₂ hv₂
  · have hv₁ := rf.parent_mem_subtreeVerts_of_mem_ne h21 hne.symm hp₂
    exact rf.self_not_mem_child_subtreeVerts hc₁ hv₁

/-- Distinct roots have pairwise disjoint subtrees. -/
lemma disjoint_subtreeVerts_roots {r₁ r₂ : Fin n}
    (hr₁ : r₁ ∈ rf.roots) (hr₂ : r₂ ∈ rf.roots) (hne : r₁ ≠ r₂) :
    Disjoint (rf.subtreeVerts r₁) (rf.subtreeVerts r₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have hp₁ : rf.parent r₁ = none := rf.mem_roots.1 hr₁
  have hp₂ : rf.parent r₂ = none := rf.mem_roots.1 hr₂
  have hpar : ∀ {w y : Fin n}, y ∈ rf.subtreeVerts w → y ≠ w → rf.parent y ≠ none := by
    intro w y hy hne'
    generalize hm : rf.postOrder.idxOf w = m
    induction m using Nat.strong_induction_on generalizing w with
    | ind m ihm =>
      rcases rf.mem_subtreeVerts_iff_eq_or_child.1 hy with rfl | ⟨c', hc', hyc'⟩
      · exact (hne' rfl).elim
      · by_cases hyc : y = c'
        · subst hyc; rw [(rf.mem_children_iff w y).1 hc']; simp
        · have hlt' : rf.postOrder.idxOf c' < m :=
            hm ▸ rf.idx_lt_of_parent ((rf.mem_children_iff w c').1 hc')
          exact ihm _ hlt' hyc' hyc rfl
  rcases rf.mem_subtreeVerts_comparable hx₁ hx₂ with h12 | h21
  · exact hpar h12 hne hp₁
  · exact hpar h21 hne.symm hp₂

/-- Every vertex belongs to the subtree of some root. -/
lemma exists_root_mem_subtreeVerts (x : Fin n) :
    ∃ r ∈ rf.roots, x ∈ rf.subtreeVerts r := by
  generalize hk : n - rf.postOrder.idxOf x = k
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    cases hp : rf.parent x with
    | none => exact ⟨x, rf.mem_roots.2 hp, rf.self_mem_subtreeVerts x⟩
    | some p =>
      have hidx_lt : rf.postOrder.idxOf x < rf.postOrder.idxOf p := rf.idx_lt_of_parent hp
      have hp_lt_len : rf.postOrder.idxOf p < n := by
        have hlen : rf.postOrder.length = n := by
          rw [← List.toFinset_card_of_nodup rf.postOrder_nodup]
          have htop : rf.postOrder.toFinset = Finset.univ := by
            ext z; simp [rf.mem_postOrder]
          rw [htop, Finset.card_univ, Fintype.card_fin]
        exact lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (rf.mem_postOrder p)) hlen
      obtain ⟨r, hr, hpr⟩ := ih (n - rf.postOrder.idxOf p) (by omega) p rfl
      exact ⟨r, hr, rf.subtreeVerts_subset_of_mem hpr
        (rf.subtreeVerts_subset_of_parent hp (rf.self_mem_subtreeVerts x))⟩

/-- The root subtrees partition `Finset.univ`. -/
lemma biUnion_roots_subtreeVerts :
    rf.roots.biUnion rf.subtreeVerts = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  exact rf.exists_root_mem_subtreeVerts x

/-- No edge of `F` connects two distinct child subtrees of `v`. -/
lemma not_adj_between_distinct_children {v c₁ c₂ u w : Fin n}
    (hc₁ : c₁ ∈ rf.children v) (hc₂ : c₂ ∈ rf.children v) (hne : c₁ ≠ c₂)
    (hu : u ∈ rf.subtreeVerts c₁) (hw : w ∈ rf.subtreeVerts c₂) : ¬ F.Adj u w := by
  intro hadj
  have hdisj := rf.disjoint_subtreeVerts_children hc₁ hc₂ hne
  rcases rf.parent_of_adj hadj with hp | hp
  · by_cases hwc : w = c₂
    · subst hwc
      have hv : rf.parent w = some v := (rf.mem_children_iff v w).1 hc₂
      rw [hv] at hp
      have hvu : u = v := (Option.some.inj hp).symm
      subst hvu
      exact rf.self_not_mem_child_subtreeVerts hc₁ hu
    · have hu2 := rf.parent_mem_subtreeVerts_of_mem_ne hw hwc hp
      exact Finset.disjoint_left.1 hdisj hu hu2
  · by_cases huc : u = c₁
    · subst huc
      have hv : rf.parent u = some v := (rf.mem_children_iff v u).1 hc₁
      rw [hv] at hp
      have hvw : w = v := (Option.some.inj hp).symm
      subst hvw
      exact rf.self_not_mem_child_subtreeVerts hc₂ hw
    · have hw1 := rf.parent_mem_subtreeVerts_of_mem_ne hu huc hp
      exact Finset.disjoint_left.1 hdisj hw1 hw

/-- If `F.Adj v x` and `x ∈ T_v`, then `x` is a child of `v`. -/
lemma mem_children_of_adj_of_mem_subtreeVerts {v x : Fin n}
    (hadj : F.Adj v x) (hx : x ∈ rf.subtreeVerts v) : x ∈ rf.children v := by
  rcases rf.parent_of_adj hadj with hp | hp
  · exact (rf.mem_children_iff v x).2 hp
  · exfalso
    have hlt := rf.idx_lt_of_parent hp
    have hle := rf.idx_le_of_mem_subtreeVerts hx
    omega

end RootedForest

/-! ### 2. `O(n + |E(F)|)` DFS Builder in `TimeM ℕ` -/

private structure DFSState (n : ℕ) where
  visited : Fin n → Bool
  parent : Fin n → Option (Fin n)
  postOrder : List (Fin n)
  stack : List (Fin n)

private def expandNeighbors {n : ℕ} (u : Fin n) :
    List (Fin n) → DFSState n → TimeM ℕ (DFSState n)
  | [], st => pure st
  | w :: rest, st => do
    TimeM.tick 1
    let st' :=
      if st.visited w then st
      else
        { visited := fun x => if x = w then true else st.visited x
          parent := fun x => if x = w then some u else st.parent x
          postOrder := w :: st.postOrder
          stack := w :: st.stack }
    expandNeighbors u rest st'

private def drainStack {n : ℕ} (adj : Fin n → List (Fin n)) :
    ℕ → DFSState n → TimeM ℕ (DFSState n)
  | 0, st => pure st
  | fuel + 1, st =>
    match st.stack with
    | [] => pure st
    | u :: rest => do
      TimeM.tick 1
      let st' ← expandNeighbors u (adj u) { st with stack := rest }
      drainStack adj fuel st'

private def dfsLoop {n : ℕ} (adj : Fin n → List (Fin n)) :
    (k : ℕ) → k ≤ n → DFSState n → TimeM ℕ (DFSState n)
  | 0, _, st => pure st
  | k + 1, hk, st => do
    let st1 ← dfsLoop adj k (Nat.le_of_succ_le hk) st
    TimeM.tick 1
    let r : Fin n := ⟨k, hk⟩
    if st1.visited r then
      pure st1
    else
      let st2 : DFSState n :=
        { visited := fun x => if x = r then true else st1.visited x
          parent := st1.parent
          postOrder := r :: st1.postOrder
          stack := [r] }
      drainStack adj n st2

private def buildChildrenLoop {n : ℕ} (parent : Fin n → Option (Fin n)) :
    (k : ℕ) → k ≤ n → (Fin n → List (Fin n)) → TimeM ℕ (Fin n → List (Fin n))
  | 0, _, ch => pure ch
  | k + 1, hk, ch => do
    let ch1 ← buildChildrenLoop parent k (Nat.le_of_succ_le hk) ch
    TimeM.tick 1
    let c : Fin n := ⟨k, hk⟩
    match parent c with
    | none => pure ch1
    | some p => pure fun x => if x = p then c :: ch1 x else ch1 x

/-- Build parent pointers, child lists, and post-order traversal for a forest `F` from its
adjacency lists `adj` in `O(n + ∑ |adj v|)` time. -/
def buildForestData {n : ℕ} (adj : Fin n → List (Fin n)) :
    TimeM ℕ ((Fin n → Option (Fin n)) × (Fin n → List (Fin n)) × List (Fin n)) := do
  let init : DFSState n := ⟨fun _ => false, fun _ => none, [], []⟩
  let st ← dfsLoop adj n le_rfl init
  let ch ← buildChildrenLoop st.parent n le_rfl (fun _ => [])
  pure (st.parent, ch, st.postOrder)

private def parentGraph {n : ℕ} (parent : Fin n → Option (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ (parent a = some b ∨ parent b = some a)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma parentGraph_reachable_mono {n : ℕ} {p₁ p₂ : Fin n → Option (Fin n)}
    (hsub : ∀ a b, p₁ a = some b → p₂ a = some b) {u v : Fin n}
    (h : (parentGraph p₁).Reachable u v) : (parentGraph p₂).Reachable u v := by
  refine h.map (SimpleGraph.Hom.ofLE ?_)
  intro a b ⟨hne, hab⟩
  exact ⟨hne, hab.imp (hsub a b) (hsub b a)⟩

private lemma acyclic_adj_of_reachable {n : ℕ} {F T : SimpleGraph (Fin n)}
    (hacyc : F.IsAcyclic) (hle : T ≤ F) {u v : Fin n}
    (hadj : F.Adj u v) (hreach : T.Reachable u v) : T.Adj u v := by
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  cases p with
  | nil => exact (F.ne_of_adj hadj rfl).elim
  | @cons _ y _ h₁ rest =>
    cases rest with
    | nil => exact h₁
    | @cons _ z _ h₂ rest' =>
      exfalso
      let q : F.Walk u v := (SimpleGraph.Walk.cons h₁ (.cons h₂ rest')).mapLe hle
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        have hms : q.support = (SimpleGraph.Walk.cons h₁ (.cons h₂ rest')).support := by simp [q]
        rw [hms]
        exact hp.support_nodup
      have hnot_mem : s(v, u) ∉ q.edges := by
        have hq_eq : q = SimpleGraph.Walk.cons (hle h₁)
            (SimpleGraph.Walk.cons (hle h₂) (rest'.mapLe hle)) := rfl
        rw [hq_eq, SimpleGraph.Walk.edges_cons, List.mem_cons]
        rintro (heq | htail)
        · have hy_eq : y = v := by
            rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨h1, _⟩
            · exact (F.ne_of_adj hadj rfl).elim
            · exact h1.symm
          have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.nodup_cons,
            List.nodup_cons] at hnd
          exact hnd.2.1 (hy_eq ▸ rest'.end_mem_support)
        · have hu_mem : u ∈ (SimpleGraph.Walk.cons (hle h₂) (rest'.mapLe hle)).support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (Sym2.eq_swap ▸ htail)
          have hsupp_sub : (SimpleGraph.Walk.cons (hle h₂) (rest'.mapLe hle)).support =
              (SimpleGraph.Walk.cons h₂ rest').support := by simp
          rw [hsupp_sub] at hu_mem
          have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hu_mem
      have hcyc : (SimpleGraph.Walk.cons hadj.symm q).IsCycle :=
        { edges_nodup := by
            rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
            exact ⟨hnot_mem, hq_path.edges_nodup⟩
          ne_nil := fun h => by cases h
          support_nodup := by
            rw [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact hq_path.support_nodup }
      exact hacyc (SimpleGraph.Walk.cons hadj.symm q) hcyc

private lemma reachable_closed_of_adj_closed {n : ℕ} {F : SimpleGraph (Fin n)} {S : Fin n → Prop}
    (hclosed : ∀ x y, S x → F.Adj x y → S y) {x y : Fin n} (hx : S x) (hr : F.Reachable x y) :
    S y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih (hclosed _ _ hx hadj)

private def visFinset {n : ℕ} (st : DFSState n) : Finset (Fin n) :=
  Finset.univ.filter fun x => st.visited x = true

private lemma mem_visFinset {n : ℕ} {st : DFSState n} {x : Fin n} :
    x ∈ visFinset st ↔ st.visited x = true := by
  simp [visFinset]

private structure ActiveInv {n : ℕ} (F : SimpleGraph (Fin n)) (st : DFSState n)
    (oldVis : Finset (Fin n)) (oldParent : Fin n → Option (Fin n)) (r : Fin n)
    (expanded : Finset (Fin n)) : Prop where
  old_closed : ∀ x ∈ oldVis, ∀ y, F.Adj x y → y ∈ oldVis
  r_not_old : r ∉ oldVis
  r_vis : st.visited r = true
  r_parent_none : st.parent r = none
  old_sub_exp : oldVis ⊆ expanded
  exp_sub_vis : ∀ x ∈ expanded, st.visited x = true
  post_nodup : st.postOrder.Nodup
  mem_post : ∀ x, x ∈ st.postOrder ↔ st.visited x = true
  stack_nodup : st.stack.Nodup
  mem_stack : ∀ x, x ∈ st.stack ↔ st.visited x = true ∧ x ∉ expanded
  parent_spec : ∀ c p, st.parent c = some p → F.Adj p c ∧ st.visited c = true ∧ st.visited p = true
  parent_idx : ∀ c p, st.parent c = some p → st.postOrder.idxOf c < st.postOrder.idxOf p
  old_parent_eq : ∀ x ∈ oldVis, st.parent x = oldParent x
  old_adj_reach : ∀ u ∈ oldVis, ∀ v ∈ oldVis, F.Adj u v → (parentGraph st.parent).Reachable u v
  new_reach : ∀ x, st.visited x = true → x ∉ oldVis → (parentGraph st.parent).Reachable r x
  new_parent_some : ∀ x, st.visited x = true → x ∉ oldVis → x ≠ r → st.parent x ≠ none

private structure IdleInv {n : ℕ} (F : SimpleGraph (Fin n)) (st : DFSState n) (k : ℕ) : Prop where
  stack_nil : st.stack = []
  post_nodup : st.postOrder.Nodup
  mem_post : ∀ x, x ∈ st.postOrder ↔ st.visited x = true
  lt_vis : ∀ x : Fin n, x.val < k → st.visited x = true
  vis_closed : ∀ x y, st.visited x = true → F.Adj x y → st.visited y = true
  parent_spec : ∀ c p, st.parent c = some p → F.Adj p c ∧ st.visited c = true ∧ st.visited p = true
  parent_idx : ∀ c p, st.parent c = some p → st.postOrder.idxOf c < st.postOrder.idxOf p
  adj_reach : ∀ u v, st.visited u = true → st.visited v = true → F.Adj u v →
    (parentGraph st.parent).Reachable u v
  root_le : ∀ r v, st.visited r = true → st.parent r = none → F.Reachable r v → r ≤ v

private lemma expandNeighbors_time {n : ℕ} (u : Fin n) (nbrs : List (Fin n)) (st : DFSState n) :
    (expandNeighbors u nbrs st).time = nbrs.length := by
  induction nbrs generalizing st with
  | nil => simp [expandNeighbors]
  | cons w rest ih =>
    simp only [expandNeighbors, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private lemma expandNeighbors_step_inv {n : ℕ} {F : SimpleGraph (Fin n)} {u w : Fin n}
    {oldVis : Finset (Fin n)} {oldParent : Fin n → Option (Fin n)} {r : Fin n}
    {expanded : Finset (Fin n)} {st : DFSState n}
    (hinv : ActiveInv F st oldVis oldParent r expanded)
    (hu_vis : st.visited u = true) (hu_not_old : u ∉ oldVis)
    (hadj : F.Adj u w) (hw_unvis : st.visited w = false) :
    let st' : DFSState n :=
      { visited := fun x => if x = w then true else st.visited x
        parent := fun x => if x = w then some u else st.parent x
        postOrder := w :: st.postOrder
        stack := w :: st.stack }
    ActiveInv F st' oldVis oldParent r expanded ∧
    (∀ x, st.visited x = true → st'.visited x = true) ∧
    (∀ x, st.visited x = true → st'.parent x = st.parent x) := by
  intro st'
  have hw_not_vis : st.visited w ≠ true := by simp [hw_unvis]
  have hw_not_exp : w ∉ expanded := fun h => hw_not_vis (hinv.exp_sub_vis w h)
  have hw_not_old : w ∉ oldVis := fun h => hw_not_exp (hinv.old_sub_exp h)
  have hw_ne_r : w ≠ r := fun h => hw_not_vis (h ▸ hinv.r_vis)
  have hw_ne_u : w ≠ u := fun h => hw_not_vis (h ▸ hu_vis)
  have hw_not_post : w ∉ st.postOrder := fun h => hw_not_vis ((hinv.mem_post w).1 h)
  have hw_not_stack : w ∉ st.stack := fun h => hw_not_vis ((hinv.mem_stack w).1 h).1
  have hvis_mono : ∀ x, st.visited x = true → st'.visited x = true := by
    intro x hx
    dsimp only [st']
    split_ifs
    · rfl
    · exact hx
  have hpar_pres : ∀ x, st.visited x = true → st'.parent x = st.parent x := by
    intro x hx
    dsimp only [st']
    have hxw : x ≠ w := fun h => hw_not_vis (h ▸ hx)
    rw [ite_eq_right hxw]
  have hpar_mono : ∀ a b, st.parent a = some b → st'.parent a = some b := by
    intro a b hab
    rw [hpar_pres a (hinv.parent_spec a b hab).2.1, hab]
  refine ⟨?_, hvis_mono, hpar_pres⟩
  refine
    { old_closed := hinv.old_closed
      r_not_old := hinv.r_not_old
      r_vis := hvis_mono r hinv.r_vis
      r_parent_none := by rw [hpar_pres r hinv.r_vis, hinv.r_parent_none]
      old_sub_exp := hinv.old_sub_exp
      exp_sub_vis := fun x hx => hvis_mono x (hinv.exp_sub_vis x hx)
      post_nodup := List.nodup_cons.2 ⟨hw_not_post, hinv.post_nodup⟩
      mem_post := fun x => by
        dsimp only [st']
        rw [List.mem_cons, hinv.mem_post x]
        by_cases hxw : x = w <;> simp [hxw]
      stack_nodup := List.nodup_cons.2 ⟨hw_not_stack, hinv.stack_nodup⟩
      mem_stack := fun x => by
        dsimp only [st']
        rw [List.mem_cons, hinv.mem_stack x]
        by_cases hxw : x = w
        · subst hxw; simp [hw_not_exp]
        · simp [hxw]
      parent_spec := fun c p hcp => by
        dsimp only [st'] at hcp
        by_cases hcw : c = w
        · subst hcw
          rw [ite_eq_left rfl] at hcp
          have hpu : p = u := Option.some.inj hcp.symm
          subst hpu
          exact ⟨hadj, by simp [st'], hvis_mono p hu_vis⟩
        · rw [ite_eq_right hcw] at hcp
          obtain ⟨h1, h2, h3⟩ := hinv.parent_spec c p hcp
          exact ⟨h1, hvis_mono c h2, hvis_mono p h3⟩
      parent_idx := fun c p hcp => by
        dsimp only [st'] at hcp ⊢
        by_cases hcw : c = w
        · subst hcw
          rw [ite_eq_left rfl] at hcp
          have hpu : p = u := Option.some.inj hcp.symm
          subst hpu
          have hne_pw : p ≠ c := hw_ne_u.symm
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne_pw.symm]
          exact Nat.zero_lt_succ _
        · rw [ite_eq_right hcw] at hcp
          have hpw : p ≠ w := fun h => hw_not_vis (h ▸ (hinv.parent_spec c p hcp).2.2)
          rw [List.idxOf_cons_ne _ (Ne.symm hcw), List.idxOf_cons_ne _ hpw.symm]
          exact Nat.succ_lt_succ (hinv.parent_idx c p hcp)
      old_parent_eq := fun x hx => by
        rw [hpar_pres x (hinv.exp_sub_vis x (hinv.old_sub_exp hx)), hinv.old_parent_eq x hx]
      old_adj_reach := fun a ha b hb hab =>
        parentGraph_reachable_mono hpar_mono (hinv.old_adj_reach a ha b hb hab)
      new_reach := fun x hx hx_not_old => by
        dsimp only [st'] at hx
        by_cases hxw : x = w
        · subst hxw
          have hru : (parentGraph st'.parent).Reachable r u :=
            parentGraph_reachable_mono hpar_mono (hinv.new_reach u hu_vis hu_not_old)
          have huw : (parentGraph st'.parent).Adj u x :=
            ⟨hw_ne_u.symm, Or.inr (by simp [st'])⟩
          exact hru.trans huw.reachable
        · rw [ite_eq_right hxw] at hx
          exact parentGraph_reachable_mono hpar_mono (hinv.new_reach x hx hx_not_old)
      new_parent_some := fun x hx hx_not_old hx_ne_r => by
        dsimp only [st'] at hx ⊢
        by_cases hxw : x = w
        · subst hxw; simp
        · rw [ite_eq_right hxw] at hx ⊢
          exact hinv.new_parent_some x hx hx_not_old hx_ne_r }

private lemma expandNeighbors_spec {n : ℕ} {F : SimpleGraph (Fin n)} {u : Fin n}
    {oldVis : Finset (Fin n)} {oldParent : Fin n → Option (Fin n)} {r : Fin n}
    {expanded : Finset (Fin n)}
    (nbrs : List (Fin n)) (hnbrs : ∀ w ∈ nbrs, F.Adj u w)
    (st : DFSState n)
    (hinv : ActiveInv F st oldVis oldParent r expanded)
    (hu_vis : st.visited u = true) (hu_not_old : u ∉ oldVis) :
    let st' := (expandNeighbors u nbrs st).ret
    ActiveInv F st' oldVis oldParent r expanded ∧
    (∀ x, st.visited x = true → st'.visited x = true) ∧
    (∀ w ∈ nbrs, st'.visited w = true) ∧
    (∀ x, st.visited x = true → st'.parent x = st.parent x) := by
  induction nbrs generalizing st with
  | nil =>
    refine ⟨hinv, fun _ h => h, fun _ h => by simp at h, fun _ _ => rfl⟩
  | cons w rest ih =>
    simp only [expandNeighbors, TimeM.ret_bind]
    have hwu : F.Adj u w := hnbrs w List.mem_cons_self
    have hrest : ∀ z ∈ rest, F.Adj u z := fun z hz => hnbrs z (List.mem_cons_of_mem _ hz)
    cases hvw : st.visited w with
    | true =>
      rw [ite_eq_left rfl]
      obtain ⟨hinv', hm', hmem', hp'⟩ := ih hrest st hinv hu_vis
      refine ⟨hinv', hm', fun z hz => ?_, hp'⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hm' z hvw
      · exact hmem' z hz
    | false =>
      rw [ite_eq_right (by simp)]
      obtain ⟨hinv1, hm1, hp1⟩ :=
        expandNeighbors_step_inv hinv hu_vis hu_not_old hwu hvw
      obtain ⟨hinv2, hm2, hmem2, hp2⟩ := ih hrest _ hinv1 (hm1 u hu_vis)
      refine ⟨hinv2, fun x hx => hm2 x (hm1 x hx), fun z hz => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hm2 z (by simp)
        · exact hmem2 z hz
      · exact (hp2 x (hm1 x hx)).trans (hp1 x hx)

private lemma drainStack_spec {n : ℕ} {F : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    (hadj : ∀ u w, w ∈ adj u ↔ F.Adj u w)
    {oldVis : Finset (Fin n)} {oldParent : Fin n → Option (Fin n)} {r : Fin n}
    (fuel : ℕ) :
    ∀ (st : DFSState n) (expanded : Finset (Fin n)),
      ActiveInv F st oldVis oldParent r expanded →
      (∀ x ∈ expanded, ∀ y, F.Adj x y → st.visited y = true) →
      n - expanded.card ≤ fuel →
      let res := drainStack adj fuel st
      res.ret.stack = [] ∧
      ActiveInv F res.ret oldVis oldParent r (visFinset res.ret) ∧
      (∀ x y, res.ret.visited x = true → F.Adj x y → res.ret.visited y = true) ∧
      expanded ⊆ visFinset res.ret ∧
      res.time = ∑ x ∈ visFinset res.ret \ expanded, (1 + (adj x).length) := by
  induction fuel with
  | zero =>
    intro st expanded hinv hexp_closed hfuel
    have hcard_eq : expanded.card = n := by
      have hle : expanded.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ expanded
      omega
    have hexp_univ : expanded = Finset.univ :=
      Finset.eq_univ_of_card expanded (by simpa [Fintype.card_fin] using hcard_eq)
    have hstack : st.stack = [] := by
      cases hs : st.stack with
      | nil => rfl
      | cons u rest =>
        have hu : u ∉ expanded := ((hinv.mem_stack u).1 (by rw [hs]; exact List.mem_cons_self)).2
        rw [hexp_univ] at hu
        exact (hu (Finset.mem_univ u)).elim
    have hvis_eq : visFinset st = expanded := by
      ext x
      rw [mem_visFinset, hexp_univ]
      exact ⟨fun _ => Finset.mem_univ x, fun _ => hinv.exp_sub_vis x (by rw [hexp_univ]; simp)⟩
    refine ⟨hstack, hvis_eq.symm ▸ hinv, fun x y _ hxy =>
      hexp_closed x (by rw [hexp_univ]; simp) y hxy, by simp [drainStack, hvis_eq], ?_⟩
    simp [drainStack, hvis_eq]
  | succ fuel ih =>
    intro st expanded hinv hexp_closed hfuel
    cases hs : st.stack with
    | nil =>
      have hvis_eq : visFinset st = expanded := by
        ext x
        rw [mem_visFinset]
        constructor
        · intro hx
          by_contra hnot
          have hmem : x ∈ st.stack := (hinv.mem_stack x).2 ⟨hx, hnot⟩
          rw [hs] at hmem
          simp at hmem
        · exact hinv.exp_sub_vis x
      have hres_nil : (drainStack adj (fuel + 1) st).ret = st := by simp [drainStack, hs]
      refine ⟨by rw [hres_nil]; exact hs, by rw [hres_nil, hvis_eq]; exact hinv,
        fun x y hx hxy => by
          rw [hres_nil] at hx ⊢
          exact hexp_closed x (hvis_eq ▸ mem_visFinset.2 hx) y hxy,
        by rw [hres_nil, hvis_eq], ?_⟩
      simp [drainStack, hs, hvis_eq]
    | cons u rest =>
      have hu_mem : u ∈ st.stack := by rw [hs]; exact List.mem_cons_self
      obtain ⟨hu_vis, hu_not_exp⟩ := (hinv.mem_stack u).1 hu_mem
      have hu_not_old : u ∉ oldVis := fun h => hu_not_exp (hinv.old_sub_exp h)
      have hnd_stack := hinv.stack_nodup
      rw [hs, List.nodup_cons] at hnd_stack
      let st_pop : DFSState n := { st with stack := rest }
      have hinv_pop : ActiveInv F st_pop oldVis oldParent r (insert u expanded) :=
        { old_closed := hinv.old_closed
          r_not_old := hinv.r_not_old
          r_vis := hinv.r_vis
          r_parent_none := hinv.r_parent_none
          old_sub_exp := fun x hx => Finset.mem_insert_of_mem (hinv.old_sub_exp hx)
          exp_sub_vis := fun x hx => by
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact hu_vis
            · exact hinv.exp_sub_vis x hx
          post_nodup := hinv.post_nodup
          mem_post := hinv.mem_post
          stack_nodup := hnd_stack.2
          mem_stack := fun x => by
            dsimp only [st_pop]
            constructor
            · intro hx
              have hx' : x ∈ st.stack := by rw [hs]; exact List.mem_cons_of_mem _ hx
              obtain ⟨hxv, hxne⟩ := (hinv.mem_stack x).1 hx'
              have hxu : x ≠ u := fun h => hnd_stack.1 (h ▸ hx)
              exact ⟨hxv, fun h => by
                rcases Finset.mem_insert.1 h with rfl | h'
                · exact hxu rfl
                · exact hxne h'⟩
            · rintro ⟨hxv, hxne⟩
              have hxu : x ≠ u := fun h => hxne (h ▸ Finset.mem_insert_self u expanded)
              have hxne' : x ∉ expanded := fun h => hxne (Finset.mem_insert_of_mem h)
              have hx' : x ∈ st.stack := (hinv.mem_stack x).2 ⟨hxv, hxne'⟩
              rw [hs, List.mem_cons] at hx'
              exact hx'.resolve_left hxu
          parent_spec := hinv.parent_spec
          parent_idx := hinv.parent_idx
          old_parent_eq := hinv.old_parent_eq
          old_adj_reach := hinv.old_adj_reach
          new_reach := hinv.new_reach
          new_parent_some := hinv.new_parent_some }
      obtain ⟨hinv1, hvis1, hnbrs1, _⟩ :=
        expandNeighbors_spec (adj u) (fun w hw => (hadj u w).1 hw) st_pop hinv_pop hu_vis hu_not_old
      have hexp_closed1 : ∀ x ∈ insert u expanded, ∀ y, F.Adj x y →
          (expandNeighbors u (adj u) st_pop).ret.visited y = true := by
        intro x hx y hxy
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hnbrs1 y ((hadj x y).2 hxy)
        · exact hvis1 y (hexp_closed x hx y hxy)
      have hcard_ins : (insert u expanded).card = expanded.card + 1 :=
        Finset.card_insert_of_notMem hu_not_exp
      have hexp_lt : expanded.card < n := by
        have hsub : insert u expanded ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.card_le_card hsub
        rw [hcard_ins, Finset.card_univ, Fintype.card_fin] at hle
        omega
      have hfuel' : n - (insert u expanded).card ≤ fuel := by omega
      obtain ⟨hstack_f, hinv_f, hclosed_f, hsub_f, htime_f⟩ :=
        ih (expandNeighbors u (adj u) st_pop).ret (insert u expanded) hinv1 hexp_closed1 hfuel'
      have hres_eq : drainStack adj (fuel + 1) st = (do
          TimeM.tick 1
          let st' ← expandNeighbors u (adj u) st_pop
          drainStack adj fuel st') := by
        simp [drainStack, hs, st_pop]
      refine ⟨by simpa [hres_eq] using hstack_f, by simpa [hres_eq] using hinv_f,
        by simpa [hres_eq] using hclosed_f, ?_, ?_⟩
      · intro x hx
        have := hsub_f (Finset.mem_insert_of_mem hx)
        simpa [hres_eq] using this
      · rw [hres_eq]
        simp only [TimeM.time_bind, TimeM.time_tick, expandNeighbors_time, TimeM.ret_bind]
        rw [htime_f]
        have hu_in_f : u ∈ visFinset (drainStack adj fuel
            (expandNeighbors u (adj u) st_pop).ret).ret :=
          hsub_f (Finset.mem_insert_self u expanded)
        have hsdiff :
            visFinset (drainStack adj fuel (expandNeighbors u (adj u) st_pop).ret).ret \ expanded =
            insert u (visFinset (drainStack adj fuel
              (expandNeighbors u (adj u) st_pop).ret).ret \ insert u expanded) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · intro ⟨hx1, hx2⟩
            by_cases hxu : x = u
            · exact Or.inl hxu
            · exact Or.inr ⟨hx1, by tauto⟩
          · rintro (rfl | ⟨hx1, hx2⟩)
            · exact ⟨hu_in_f, hu_not_exp⟩
            · exact ⟨hx1, fun h => hx2 (Or.inr h)⟩
        have hu_not_sd : u ∉ visFinset (drainStack adj fuel
            (expandNeighbors u (adj u) st_pop).ret).ret \ insert u expanded := by
          simp
        rw [hsdiff, Finset.sum_insert hu_not_sd]
        omega

private lemma dfsLoop_spec {n : ℕ} {F : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    (hadj : ∀ u w, w ∈ adj u ↔ F.Adj u w) (k : ℕ) (hk : k ≤ n) :
    let init : DFSState n := ⟨fun _ => false, fun _ => none, [], []⟩
    let res := dfsLoop adj k hk init
    IdleInv F res.ret k ∧
    res.time = k + ∑ x ∈ visFinset res.ret, (1 + (adj x).length) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [dfsLoop, TimeM.ret_pure]
      exact
        { stack_nil := rfl
          post_nodup := List.nodup_nil
          mem_post := fun _ => by simp
          lt_vis := fun x hx => (Nat.not_lt_zero _ hx).elim
          vis_closed := fun _ _ h => by cases h
          parent_spec := fun _ _ h => by cases h
          parent_idx := fun _ _ h => by cases h
          adj_reach := fun _ _ h => by cases h
          root_le := fun _ _ h => by cases h }
    · have hemp : visFinset (⟨fun _ => false, fun _ => none, [], []⟩ : DFSState n) = ∅ := by
        ext x; simp [visFinset]
      simp [dfsLoop, hemp]
  | succ k ih =>
    obtain ⟨hinv1, htime1⟩ := ih (Nat.le_of_succ_le hk)
    set init : DFSState n := ⟨fun _ => false, fun _ => none, [], []⟩
    set st1 := (dfsLoop adj k (Nat.le_of_succ_le hk) init).ret
    let r : Fin n := ⟨k, hk⟩
    have hstep_eq : dfsLoop adj (k + 1) hk init = (do
        let st1' ← dfsLoop adj k (Nat.le_of_succ_le hk) init
        TimeM.tick 1
        if st1'.visited r then pure st1'
        else
          let st2 : DFSState n :=
            { visited := fun x => if x = r then true else st1'.visited x
              parent := st1'.parent
              postOrder := r :: st1'.postOrder
              stack := [r] }
          drainStack adj n st2) := rfl
    cases hvr : st1.visited r with
    | true =>
      have hret_eq : (dfsLoop adj (k + 1) hk init).ret = st1 := by
        rw [hstep_eq]
        simp only [TimeM.ret_bind]
        change TimeM.ret (if st1.visited r = true then pure st1 else _) = st1
        rw [ite_eq_left hvr, TimeM.ret_pure]
      have htime_eq : (dfsLoop adj (k + 1) hk init).time =
          (dfsLoop adj k (Nat.le_of_succ_le hk) init).time + 1 := by
        rw [hstep_eq]
        simp only [TimeM.time_bind, TimeM.time_tick]
        change (dfsLoop adj k (Nat.le_of_succ_le hk) init).time +
          (1 + TimeM.time (if st1.visited r = true then pure st1 else _)) = _
        rw [ite_eq_left hvr, TimeM.time_pure]
        omega
      refine ⟨?_, ?_⟩
      · rw [hret_eq]
        exact
          { stack_nil := hinv1.stack_nil
            post_nodup := hinv1.post_nodup
            mem_post := hinv1.mem_post
            lt_vis := fun x hx => by
              by_cases hxk : x.val < k
              · exact hinv1.lt_vis x hxk
              · have hxr : x = r := Fin.ext (show x.val = k by omega)
                exact hxr ▸ hvr
            vis_closed := hinv1.vis_closed
            parent_spec := hinv1.parent_spec
            parent_idx := hinv1.parent_idx
            adj_reach := hinv1.adj_reach
            root_le := hinv1.root_le }
      · rw [hret_eq, htime_eq, htime1]
        omega
    | false =>
      have hr_not_vis : st1.visited r ≠ true := by simp [hvr]
      have hr_par_none : st1.parent r = none := by
        cases hp : st1.parent r with
        | none => rfl
        | some p => exact (hr_not_vis (hinv1.parent_spec r p hp).2.1).elim
      let st2 : DFSState n :=
        { visited := fun x => if x = r then true else st1.visited x
          parent := st1.parent
          postOrder := r :: st1.postOrder
          stack := [r] }
      have hr_not_post : r ∉ st1.postOrder := fun h => hr_not_vis ((hinv1.mem_post r).1 h)
      have hinv2 : ActiveInv F st2 (visFinset st1) st1.parent r (visFinset st1) :=
        { old_closed := fun x hx y hxy =>
            mem_visFinset.2 (hinv1.vis_closed x y (mem_visFinset.1 hx) hxy)
          r_not_old := fun h => hr_not_vis (mem_visFinset.1 h)
          r_vis := by simp [st2]
          r_parent_none := hr_par_none
          old_sub_exp := Finset.Subset.refl _
          exp_sub_vis := fun x hx => by
            dsimp only [st2]
            split_ifs
            · rfl
            · exact mem_visFinset.1 hx
          post_nodup := List.nodup_cons.2 ⟨hr_not_post, hinv1.post_nodup⟩
          mem_post := fun x => by
            dsimp only [st2]
            rw [List.mem_cons, hinv1.mem_post x]
            by_cases hxr : x = r <;> simp [hxr]
          stack_nodup := List.nodup_singleton r
          mem_stack := fun x => by
            dsimp only [st2]
            rw [List.mem_singleton, mem_visFinset]
            by_cases hxr : x = r
            · subst hxr; simp [hr_not_vis]
            · simp [hxr]
          parent_spec := fun c p hcp => by
            obtain ⟨h1, h2, h3⟩ := hinv1.parent_spec c p hcp
            refine ⟨h1, ?_, ?_⟩
            · dsimp only [st2]; split_ifs <;> first | rfl | exact h2
            · dsimp only [st2]; split_ifs <;> first | rfl | exact h3
          parent_idx := fun c p hcp => by
            have hcr : c ≠ r := fun h => hr_not_vis (h ▸ (hinv1.parent_spec c p hcp).2.1)
            have hpr : p ≠ r := fun h => hr_not_vis (h ▸ (hinv1.parent_spec c p hcp).2.2)
            dsimp only [st2]
            rw [List.idxOf_cons_ne _ hcr.symm, List.idxOf_cons_ne _ hpr.symm]
            exact Nat.succ_lt_succ (hinv1.parent_idx c p hcp)
          old_parent_eq := fun _ _ => rfl
          old_adj_reach := fun u hu v hv huv =>
            hinv1.adj_reach u v (mem_visFinset.1 hu) (mem_visFinset.1 hv) huv
          new_reach := fun x hx hx_not_old => by
            dsimp only [st2] at hx
            by_cases hxr : x = r
            · subst hxr; exact SimpleGraph.Reachable.refl _
            · rw [ite_eq_right hxr] at hx
              exact (hx_not_old (mem_visFinset.2 hx)).elim
          new_parent_some := fun x hx hx_not_old hx_ne_r => by
            dsimp only [st2] at hx
            rw [ite_eq_right hx_ne_r] at hx
            exact (hx_not_old (mem_visFinset.2 hx)).elim }
      have hexp2 : ∀ x ∈ visFinset st1, ∀ y, F.Adj x y → st2.visited y = true := by
        intro x hx y hxy
        dsimp only [st2]
        split_ifs
        · rfl
        · exact hinv1.vis_closed x y (mem_visFinset.1 hx) hxy
      obtain ⟨hstack_f, hinv_f, hclosed_f, hsub_f, htime_f⟩ :=
        drainStack_spec hadj n st2 (visFinset st1) hinv2 hexp2 (Nat.sub_le n _)
      have hret_eq : (dfsLoop adj (k + 1) hk init).ret = (drainStack adj n st2).ret := by
        rw [hstep_eq]
        simp only [TimeM.ret_bind]
        change TimeM.ret (if st1.visited r = true then pure st1 else drainStack adj n st2) = _
        rw [ite_eq_right hr_not_vis]
      have htime_eq : (dfsLoop adj (k + 1) hk init).time =
          (dfsLoop adj k (Nat.le_of_succ_le hk) init).time + 1 + (drainStack adj n st2).time := by
        rw [hstep_eq]
        simp only [TimeM.time_bind, TimeM.time_tick]
        change (dfsLoop adj k (Nat.le_of_succ_le hk) init).time +
          (1 + TimeM.time (if st1.visited r = true then pure st1 else drainStack adj n st2)) = _
        rw [ite_eq_right hr_not_vis]
        omega
      refine ⟨?_, ?_⟩
      · rw [hret_eq]
        refine
          { stack_nil := hstack_f
            post_nodup := hinv_f.post_nodup
            mem_post := hinv_f.mem_post
            lt_vis := fun x hx => by
              by_cases hxk : x.val < k
              · exact mem_visFinset.1 (hsub_f (mem_visFinset.2 (hinv1.lt_vis x hxk)))
              · have hxr : x = r := Fin.ext (show x.val = k by omega)
                exact hxr ▸ hinv_f.r_vis
            vis_closed := hclosed_f
            parent_spec := hinv_f.parent_spec
            parent_idx := hinv_f.parent_idx
            adj_reach := fun u v hu hv huv => by
              by_cases huo : u ∈ visFinset st1
              · have hvo : v ∈ visFinset st1 := hinv_f.old_closed u huo v huv
                exact hinv_f.old_adj_reach u huo v hvo huv
              · have hvo : v ∉ visFinset st1 := fun h => huo (hinv_f.old_closed v h u huv.symm)
                exact (hinv_f.new_reach u hu huo).symm.trans (hinv_f.new_reach v hv hvo)
            root_le := fun r0 v hr0_vis hr0_none hreach => by
              by_cases hr0_old : r0 ∈ visFinset st1
              · have hpar0 : st1.parent r0 = none :=
                  (hinv_f.old_parent_eq r0 hr0_old).symm.trans hr0_none
                exact hinv1.root_le r0 v (mem_visFinset.1 hr0_old) hpar0 hreach
              · have hr0_eq : r0 = r := by
                  by_contra hne
                  exact hinv_f.new_parent_some r0 hr0_vis hr0_old hne hr0_none
                subst hr0_eq
                by_contra hlt
                have hvk : v.val < k := by
                  have : v < r := lt_of_not_ge hlt
                  exact this
                have hv_old : st1.visited v = true := hinv1.lt_vis v hvk
                have hr_old : st1.visited r = true :=
                  reachable_closed_of_adj_closed hinv1.vis_closed hv_old hreach.symm
                exact hr_not_vis hr_old }
      · rw [hret_eq, htime_eq, htime1, htime_f]
        have hsum := Finset.sum_sdiff hsub_f (f := fun x : Fin n => 1 + (adj x).length)
        omega

private lemma buildChildrenLoop_time {n : ℕ} (parent : Fin n → Option (Fin n)) (k : ℕ) (hk : k ≤ n)
    (ch : Fin n → List (Fin n)) :
    (buildChildrenLoop parent k hk ch).time = k := by
  induction k with
  | zero => simp [buildChildrenLoop]
  | succ k ih =>
    simp only [buildChildrenLoop, TimeM.time_bind, TimeM.time_tick, ih (Nat.le_of_succ_le hk)]
    cases parent ⟨k, hk⟩ <;> simp

private lemma buildChildrenLoop_ret {n : ℕ} (parent : Fin n → Option (Fin n)) (k : ℕ) (hk : k ≤ n) :
    (∀ u, ((buildChildrenLoop parent k hk (fun _ => [])).ret u).Nodup) ∧
    (∀ u c, c ∈ (buildChildrenLoop parent k hk (fun _ => [])).ret u ↔
      c.val < k ∧ parent c = some u) := by
  induction k with
  | zero => simp [buildChildrenLoop]
  | succ k ih =>
    obtain ⟨hnd, hmem⟩ := ih (Nat.le_of_succ_le hk)
    simp only [buildChildrenLoop, TimeM.ret_bind]
    set c0 : Fin n := ⟨k, hk⟩
    cases hp : parent c0 with
    | none =>
      simp only [TimeM.ret_pure]
      refine ⟨hnd, fun u c => ?_⟩
      rw [hmem u c]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      · intro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hge
        have hceq : c = c0 := Fin.ext (show c.val = k by omega)
        rw [hceq, hp] at h2
        simp at h2
    | some p =>
      simp only [TimeM.ret_pure]
      refine ⟨fun u => ?_, fun u c => ?_⟩
      · by_cases hup : u = p
        · subst hup
          rw [ite_eq_left rfl, List.nodup_cons]
          refine ⟨?_, hnd u⟩
          rw [hmem u c0]
          intro ⟨hlt, _⟩
          exact lt_irrefl k hlt
        · rw [ite_eq_right hup]
          exact hnd u
      · by_cases hup : u = p
        · subst hup
          rw [ite_eq_left rfl, List.mem_cons, hmem u c]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Nat.lt_succ_self k, hp⟩
            · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
          · intro ⟨h1, h2⟩
            by_cases hck : c.val < k
            · exact Or.inr ⟨hck, h2⟩
            · exact Or.inl (Fin.ext (show c.val = k by omega))
        · rw [ite_eq_right hup, hmem u c]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
          · intro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            by_contra hge
            have hceq : c = c0 := Fin.ext (show c.val = k by omega)
            rw [hceq, hp] at h2
            exact hup (Option.some.inj h2).symm

/-- Running time of `buildForestData`: exact `3 * n + ∑ u, (adj u).length` ticks. -/
theorem buildForestData_time {n : ℕ} {F : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    (hadj : ∀ u w, w ∈ adj u ↔ F.Adj u w) :
    (buildForestData adj).time = 3 * n + ∑ u : Fin n, (adj u).length := by
  obtain ⟨hinv, htime⟩ := dfsLoop_spec hadj n le_rfl
  simp only [buildForestData, TimeM.time_bind, TimeM.time_pure, add_zero, buildChildrenLoop_time]
  rw [htime]
  have hvis_univ : visFinset (dfsLoop adj n le_rfl ⟨fun _ => false, fun _ => none, [], []⟩).ret =
      Finset.univ := by
    ext x
    rw [mem_visFinset]
    exact ⟨fun _ => Finset.mem_univ x, fun _ => hinv.lt_vis x x.isLt⟩
  rw [hvis_univ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [smul_eq_mul, mul_one]
  omega

/-- The post-order list produced by `buildForestData` has length at most `n`. -/
lemma buildForestData_postOrder_length_le {n : ℕ} {F : SimpleGraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hadj : ∀ u w, w ∈ adj u ↔ F.Adj u w) :
    (buildForestData adj).ret.2.2.length ≤ n := by
  have hnd := (dfsLoop_spec hadj n le_rfl).1.post_nodup
  have hsub : (buildForestData adj).ret.2.2.toFinset ⊆ Finset.univ := Finset.subset_univ _
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (by simpa [buildForestData] using hnd),
    Finset.card_univ, Fintype.card_fin] at hc
  exact hc

/-- Correctness of `buildForestData`: when `F` is acyclic and `adj` represents `F`, the output
assembles a valid `RootedForest F` whose roots are the minimum vertices of each component. -/
def buildRootedForest {n : ℕ} {F : SimpleGraph (Fin n)} (hacyc : F.IsAcyclic)
    (adj : Fin n → List (Fin n)) (hadj : ∀ u w, w ∈ adj u ↔ F.Adj u w) :
    RootedForest F :=
  let res := (buildForestData adj).ret
  have hspec := (dfsLoop_spec hadj n le_rfl).1
  have hch := buildChildrenLoop_ret (dfsLoop adj n le_rfl
    ⟨fun _ => false, fun _ => none, [], []⟩).ret.parent n le_rfl
  have hvis_all : ∀ x : Fin n,
      (dfsLoop adj n le_rfl ⟨fun _ => false, fun _ => none, [], []⟩).ret.visited x = true :=
    fun x => hspec.lt_vis x x.isLt
  { parent := res.1
    children := res.2.1
    postOrder := res.2.2
    postOrder_nodup := by simpa [res, buildForestData] using hspec.post_nodup
    mem_postOrder := fun v => by
      simpa [res, buildForestData, hspec.mem_post] using hvis_all v
    children_nodup := fun v => by simpa [res, buildForestData] using hch.1 v
    mem_children_iff := fun u c => by
      simpa [res, buildForestData, c.isLt] using hch.2 u c
    adj_of_parent := fun {c p} hcp => by
      have hcp' : (dfsLoop adj n le_rfl ⟨fun _ => false, fun _ => none, [], []⟩).ret.parent c =
          some p := by simpa [res, buildForestData] using hcp
      exact (hspec.parent_spec c p hcp').1
    parent_of_adj := fun {u v} huv => by
      set st := (dfsLoop adj n le_rfl ⟨fun _ => false, fun _ => none, [], []⟩).ret
      have hle : parentGraph st.parent ≤ F := by
        intro a b ⟨_, hab⟩
        rcases hab with h | h
        · exact (hspec.parent_spec a b h).1.symm
        · exact (hspec.parent_spec b a h).1
      have hreach : (parentGraph st.parent).Reachable u v :=
        hspec.adj_reach u v (hvis_all u) (hvis_all v) huv
      have hadj_t : (parentGraph st.parent).Adj u v :=
        acyclic_adj_of_reachable hacyc hle huv hreach
      simpa [res, buildForestData] using hadj_t.2.symm
    idx_lt_of_parent := fun {c p} hcp => by
      have hcp' : (dfsLoop adj n le_rfl ⟨fun _ => false, fun _ => none, [], []⟩).ret.parent c =
          some p := by simpa [res, buildForestData] using hcp
      simpa [res, buildForestData] using hspec.parent_idx c p hcp'
    root_le_of_reachable := fun {r v} hr_none hreach => by
      have hr_none' : (dfsLoop adj n le_rfl ⟨fun _ => false, fun _ => none, [], []⟩).ret.parent r =
          none := by simpa [res, buildForestData] using hr_none
      exact hspec.root_le r v (hvis_all r) hr_none' hreach }

lemma buildRootedForest_parent {n : ℕ} {F : SimpleGraph (Fin n)} (hacyc : F.IsAcyclic)
    (adj : Fin n → List (Fin n)) (hadj : ∀ u w, w ∈ adj u ↔ F.Adj u w) :
    (buildRootedForest hacyc adj hadj).parent = (buildForestData adj).ret.1 := by
  unfold buildRootedForest; rfl

lemma buildRootedForest_children {n : ℕ} {F : SimpleGraph (Fin n)} (hacyc : F.IsAcyclic)
    (adj : Fin n → List (Fin n)) (hadj : ∀ u w, w ∈ adj u ↔ F.Adj u w) :
    (buildRootedForest hacyc adj hadj).children = (buildForestData adj).ret.2.1 := by
  unfold buildRootedForest; rfl

lemma buildRootedForest_postOrder {n : ℕ} {F : SimpleGraph (Fin n)} (hacyc : F.IsAcyclic)
    (adj : Fin n → List (Fin n)) (hadj : ∀ u w, w ∈ adj u ↔ F.Adj u w) :
    (buildRootedForest hacyc adj hadj).postOrder = (buildForestData adj).ret.2.2 := by
  unfold buildRootedForest; rfl

end Papers.arxiv_2511_16812
