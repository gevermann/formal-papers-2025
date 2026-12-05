module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveed Ahmed Azam, Seemab Hayat,
   "Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops and
   Multiple Edges", arXiv:2510.22302 (v1), https://arxiv.org/abs/2510.22302. Original paper
   copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2510_22302.Partitions

import Mathlib.Data.List.Sort

/-!
# Section 3.1 Canonical Ordering Criteria (a)–(d) and Tie-Breaking Analysis

This module formalizes Section 3.1 (*Canonical representation*, lines 95–104) of Naveed Ahmed Azam
and Seemab Hayat, *"Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops
and Multiple Edges"* (`arXiv:2510.22302v1`), inside `namespace Papers.arxiv_2510_22302`:

1. **5-component canonical child signature (`ChildSignature` / `childSignature`)**:
   `(v(P_v), s(P_v), e(P_v), e(uv), s(v))`, cascading characterizations `childSignature_lt_iff` and
   `childSignature_le_iff`, and isomorphism invariance (`Iso.childSignature_eq`).
2. **Canonical child orderings (`IsCanonicallyOrderedAt`, `canonicalChildSignatures`)**:
   existence of a non-increasing canonical ordering at every vertex
   (`exists_isCanonicallyOrderedAt`), uniqueness of the sorted signature sequence
   (`map_childSignature_eq_canonicalChildSignatures`), and isomorphism invariance
   (`Iso.canonicalChildSignatures_eq`).
3. **Line 103 non-uniqueness under flat criteria (a)–(d) alone**:
   a 9-vertex rooted tree (`tieBreakMultigraphFin9`) having root children `1` (a rooted $P_4$)
   and `5` (a rooted $K_{1,3}$) with identical 5-tuple signature `(4, 0, 0, 0, 0)`, proving both
   `[1, 5]` and `[5, 1]` satisfy `IsCanonicallyOrderedAt 0`, yielding two distinct ordered trees
   under flat (a)–(d) alone (`counterexample_flat_a_to_d_not_unique`). Recursive canonical
   ordering via `OrderedTree` is formalized in `OrderedTree.lean`.
-/

public section

namespace Papers.arxiv_2510_22302

open SimpleGraph

namespace RootedTreeMultigraph

/-! ### 1. Section 3.1 Canonical Ordering Criteria (a)–(d) -/

section CanonicalOrdering

variable {V W : Type*}

/-- The 5-tuple canonical ordering signature $(v(P_v), s(P_v), e(P_v), e(uv), s(v))$ of a vertex
`v` relative to a parent `u` in `P`, encoding criteria (a)–(d) of Section 3.1. -/
noncomputable def childSignature (P : RootedTreeMultigraph V) [Fintype V] (u v : V) :
    ChildSignature where
  vertices := P.descendantVertexCount v
  selfLoops := P.descendantSelfLoops v
  multEdges := P.descendantMultEdges v
  parentEdgeMult := P.edgeMult s(u, v)
  childSelfLoops := P.selfLoops v

@[simp, grind =]
theorem childSignature_vertices (P : RootedTreeMultigraph V) [Fintype V] (u v : V) :
    (P.childSignature u v).vertices = P.descendantVertexCount v := by
  unfold childSignature; rfl

@[simp, grind =]
theorem childSignature_selfLoops (P : RootedTreeMultigraph V) [Fintype V] (u v : V) :
    (P.childSignature u v).selfLoops = P.descendantSelfLoops v := by
  unfold childSignature; rfl

@[simp, grind =]
theorem childSignature_multEdges (P : RootedTreeMultigraph V) [Fintype V] (u v : V) :
    (P.childSignature u v).multEdges = P.descendantMultEdges v := by
  unfold childSignature; rfl

@[simp, grind =]
theorem childSignature_parentEdgeMult (P : RootedTreeMultigraph V) [Fintype V] (u v : V) :
    (P.childSignature u v).parentEdgeMult = P.edgeMult s(u, v) := by
  unfold childSignature; rfl

@[simp, grind =]
theorem childSignature_childSelfLoops (P : RootedTreeMultigraph V) [Fintype V] (u v : V) :
    (P.childSignature u v).childSelfLoops = P.selfLoops v := by
  unfold childSignature; rfl

theorem childSignature_root_parentEdgeMult (P : RootedTreeMultigraph V) [Fintype V] (v : V) :
    (P.childSignature P.root v).parentEdgeMult = P.rootEdgeMult v := by
  rw [childSignature_parentEdgeMult, P.rootEdgeMult_def]

/-- Explicit cascade characterization of `P.childSignature u v₁ < P.childSignature u v₂` matching
criteria (a)–(d) of Section 3.1. -/
theorem childSignature_lt_iff (P : RootedTreeMultigraph V) [Fintype V] (u v₁ v₂ : V) :
    P.childSignature u v₁ < P.childSignature u v₂ ↔
      P.descendantVertexCount v₁ < P.descendantVertexCount v₂ ∨
        (P.descendantVertexCount v₁ = P.descendantVertexCount v₂ ∧
          (P.descendantSelfLoops v₁ < P.descendantSelfLoops v₂ ∨
            (P.descendantSelfLoops v₁ = P.descendantSelfLoops v₂ ∧
              (P.descendantMultEdges v₁ < P.descendantMultEdges v₂ ∨
                (P.descendantMultEdges v₁ = P.descendantMultEdges v₂ ∧
                  (P.edgeMult s(u, v₁) < P.edgeMult s(u, v₂) ∨
                    (P.edgeMult s(u, v₁) = P.edgeMult s(u, v₂) ∧
                      P.selfLoops v₁ < P.selfLoops v₂))))))) :=
  ChildSignature.lt_iff _ _

/-- Explicit cascade characterization of `P.childSignature u v₁ ≤ P.childSignature u v₂` matching
criteria (a)–(d) of Section 3.1. -/
theorem childSignature_le_iff (P : RootedTreeMultigraph V) [Fintype V] (u v₁ v₂ : V) :
    P.childSignature u v₁ ≤ P.childSignature u v₂ ↔
      P.childSignature u v₁ < P.childSignature u v₂ ∨
        P.childSignature u v₁ = P.childSignature u v₂ :=
  le_iff_lt_or_eq

namespace Iso

variable {P : RootedTreeMultigraph V} {Q : RootedTreeMultigraph W}

/-- Rooted multigraph isomorphisms preserve the 5-tuple canonical child signature
$(v(P_v), s(P_v), e(P_v), e(uv), s(v))$. -/
@[simp, grind =]
theorem childSignature_eq [Fintype V] [Fintype W] (e : P.Iso Q) (u v : V) :
    Q.childSignature (e u) (e v) = P.childSignature u v :=
  ChildSignature.ext (e.descendantVertexCount_eq v) (e.descendantSelfLoops_eq v)
    (e.descendantMultEdges_eq v) (e.map_edgeMult u v) (e.map_selfLoops v)

end Iso

/-- A list `L : List V` is a canonical left-to-right ordering of the children of `u` in `P` under
Section 3.1 criteria (a)–(d) if `L` enumerates the children of `u` without repetition in
non-increasing order of `P.childSignature u`. -/
def IsCanonicallyOrderedAt (P : RootedTreeMultigraph V) [Fintype V] (u : V) (L : List V) : Prop :=
  L.Nodup ∧
    (∀ v : V, v ∈ L ↔ P.IsChild u v) ∧
    L.Pairwise (fun v₁ v₂ ↦ P.childSignature u v₂ ≤ P.childSignature u v₁)

theorem isCanonicallyOrderedAt_def (P : RootedTreeMultigraph V) [Fintype V] (u : V) (L : List V) :
    P.IsCanonicallyOrderedAt u L ↔
      L.Nodup ∧
        (∀ v : V, v ∈ L ↔ P.IsChild u v) ∧
        L.Pairwise (fun v₁ v₂ ↦ P.childSignature u v₂ ≤ P.childSignature u v₁) :=
  Iff.rfl

/-- The finite set of children of `u` in a finite rooted tree-like multigraph `P`. -/
noncomputable def childrenFinset (P : RootedTreeMultigraph V) [Fintype V] (u : V) : Finset V := by
  classical exact Finset.univ.filter (P.IsChild u)

@[simp, grind =]
theorem mem_childrenFinset_iff (P : RootedTreeMultigraph V) [Fintype V] {u v : V} :
    v ∈ P.childrenFinset u ↔ P.IsChild u v := by
  classical change v ∈ Finset.univ.filter (P.IsChild u) ↔ P.IsChild u v; simp

@[simp]
theorem childrenFinset_root (P : RootedTreeMultigraph V) [Fintype V] :
    P.childrenFinset P.root = P.rootNeighbors := by
  ext v; rw [mem_childrenFinset_iff, mem_rootNeighbors_iff_isChild]

/-- The canonically ordered (non-increasing) list of 5-tuple child signatures of the children of `u`
in `P` according to criteria (a)–(d) of Section 3.1. -/
noncomputable def canonicalChildSignatures (P : RootedTreeMultigraph V) [Fintype V] (u : V) :
    List ChildSignature :=
  (Multiset.sort ((P.childrenFinset u).val.map (P.childSignature u)) (· ≤ ·)).reverse

/-- The canonical child-signature sequence `P.canonicalChildSignatures u` is sorted in
non-increasing order. -/
theorem pairwise_canonicalChildSignatures (P : RootedTreeMultigraph V) [Fintype V] (u : V) :
    (P.canonicalChildSignatures u).Pairwise (fun s₁ s₂ ↦ s₂ ≤ s₁) := by
  unfold canonicalChildSignatures
  rw [List.pairwise_reverse]; exact Multiset.pairwise_sort _ (· ≤ ·)

/-- The underlying multiset of `P.canonicalChildSignatures u` is the multiset of child signatures
of `u`. -/
theorem coe_canonicalChildSignatures (P : RootedTreeMultigraph V) [Fintype V] (u : V) :
    (P.canonicalChildSignatures u : Multiset ChildSignature) =
      (P.childrenFinset u).val.map (P.childSignature u) := by
  unfold canonicalChildSignatures; rw [Multiset.coe_reverse, Multiset.sort_eq]

/-- Every vertex `u` of a finite rooted tree-like multigraph `P` admits a left-to-right child
ordering satisfying Section 3.1 criteria (a)–(d). -/
theorem exists_isCanonicallyOrderedAt (P : RootedTreeMultigraph V) [Fintype V] (u : V) :
    ∃ L : List V, P.IsCanonicallyOrderedAt u L := by
  classical
  let le (v₁ v₂ : V) : Bool := decide (P.childSignature u v₂ ≤ P.childSignature u v₁)
  let L : List V := ((P.childrenFinset u).toList).mergeSort le
  have hperm : L.Perm (P.childrenFinset u).toList :=
    List.mergeSort_perm ((P.childrenFinset u).toList) le
  refine ⟨L, hperm.nodup_iff.mpr (Finset.nodup_toList _), fun v ↦ ?_, ?_⟩
  · rw [hperm.mem_iff, Finset.mem_toList, P.mem_childrenFinset_iff]
  · have htrans : ∀ a b c : V, le a b = true → le b c = true → le a c = true := by
      intro a b c hab hbc
      simp only [le, decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hbc hab
    have htotal : ∀ a b : V, (le a b || le b a) = true := by
      intro a b
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
    have hpw := List.pairwise_mergeSort htrans htotal ((P.childrenFinset u).toList)
    exact hpw.imp fun h ↦ of_decide_eq_true h

/-- Any canonical child ordering `L` at `u` induces the unique non-increasing child-signature list
`P.canonicalChildSignatures u`. -/
theorem map_childSignature_eq_canonicalChildSignatures (P : RootedTreeMultigraph V) [Fintype V]
    {u : V} {L : List V} (hL : P.IsCanonicallyOrderedAt u L) :
    L.map (P.childSignature u) = P.canonicalChildSignatures u := by
  rcases hL with ⟨hnodup, hmem, hpw⟩
  have hperm_L : L.Perm (P.childrenFinset u).toList :=
    (List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)).mpr fun v ↦ by
      rw [Finset.mem_toList, P.mem_childrenFinset_iff]
      exact hmem v
  have hperm_map : (L.map (P.childSignature u)).Perm (P.canonicalChildSignatures u) := by
    refine (hperm_L.map (P.childSignature u)).trans ?_
    apply Multiset.coe_eq_coe.mp
    rw [P.coe_canonicalChildSignatures u, ← Multiset.map_coe, Finset.coe_toList]
  have hpw_L : (L.map (P.childSignature u)).reverse.Pairwise (· ≤ ·) := by
    rw [List.pairwise_reverse]
    exact List.Pairwise.map (P.childSignature u) (fun _ _ h ↦ h) hpw
  have hpw_can : (P.canonicalChildSignatures u).reverse.Pairwise (· ≤ ·) := by
    rw [List.pairwise_reverse]
    exact P.pairwise_canonicalChildSignatures u
  have hperm_rev :
      (L.map (P.childSignature u)).reverse.Perm (P.canonicalChildSignatures u).reverse :=
    (List.reverse_perm _).trans (hperm_map.trans (List.reverse_perm _).symm)
  exact List.reverse_injective (hperm_rev.eq_of_pairwise' hpw_L hpw_can)

/-- Rooted multigraph isomorphisms preserve the canonical non-increasing child-signature sequence
at every vertex. -/
@[simp, grind =]
theorem Iso.canonicalChildSignatures_eq {P : RootedTreeMultigraph V} {Q : RootedTreeMultigraph W}
    [Fintype V] [Fintype W] (e : P.Iso Q) (u : V) :
    Q.canonicalChildSignatures (e u) = P.canonicalChildSignatures u := by
  obtain ⟨L, hnodup, hmem, hpw⟩ := P.exists_isCanonicallyOrderedAt u
  have hL_Q : Q.IsCanonicallyOrderedAt (e u) (L.map e) := by
    refine ⟨hnodup.map (EquivLike.injective e), fun w ↦ ?_, ?_⟩
    · rw [List.mem_map]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact e.map_isChild_iff.mpr ((hmem v).mp hv)
      · intro hw
        refine ⟨e.symm w, (hmem (e.symm w)).mpr ?_, e.apply_symm_apply w⟩
        exact e.map_isChild_iff.mp (by rwa [e.apply_symm_apply])
    · rw [List.pairwise_map]
      refine hpw.imp fun {v₁ v₂} hle ↦ ?_
      simpa only [e.childSignature_eq] using hle
  rw [← Q.map_childSignature_eq_canonicalChildSignatures hL_Q,
    ← P.map_childSignature_eq_canonicalChildSignatures ⟨hnodup, hmem, hpw⟩, List.map_map]
  refine List.map_congr_left fun v _ ↦ ?_
  exact e.childSignature_eq u v

/-- Rooted multigraph isomorphisms preserve the canonical non-increasing child-signature sequence
at the root. -/
theorem Iso.canonicalChildSignatures_root_eq {P : RootedTreeMultigraph V}
    {Q : RootedTreeMultigraph W} [Fintype V] [Fintype W] (e : P.Iso Q) :
    Q.canonicalChildSignatures Q.root = P.canonicalChildSignatures P.root := by
  rw [← e.map_root, e.canonicalChildSignatures_eq]

end CanonicalOrdering

/-! ### 2. Non-Uniqueness Counterexample for Flat Criteria (a)–(d) Alone (Line 103) -/

section TieBreakingCounterexample

private def tieBreakParentFin9 (v : Fin 9) : Fin 9 :=
  ![0, 0, 1, 2, 3, 0, 5, 5, 5] v

private lemma tieBreakParentFin9_lt {v : Fin 9} (hv : v ≠ 0) :
    tieBreakParentFin9 v < v := by
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by
    fin_cases v <;> decide
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hv
  all_goals decide

private def tieBreakGraphFin9 : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧ (tieBreakParentFin9 u = v ∨ tieBreakParentFin9 v = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel tieBreakGraphFin9.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (tieBreakParentFin9 u = v ∨ tieBreakParentFin9 v = u)))

private lemma isTree_tieBreakGraphFin9 : tieBreakGraphFin9.IsTree := by
  rw [isTree_iff_connected_and_card]
  have hreach : ∀ v : Fin 9, tieBreakGraphFin9.Reachable 0 v := by
    intro v
    obtain ⟨k, hk⟩ : ∃ k : ℕ, v.val = k := ⟨v.val, rfl⟩
    induction k using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      by_cases hv : v = 0
      · subst hv; exact Reachable.refl 0
      · have hlt : tieBreakParentFin9 v < v := tieBreakParentFin9_lt hv
        have hr : tieBreakGraphFin9.Reachable 0 (tieBreakParentFin9 v) :=
          ih (tieBreakParentFin9 v).val (hk ▸ hlt) (tieBreakParentFin9 v) rfl
        exact hr.trans (Adj.reachable ⟨Fin.ne_of_lt hlt, Or.inr rfl⟩)
  refine ⟨{ preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨0⟩ }, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card]
  decide

/-- A 9-vertex simple rooted tree whose root `0` has two children `1` (a rooted $P_4$ branch
`1-2-3-4`) and `5` (a rooted $K_{1,3}$ branch `5-{6,7,8}`), with zero self-loops and zero multiple
edges. Both branches share the exact same 5-tuple signature `(4, 0, 0, 0, 0)` under Section 3.1
criteria (a)–(d), so flat criteria (a)–(d) alone permit two distinct non-isomorphic ordered tree
arrangements `[1, 5]` and `[5, 1]`. -/
def tieBreakMultigraphFin9 : RootedTreeMultigraph (Fin 9) where
  graph := tieBreakGraphFin9
  isTree := isTree_tieBreakGraphFin9
  root := 0
  selfLoops _ := 0
  edgeMult _ := 0
  edgeMult_eq_zero_of_not_adj _ _ _ := rfl

private lemma tieBreakMultigraphFin9_graph : tieBreakMultigraphFin9.graph = tieBreakGraphFin9 := rfl

private lemma tieBreakMultigraphFin9_root : tieBreakMultigraphFin9.root = 0 := rfl

private lemma tieBreak_isAncestor_iff (u v : Fin 9) :
    tieBreakMultigraphFin9.isTree.IsAncestor 0 u v ↔
      u = 0 ∨ u = v ∨
        (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨ (u = 2 ∧ (v = 3 ∨ v = 4)) ∨ (u = 3 ∧ v = 4) ∨
        (u = 5 ∧ (v = 6 ∨ v = 7 ∨ v = 8)) := by
  change u ∈ (isTree_tieBreakGraphFin9.uniquePath 0 v).support ↔ _
  have e01 : tieBreakGraphFin9.Adj 0 1 := by decide
  have e12 : tieBreakGraphFin9.Adj 1 2 := by decide
  have e23 : tieBreakGraphFin9.Adj 2 3 := by decide
  have e34 : tieBreakGraphFin9.Adj 3 4 := by decide
  have e05 : tieBreakGraphFin9.Adj 0 5 := by decide
  have e56 : tieBreakGraphFin9.Adj 5 6 := by decide
  have e57 : tieBreakGraphFin9.Adj 5 7 := by decide
  have e58 : tieBreakGraphFin9.Adj 5 8 := by decide
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by
    fin_cases v <;> decide
  have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 := by
    fin_cases u <;> decide
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [isTree_tieBreakGraphFin9.uniquePath_self]
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hp : (Walk.cons e01 .nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp)
    rw [← isTree_tieBreakGraphFin9.uniquePath_eq_of_isPath hp]
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hp : (Walk.cons e01 (Walk.cons e12 .nil)).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) (by simp)
    rw [← isTree_tieBreakGraphFin9.uniquePath_eq_of_isPath hp]
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hp : (Walk.cons e01 (Walk.cons e12 (Walk.cons e23 .nil))).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp))
        (by simp)) (by simp)
    rw [← isTree_tieBreakGraphFin9.uniquePath_eq_of_isPath hp]
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hp : (Walk.cons e01 (Walk.cons e12 (Walk.cons e23 (Walk.cons e34 .nil)))).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons
        Walk.IsPath.nil (by simp)) (by simp)) (by simp)) (by simp)
    rw [← isTree_tieBreakGraphFin9.uniquePath_eq_of_isPath hp]
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hp : (Walk.cons e05 .nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp)
    rw [← isTree_tieBreakGraphFin9.uniquePath_eq_of_isPath hp]
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hp : (Walk.cons e05 (Walk.cons e56 .nil)).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) (by simp)
    rw [← isTree_tieBreakGraphFin9.uniquePath_eq_of_isPath hp]
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hp : (Walk.cons e05 (Walk.cons e57 .nil)).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) (by simp)
    rw [← isTree_tieBreakGraphFin9.uniquePath_eq_of_isPath hp]
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hp : (Walk.cons e05 (Walk.cons e58 .nil)).IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) (by simp)
    rw [← isTree_tieBreakGraphFin9.uniquePath_eq_of_isPath hp]
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma tieBreak_childSig_one :
    tieBreakMultigraphFin9.childSignature 0 1 = ⟨4, 0, 0, 0, 0⟩ := by
  have hv : tieBreakMultigraphFin9.descendantVertexCount 1 = 4 := by
    classical
    rw [← tieBreakMultigraphFin9.descendantSubgraph_vertexCount 1, vertexCount_def,
      tieBreakMultigraphFin9_root]
    have hcard :
        Fintype.card (tieBreakMultigraphFin9.isTree.sector 0 1) =
          (Finset.univ.filter fun v : Fin 9 ↦
            (1 : Fin 9) = 0 ∨ (1 : Fin 9) = v ∨
              ((1 : Fin 9) = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
              ((1 : Fin 9) = 2 ∧ (v = 3 ∨ v = 4)) ∨
              ((1 : Fin 9) = 3 ∧ v = 4) ∨
              ((1 : Fin 9) = 5 ∧ (v = 6 ∨ v = 7 ∨ v = 8))).card := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
      rw [IsTree.mem_sector_iff, tieBreak_isAncestor_iff]
    rw [hcard]; decide
  have hs : tieBreakMultigraphFin9.descendantSelfLoops 1 = 0 := by
    classical
    rw [← tieBreakMultigraphFin9.descendantSubgraph_totalSelfLoops 1, totalSelfLoops_def]
    exact Finset.sum_eq_zero fun _ _ ↦ rfl
  have hm : tieBreakMultigraphFin9.descendantMultEdges 1 = 0 := by
    classical
    rw [← tieBreakMultigraphFin9.descendantSubgraph_totalMultEdges 1, totalMultEdges_def]
    exact Finset.sum_eq_zero fun z _ ↦ by induction z using Sym2.ind; rfl
  exact ChildSignature.ext hv hs hm rfl rfl

private lemma tieBreak_childSig_five :
    tieBreakMultigraphFin9.childSignature 0 5 = ⟨4, 0, 0, 0, 0⟩ := by
  have hv : tieBreakMultigraphFin9.descendantVertexCount 5 = 4 := by
    classical
    rw [← tieBreakMultigraphFin9.descendantSubgraph_vertexCount 5, vertexCount_def,
      tieBreakMultigraphFin9_root]
    have hcard :
        Fintype.card (tieBreakMultigraphFin9.isTree.sector 0 5) =
          (Finset.univ.filter fun v : Fin 9 ↦
            (5 : Fin 9) = 0 ∨ (5 : Fin 9) = v ∨
              ((5 : Fin 9) = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
              ((5 : Fin 9) = 2 ∧ (v = 3 ∨ v = 4)) ∨
              ((5 : Fin 9) = 3 ∧ v = 4) ∨
              ((5 : Fin 9) = 5 ∧ (v = 6 ∨ v = 7 ∨ v = 8))).card := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
      rw [IsTree.mem_sector_iff, tieBreak_isAncestor_iff]
    rw [hcard]; decide
  have hs : tieBreakMultigraphFin9.descendantSelfLoops 5 = 0 := by
    classical
    rw [← tieBreakMultigraphFin9.descendantSubgraph_totalSelfLoops 5, totalSelfLoops_def]
    exact Finset.sum_eq_zero fun _ _ ↦ rfl
  have hm : tieBreakMultigraphFin9.descendantMultEdges 5 = 0 := by
    classical
    rw [← tieBreakMultigraphFin9.descendantSubgraph_totalMultEdges 5, totalMultEdges_def]
    exact Finset.sum_eq_zero fun z _ ↦ by induction z using Sym2.ind; rfl
  exact ChildSignature.ext hv hs hm rfl rfl

/-- **Refutation of Section 3.1 line 103 uniqueness under flat criteria (a)–(d) alone**:
in `tieBreakMultigraphFin9`, both `[1, 5]` and `[5, 1]` satisfy `IsCanonicallyOrderedAt 0`
because both branches share signature `(4, 0, 0, 0, 0)`, yet the two descendant subgraphs at `1`
($P_4$) and `5` ($K_{1,3}$) are non-isomorphic. Hence criteria (a)–(d) alone require an additional
recursive canonical tie-breaker (formalized via `OrderedTree`). -/
theorem counterexample_flat_a_to_d_not_unique :
    tieBreakMultigraphFin9.IsCanonicallyOrderedAt 0 [1, 5] ∧
      tieBreakMultigraphFin9.IsCanonicallyOrderedAt 0 [5, 1] ∧
      ¬Nonempty ((tieBreakMultigraphFin9.descendantSubgraph 1).Iso
        (tieBreakMultigraphFin9.descendantSubgraph 5)) := by
  have hmem : ∀ v : Fin 9, (v = 1 ∨ v = 5) ↔ tieBreakMultigraphFin9.IsChild 0 v := by
    intro v
    rw [tieBreakMultigraphFin9.isChild_def, IsTree.isChild_def, tieBreakMultigraphFin9_root,
      and_iff_left (tieBreakMultigraphFin9.isTree.isAncestor_root 0 v),
      tieBreakMultigraphFin9_graph]
    fin_cases v <;> decide
  have h1 : tieBreakMultigraphFin9.IsCanonicallyOrderedAt 0 [1, 5] := by
    refine ⟨by decide, fun v ↦ ?_, ?_⟩
    · simpa only [List.mem_cons, List.not_mem_nil, or_false] using hmem v
    · simp [tieBreak_childSig_one, tieBreak_childSig_five]
  have h2 : tieBreakMultigraphFin9.IsCanonicallyOrderedAt 0 [5, 1] := by
    refine ⟨by decide, fun v ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rw [or_comm]; exact hmem v
    · simp [tieBreak_childSig_one, tieBreak_childSig_five]
  refine ⟨h1, h2, fun ⟨e⟩ ↦ ?_⟩
  classical
  have h2_mem : (2 : Fin 9) ∈ tieBreakMultigraphFin9.isTree.sector 0 1 := by
    rw [IsTree.mem_sector_iff, tieBreak_isAncestor_iff]; decide
  have hdeg1 : (tieBreakMultigraphFin9.descendantSubgraph 1).graph.degree
      (tieBreakMultigraphFin9.descendantSubgraph 1).root = 1 := by
    have hnb1 : (tieBreakMultigraphFin9.descendantSubgraph 1).graph.neighborFinset
        (tieBreakMultigraphFin9.descendantSubgraph 1).root = {⟨2, h2_mem⟩} := by
      ext w
      rw [mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
      have hw : tieBreakMultigraphFin9.isTree.IsAncestor 0 1 w.1 := by
        rw [← tieBreakMultigraphFin9_root]
        exact (tieBreakMultigraphFin9.isTree.mem_sector_iff).mp w.2
      rw [tieBreak_isAncestor_iff] at hw
      change tieBreakGraphFin9.Adj 1 w.1 ↔ w.1 = 2
      rcases hw with h0 | h1w | ⟨_, h2 | h3 | h4⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h5, _⟩
      · exact absurd h0 (by decide)
      · rw [← h1w]; exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      · rw [h2]; exact ⟨fun _ ↦ rfl, fun _ ↦ by decide⟩
      · rw [h3]; exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      · rw [h4]; exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      · exact absurd h2 (by decide)
      · exact absurd h3 (by decide)
      · exact absurd h5 (by decide)
    rw [← card_neighborFinset_eq_degree, hnb1, Finset.card_singleton]
  have hdeg5 : (tieBreakMultigraphFin9.descendantSubgraph 5).graph.degree
      (tieBreakMultigraphFin9.descendantSubgraph 5).root = 3 := by
    have h6 : (6 : Fin 9) ∈ tieBreakMultigraphFin9.isTree.sector 0 5 := by
      rw [IsTree.mem_sector_iff, tieBreak_isAncestor_iff]; decide
    have h7 : (7 : Fin 9) ∈ tieBreakMultigraphFin9.isTree.sector 0 5 := by
      rw [IsTree.mem_sector_iff, tieBreak_isAncestor_iff]; decide
    have h8 : (8 : Fin 9) ∈ tieBreakMultigraphFin9.isTree.sector 0 5 := by
      rw [IsTree.mem_sector_iff, tieBreak_isAncestor_iff]; decide
    have hnb5 : (tieBreakMultigraphFin9.descendantSubgraph 5).graph.neighborFinset
        (tieBreakMultigraphFin9.descendantSubgraph 5).root =
        {⟨6, h6⟩, ⟨7, h7⟩, ⟨8, h8⟩} := by
      ext w
      rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
      have hw : tieBreakMultigraphFin9.isTree.IsAncestor 0 5 w.1 := by
        rw [← tieBreakMultigraphFin9_root]
        exact (tieBreakMultigraphFin9.isTree.mem_sector_iff).mp w.2
      rw [tieBreak_isAncestor_iff] at hw
      change tieBreakGraphFin9.Adj 5 w.1 ↔ w.1 = 6 ∨ w.1 = 7 ∨ w.1 = 8
      rcases hw with h0 | h5w | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, h6' | h7' | h8'⟩
      · exact absurd h0 (by decide)
      · rw [← h5w]; exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
      · exact absurd h3 (by decide)
      · rw [h6']; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by decide⟩
      · rw [h7']; exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ by decide⟩
      · rw [h8']; exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ by decide⟩
    rw [← card_neighborFinset_eq_degree, hnb5]
    rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Subtype.ext_iff]), Finset.card_singleton]
  have hdeg_eq : (tieBreakMultigraphFin9.descendantSubgraph 1).graph.degree
      (tieBreakMultigraphFin9.descendantSubgraph 1).root =
      (tieBreakMultigraphFin9.descendantSubgraph 5).graph.degree
      (tieBreakMultigraphFin9.descendantSubgraph 5).root := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      ← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by
          rw [mem_neighborFinset] at hx ⊢
          rw [← e.map_root, e.map_adj_iff]
          exact hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
          rw [mem_neighborFinset] at hy ⊢
          rw [← e.map_adj_iff, e.apply_symm_apply, e.map_root]
          exact hy⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  omega

end TieBreakingCounterexample

end RootedTreeMultigraph

end Papers.arxiv_2510_22302
