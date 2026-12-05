module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco D'Elia, Irene Finocchi, Maurizio
   Patrignani, "Engineering Algorithms for $\ell$-Isolated Maximal Clique Enumeration",
   arXiv:2511.03525, https://arxiv.org/abs/2511.03525. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2511_03525.Defs

/-!
# Algorithm 1 (Tomita–Tanaka–Takahashi) and Its Search Tree $\mathcal{T}_G$

This module formalizes Algorithm 1 (`alg:bk`, `TomitaTanakaTakahashi` / `ProcMCE`) and its
recursive search tree $\mathcal{T}_G$ from Section 2.2 (`ss:mce`, `main.tex:225-362`) of
M. D'Elia, I. Finocchi, and M. Patrignani, *Engineering Algorithms for $\ell$-Isolated Maximal
Clique Enumeration* (`arXiv:2511.03525`).

## Main definitions

* `Papers.arxiv_2511_03525.commonNeighbors`: the set of vertices adjacent to every vertex of
  a candidate clique $C$.
* `Papers.arxiv_2511_03525.ProcMCEInv`: the recursive invariant of `ProcMCE(C, P, X)`.
* `Papers.arxiv_2511_03525.IsTomitaPivot`: a pivot vertex $v_p \in P \cup X$ maximizing
  $|N(v_p) \cap P|$ (line 9 of Algorithm 1).
* `Papers.arxiv_2511_03525.SearchTree`, `Papers.arxiv_2511_03525.IsSubtree`,
  `Papers.arxiv_2511_03525.IsEnumeratedLeaf`,
  `Papers.arxiv_2511_03525.SearchTree.enumeratedCliques`:
  the recursive search tree carrier and its leaves / yielded cliques.
* `Papers.arxiv_2511_03525.IsTomitaTree`, `Papers.arxiv_2511_03525.IsTomitaRootTree`:
  inductive characterization of all valid execution trees $\mathcal{T}_G$ of Algorithm 1 under
  arbitrary pivot tie-breaking and loop iteration order.
* `Papers.arxiv_2511_03525.tomitaTree`, `Papers.arxiv_2511_03525.tomitaRootTree`:
  computable deterministic instantiation of Algorithm 1 on any `[LinearOrder V]`.

## Main results

* `Papers.arxiv_2511_03525.IsTomitaTree.inv_of_isSubtree`: preservation of `ProcMCEInv` at
  every node of $\mathcal{T}_G$.
* `Papers.arxiv_2511_03525.IsTomitaTree.mem_enumeratedCliques_iff` and
  `Papers.arxiv_2511_03525.IsTomitaTree.enumeratedCliques_nodup`: subtree exactness and
  duplicate-freeness of `ProcMCE(C, P, X)`.
* `Papers.arxiv_2511_03525.IsTomitaRootTree.correct`: full correctness of Algorithm 1 —
  every valid execution tree enumerates the exact set of all maximal cliques of $G$ with no
  duplicates.
* `Papers.arxiv_2511_03525.isTomitaRootTree_tomitaRootTree`: soundness of the computable
  construction `tomitaRootTree`.
-/

public section

open Finset

namespace Papers.arxiv_2511_03525

section Invariant

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of vertices in `G` adjacent to every vertex of `C`. -/
def commonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Finset V :=
  Finset.univ.filter fun u ↦ ∀ c ∈ C, G.Adj c u

/-- Membership characterization of `commonNeighbors`. -/
theorem mem_commonNeighbors_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} {u : V} :
    u ∈ commonNeighbors G C ↔ ∀ c ∈ C, G.Adj c u := by
  simp [commonNeighbors]

/-- The common neighbors of the empty set are all vertices of `G`. -/
@[simp]
theorem commonNeighbors_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    commonNeighbors G ∅ = Finset.univ := by
  ext u
  simp [mem_commonNeighbors_iff]

/-- Inserting a vertex `v` into `C` intersects the common neighbors with `G.neighborFinset v`. -/
theorem commonNeighbors_insert (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (C : Finset V) :
    commonNeighbors G (insert v C) = commonNeighbors G C ∩ G.neighborFinset v := by
  ext u
  simp only [mem_commonNeighbors_iff, Finset.mem_insert, Finset.mem_inter,
    SimpleGraph.mem_neighborFinset]
  constructor
  · intro h
    exact ⟨fun c hc ↦ h c (Or.inr hc), h v (Or.inl rfl)⟩
  · rintro ⟨hC, hv⟩ c (rfl | hc)
    · exact hv
    · exact hC c hc

/-- A vertex subset `C` is disjoint from its common neighbors by looplessness of `G`. -/
theorem disjoint_commonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    Disjoint C (commonNeighbors G C) := by
  rw [Finset.disjoint_left]
  intro v hvC hvN
  exact G.loopless.irrefl v (mem_commonNeighbors_iff.mp hvN v hvC)

/-- A finite clique `C` is maximal if and only if it has no common neighbors. -/
theorem isMaximalClique_iff_commonNeighbors_eq_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) :
    IsMaximalClique G C ↔ G.IsClique (C : Set V) ∧ commonNeighbors G C = ∅ := by
  rw [isMaximalClique_iff, Finset.eq_empty_iff_forall_notMem]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmax v hv
    have hvC : v ∉ C := fun hvmem ↦
      G.loopless.irrefl v (mem_commonNeighbors_iff.mp hv v hvmem)
    obtain ⟨u, huC, hnadj⟩ := hmax v hvC
    exact hnadj (mem_commonNeighbors_iff.mp hv u huC).symm
  · intro hemp v _
    have hnot : v ∉ commonNeighbors G C := hemp v
    rw [mem_commonNeighbors_iff] at hnot
    push Not at hnot
    obtain ⟨u, huC, hnadj⟩ := hnot
    exact ⟨u, huC, fun hadj ↦ hnadj hadj.symm⟩

/-- The recursive invariant of `ProcMCE(C, P, X)` in Algorithm 1 (`main.tex:239`):
`C` is a clique, `P` and `X` are disjoint, and `P ∪ X` consists precisely of all vertices
adjacent to every vertex of `C`. -/
structure ProcMCEInv (G : SimpleGraph V) [DecidableRel G.Adj]
    (C P X : Finset V) : Prop where
  /-- The candidate set `C` is a clique in `G`. -/
  isClique : G.IsClique (C : Set V)
  /-- The perspective set `P` and excluded set `X` are disjoint. -/
  disjoint_PX : Disjoint P X
  /-- Together `P` and `X` form the exact common neighborhood of `C`. -/
  union_eq_commonNeighbors : P ∪ X = commonNeighbors G C

/-- The initial call `ProcMCE(∅, V, ∅)` satisfies `ProcMCEInv`. -/
theorem ProcMCEInv.init (G : SimpleGraph V) [DecidableRel G.Adj] :
    ProcMCEInv G ∅ Finset.univ ∅ where
  isClique := by simp
  disjoint_PX := Finset.disjoint_empty_right _
  union_eq_commonNeighbors := by simp

/-- Every vertex in `P` is adjacent to every vertex in `C`. -/
theorem ProcMCEInv.adj_of_mem_P {G : SimpleGraph V} [DecidableRel G.Adj]
    {C P X : Finset V} (hinv : ProcMCEInv G C P X) {c p : V} (hc : c ∈ C) (hp : p ∈ P) :
    G.Adj c p := by
  have hmem : p ∈ commonNeighbors G C :=
    hinv.union_eq_commonNeighbors ▸ Finset.mem_union_left X hp
  exact mem_commonNeighbors_iff.mp hmem c hc

/-- Every vertex in `X` is adjacent to every vertex in `C`. -/
theorem ProcMCEInv.adj_of_mem_X {G : SimpleGraph V} [DecidableRel G.Adj]
    {C P X : Finset V} (hinv : ProcMCEInv G C P X) {c x : V} (hc : c ∈ C) (hx : x ∈ X) :
    G.Adj c x := by
  have hmem : x ∈ commonNeighbors G C :=
    hinv.union_eq_commonNeighbors ▸ Finset.mem_union_right P hx
  exact mem_commonNeighbors_iff.mp hmem c hc

/-- The candidate clique `C` is disjoint from the perspective set `P`. -/
theorem ProcMCEInv.disjoint_CP {G : SimpleGraph V} [DecidableRel G.Adj]
    {C P X : Finset V} (hinv : ProcMCEInv G C P X) :
    Disjoint C P := by
  rw [Finset.disjoint_left]
  intro c hcC hcP
  exact G.loopless.irrefl c (hinv.adj_of_mem_P hcC hcP)

/-- The candidate clique `C` is disjoint from the excluded set `X`. -/
theorem ProcMCEInv.disjoint_CX {G : SimpleGraph V} [DecidableRel G.Adj]
    {C P X : Finset V} (hinv : ProcMCEInv G C P X) :
    Disjoint C X := by
  rw [Finset.disjoint_left]
  intro c hcC hcX
  exact G.loopless.irrefl c (hinv.adj_of_mem_X hcC hcX)

/-- Extending `C` by any clique `T ⊆ P` yields a clique `C ∪ T` of `G` (`main.tex:371`). -/
theorem ProcMCEInv.isClique_union {G : SimpleGraph V} [DecidableRel G.Adj]
    {C P X T : Finset V} (hinv : ProcMCEInv G C P X) (hTP : T ⊆ P)
    (hTclq : G.IsClique (T : Set V)) :
    G.IsClique ((C ∪ T : Finset V) : Set V) := by
  intro x hx y hy hxy
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
  rcases hx with hxC | hxT <;> rcases hy with hyC | hyT
  · exact hinv.isClique hxC hyC hxy
  · exact hinv.adj_of_mem_P hxC (hTP hyT)
  · exact (hinv.adj_of_mem_P hyC (hTP hxT)).symm
  · exact hTclq hxT hyT hxy

/-- Preservation of `ProcMCEInv` across any recursive step of Algorithm 1. -/
theorem ProcMCEInv.step {G : SimpleGraph V} [DecidableRel G.Adj]
    {C P X S : Finset V} {v : V} (hinv : ProcMCEInv G C P X)
    (hSP : S ⊆ P) (hvP : v ∈ P) :
    ProcMCEInv G (insert v C) ((P \ S) ∩ G.neighborFinset v) ((X ∪ S) ∩ G.neighborFinset v) where
  isClique := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxC <;> rcases hy with rfl | hyC
    · exact (hxy rfl).elim
    · exact (hinv.adj_of_mem_P hyC hvP).symm
    · exact hinv.adj_of_mem_P hxC hvP
    · exact hinv.isClique hxC hyC hxy
  disjoint_PX := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hu1 hu2
    rcases hu2.1 with huX | huS
    · exact Finset.disjoint_left.mp hinv.disjoint_PX hu1.1.1 huX
    · exact hu1.1.2 huS
  union_eq_commonNeighbors := by
    rw [← Finset.union_inter_distrib_right, commonNeighbors_insert,
      ← hinv.union_eq_commonNeighbors]
    congr 1
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨huP, _⟩ | (huX | huS))
      · exact Or.inl huP
      · exact Or.inr huX
      · exact Or.inl (hSP huS)
    · rintro (huP | huX)
      · by_cases huS : u ∈ S
        · exact Or.inr (Or.inr huS)
        · exact Or.inl ⟨huP, huS⟩
      · exact Or.inr (Or.inl huX)

/-- For any clique `M` containing `C` under `ProcMCEInv G C P X`, `M ⊆ C ∪ P` is equivalent
to `Disjoint M X`. -/
theorem ProcMCEInv.subset_union_iff_disjoint_X {G : SimpleGraph V} [DecidableRel G.Adj]
    {C P X M : Finset V} (hinv : ProcMCEInv G C P X)
    (hMclq : G.IsClique (M : Set V)) (hCM : C ⊆ M) :
    M ⊆ C ∪ P ↔ Disjoint M X := by
  constructor
  · intro hsub
    rw [Finset.disjoint_left]
    intro u huM huX
    rcases Finset.mem_union.mp (hsub huM) with huC | huP
    · exact Finset.disjoint_left.mp hinv.disjoint_CX huC huX
    · exact Finset.disjoint_left.mp hinv.disjoint_PX huP huX
  · intro hdisj u huM
    by_cases huC : u ∈ C
    · exact Finset.mem_union_left P huC
    · have huN : u ∈ commonNeighbors G C := by
        rw [mem_commonNeighbors_iff]
        intro c hc
        have hne : c ≠ u := fun h ↦ huC (h ▸ hc)
        exact hMclq (hCM hc) huM hne
      rw [← hinv.union_eq_commonNeighbors, Finset.mem_union] at huN
      rcases huN with huP | huX
      · exact Finset.mem_union_right C huP
      · exact (Finset.disjoint_left.mp hdisj huM huX).elim

/-- A valid pivot vertex $v_p \in P \cup X$ of Algorithm 1 (line 9, `main.tex:279`): it belongs
to `P ∪ X` and maximizes $|N(v_p) \cap P|$. -/
def IsTomitaPivot (G : SimpleGraph V) [DecidableRel G.Adj]
    (P X : Finset V) (vp : V) : Prop :=
  vp ∈ P ∪ X ∧ ∀ u ∈ P ∪ X, #(G.neighborFinset u ∩ P) ≤ #(G.neighborFinset vp ∩ P)

/-- Unfolding characterization of `IsTomitaPivot`. -/
theorem isTomitaPivot_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (P X : Finset V) (vp : V) :
    IsTomitaPivot G P X vp ↔
      vp ∈ P ∪ X ∧ ∀ u ∈ P ∪ X, #(G.neighborFinset u ∩ P) ≤ #(G.neighborFinset vp ∩ P) := by
  rfl

/-- Pivot completeness lemma (`main.tex:242`): under `ProcMCEInv G C P X`, for any pivot
`vp ∈ P ∪ X` and any maximal clique `M` with `M ⊆ C ∪ P`, `M` contains at least one
vertex of `P \ N(vp)`. -/
theorem ProcMCEInv.exists_mem_sdiff_neighbor_of_maximal {G : SimpleGraph V} [DecidableRel G.Adj]
    {C P X M : Finset V} {vp : V} (hinv : ProcMCEInv G C P X)
    (hvp : vp ∈ P ∪ X) (hM : IsMaximalClique G M) (hMCP : M ⊆ C ∪ P) :
    ∃ v ∈ P \ G.neighborFinset vp, v ∈ M := by
  by_contra hnone
  push Not at hnone
  have hvp_not_M : vp ∉ M := by
    intro hvpM
    rcases Finset.mem_union.mp (hMCP hvpM) with hvpC | hvpP
    · have hvpN : vp ∈ commonNeighbors G C := hinv.union_eq_commonNeighbors ▸ hvp
      exact Finset.disjoint_left.mp (disjoint_commonNeighbors G C) hvpC hvpN
    · exact hnone vp (Finset.mem_sdiff.mpr ⟨hvpP, by simp⟩) hvpM
  obtain ⟨u, huM, hnadj⟩ := (isMaximalClique_iff.mp hM).2 vp hvp_not_M
  rcases Finset.mem_union.mp (hMCP huM) with huC | huP
  · have hvpN : vp ∈ commonNeighbors G C := hinv.union_eq_commonNeighbors ▸ hvp
    exact hnadj (mem_commonNeighbors_iff.mp hvpN u huC).symm
  · have hu_not_nbr : u ∉ G.neighborFinset vp := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hnadj
    exact hnone u (Finset.mem_sdiff.mpr ⟨huP, hu_not_nbr⟩) huM

end Invariant

section SearchTreeDefs

variable {V : Type*}

/-- A node/subtree of the recursive search tree $\mathcal{T}_G$ of Algorithm 1
(`main.tex:289`), labelled with a triple `(C, P, X)` and its list of recursive child calls. -/
inductive SearchTree (V : Type*) where
  /-- A search-tree node associated with candidate clique `C`, perspective set `P`, excluded
  set `X`, and recursive children `children`. -/
  | node (C P X : Finset V) (children : List (SearchTree V))

/-- The candidate clique `C` associated with the root of a search tree. -/
def SearchTree.rootC : SearchTree V → Finset V
  | .node C _ _ _ => C

/-- The perspective set `P` associated with the root of a search tree. -/
def SearchTree.rootP : SearchTree V → Finset V
  | .node _ P _ _ => P

/-- The excluded set `X` associated with the root of a search tree. -/
def SearchTree.rootX : SearchTree V → Finset V
  | .node _ _ X _ => X

/-- The list of direct child subtrees of the root of a search tree. -/
def SearchTree.children : SearchTree V → List (SearchTree V)
  | .node _ _ _ cs => cs

/-- Projection equation for `SearchTree.rootC`. -/
@[simp]
theorem SearchTree.rootC_node (C P X : Finset V) (cs : List (SearchTree V)) :
    (SearchTree.node C P X cs).rootC = C := by
  rfl

/-- Projection equation for `SearchTree.rootP`. -/
@[simp]
theorem SearchTree.rootP_node (C P X : Finset V) (cs : List (SearchTree V)) :
    (SearchTree.node C P X cs).rootP = P := by
  rfl

/-- Projection equation for `SearchTree.rootX`. -/
@[simp]
theorem SearchTree.rootX_node (C P X : Finset V) (cs : List (SearchTree V)) :
    (SearchTree.node C P X cs).rootX = X := by
  rfl

/-- Projection equation for `SearchTree.children`. -/
@[simp]
theorem SearchTree.children_node (C P X : Finset V) (cs : List (SearchTree V)) :
    (SearchTree.node C P X cs).children = cs := by
  rfl

/-- `IsSubtree r t` states that `r` is a node/subtree inside the search tree `t`. -/
inductive IsSubtree : SearchTree V → SearchTree V → Prop where
  /-- Every search tree is a subtree of itself. -/
  | refl (t : SearchTree V) : IsSubtree t t
  /-- A subtree of a direct child of `t` is a subtree of `t`. -/
  | child {r c t : SearchTree V} (hc : c ∈ t.children) (h : IsSubtree r c) : IsSubtree r t

/-- Transitivity of the subtree relation. -/
theorem IsSubtree.trans {r s t : SearchTree V} (hrs : IsSubtree r s) (hst : IsSubtree s t) :
    IsSubtree r t := by
  induction hst with
  | refl => exact hrs
  | child hc _ ih => exact IsSubtree.child hc ih

/-- A leaf of $\mathcal{T}_G$ that yields a maximal clique: `P = ∅`, `X = ∅`, and no children
(`main.tex:274-276, 289`). -/
def IsEnumeratedLeaf (t : SearchTree V) : Prop :=
  t.rootP = ∅ ∧ t.rootX = ∅ ∧ t.children = []

/-- Characterization of `IsEnumeratedLeaf`. -/
theorem isEnumeratedLeaf_iff (t : SearchTree V) :
    IsEnumeratedLeaf t ↔ t.rootP = ∅ ∧ t.rootX = ∅ ∧ t.children = [] := by
  rfl

/-- The list of all cliques yielded at enumerated leaves of a search tree. -/
def SearchTree.enumeratedCliques : SearchTree V → List (Finset V)
  | .node C P X cs =>
    if ¬ P.Nonempty ∧ ¬ X.Nonempty then [C] else cs.flatMap SearchTree.enumeratedCliques

/-- Equation lemma for `SearchTree.enumeratedCliques`. -/
theorem SearchTree.enumeratedCliques_node (C P X : Finset V) (cs : List (SearchTree V)) :
    (SearchTree.node C P X cs).enumeratedCliques =
      if ¬ P.Nonempty ∧ ¬ X.Nonempty then [C] else cs.flatMap SearchTree.enumeratedCliques := by
  rw [SearchTree.enumeratedCliques]

/-- Total number of nodes (recursive calls) in a search tree. -/
def SearchTree.nodeCount : SearchTree V → ℕ
  | .node _ _ _ cs => 1 + (cs.map SearchTree.nodeCount).sum

/-- Equation lemma for `SearchTree.nodeCount`. -/
theorem SearchTree.nodeCount_node (C P X : Finset V) (cs : List (SearchTree V)) :
    (SearchTree.node C P X cs).nodeCount = 1 + (cs.map SearchTree.nodeCount).sum := by
  rw [SearchTree.nodeCount]

end SearchTreeDefs

section TomitaTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Inductive specification of every valid search tree $\mathcal{T}_G$ produced by Algorithm 1
(`alg:bk`, `main.tex:266-289`), allowing arbitrary valid pivot selection and arbitrary loop
iteration order over `P \ N(v_p)`. -/
inductive IsTomitaTree (G : SimpleGraph V) [DecidableRel G.Adj] : SearchTree V → Prop where
  /-- Leaf call (`P = ∅`): yields `C` when `X = ∅`, otherwise terminates with no children. -/
  | leaf (C X : Finset V) :
      IsTomitaTree G (.node C ∅ X [])
  /-- Internal call (`P.Nonempty`): chooses a Tomita pivot `vp` and recurses on each vertex of
  `P \ N(vp)` in a duplicate-free list order `vs`, moving each processed vertex from `P` to
  `X`. -/
  | branch (C P X : Finset V) (hP : P.Nonempty) (vp : V) (hvp : IsTomitaPivot G P X vp)
      (vs : List V) (hnodup : vs.Nodup) (hvs : vs.toFinset = P \ G.neighborFinset vp)
      (cs : List (SearchTree V)) (hlen : cs.length = vs.length)
      (hroots : ∀ (i : ℕ) (hi : i < vs.length),
        let v := vs[i]
        let prev := (vs.take i).toFinset
        let ch := cs[i]'(hlen.symm ▸ hi)
        ch.rootC = insert v C ∧
        ch.rootP = (P \ prev) ∩ G.neighborFinset v ∧
        ch.rootX = (X ∪ prev) ∩ G.neighborFinset v)
      (hvalid : ∀ (i : ℕ) (hi : i < vs.length), IsTomitaTree G (cs[i]'(hlen.symm ▸ hi))) :
      IsTomitaTree G (.node C P X cs)

/-- A valid top-level search tree $\mathcal{T}_G$ of Algorithm 1 executed on `G`, rooted at
`(∅, V, ∅)` (`main.tex:272, 289`). -/
def IsTomitaRootTree (G : SimpleGraph V) [DecidableRel G.Adj] (t : SearchTree V) : Prop :=
  t.rootC = ∅ ∧ t.rootP = Finset.univ ∧ t.rootX = ∅ ∧ IsTomitaTree G t

/-- Unfolding characterization of `IsTomitaRootTree`. -/
theorem isTomitaRootTree_iff (G : SimpleGraph V) [DecidableRel G.Adj] (t : SearchTree V) :
    IsTomitaRootTree G t ↔
      t.rootC = ∅ ∧ t.rootP = Finset.univ ∧ t.rootX = ∅ ∧ IsTomitaTree G t := by
  rfl

/-- Every subtree of a valid Algorithm 1 tree is itself a valid Algorithm 1 tree. -/
theorem IsTomitaTree.of_isSubtree {G : SimpleGraph V} [DecidableRel G.Adj]
    {r t : SearchTree V} (ht : IsTomitaTree G t) (hsub : IsSubtree r t) :
    IsTomitaTree G r := by
  induction hsub with
  | refl => exact ht
  | child hc _ ih =>
    cases ht with
    | leaf C X => simp at hc
    | branch C P X hP vp hvp vs hnodup hvs cs hlen hroots hvalid =>
      simp only [SearchTree.children_node] at hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ih (hvalid i (hlen ▸ hi))

/-- Preservation of `ProcMCEInv` at every node/subtree of a valid Algorithm 1 search tree. -/
theorem IsTomitaTree.inv_of_isSubtree {G : SimpleGraph V} [DecidableRel G.Adj]
    {r t : SearchTree V} (ht : IsTomitaTree G t)
    (hinv : ProcMCEInv G t.rootC t.rootP t.rootX) (hsub : IsSubtree r t) :
    ProcMCEInv G r.rootC r.rootP r.rootX := by
  induction hsub with
  | refl => exact hinv
  | child hc _ ih =>
    cases ht with
    | leaf C X => simp at hc
    | branch C P X hP vp hvp vs hnodup hvs cs hlen hroots hvalid =>
      simp only [SearchTree.children_node] at hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hi' : i < vs.length := hlen ▸ hi
      obtain ⟨hC, hP', hX'⟩ := hroots i hi'
      have hprev_sub : (vs.take i).toFinset ⊆ P := by
        intro u hu
        have hu_mem : u ∈ vs := List.mem_of_mem_take (List.mem_toFinset.mp hu)
        have hu_sdiff : u ∈ P \ G.neighborFinset vp := hvs ▸ List.mem_toFinset.mpr hu_mem
        exact (Finset.mem_sdiff.mp hu_sdiff).1
      have hv_mem : vs[i] ∈ P := by
        have h1 : vs[i] ∈ P \ G.neighborFinset vp :=
          hvs ▸ List.mem_toFinset.mpr (List.getElem_mem hi')
        exact (Finset.mem_sdiff.mp h1).1
      have hch_inv : ProcMCEInv G cs[i].rootC cs[i].rootP cs[i].rootX := by
        rw [hC, hP', hX']
        exact hinv.step hprev_sub hv_mem
      exact ih (hvalid i hi') hch_inv

/-- Every node `r` of a top-level Algorithm 1 search tree $\mathcal{T}_G$ satisfies
`ProcMCEInv`. -/
theorem IsTomitaRootTree.inv_of_isSubtree {G : SimpleGraph V} [DecidableRel G.Adj]
    {r t : SearchTree V} (ht : IsTomitaRootTree G t) (hsub : IsSubtree r t) :
    ProcMCEInv G r.rootC r.rootP r.rootX := by
  rcases ht with ⟨hC, hP, hX, htree⟩
  refine htree.inv_of_isSubtree ?_ hsub
  rw [hC, hP, hX]
  exact ProcMCEInv.init G

/-- Containment invariants along any descent in a valid Algorithm 1 search tree:
`t.rootC ⊆ r.rootC`, `r.rootC ⊆ t.rootC ∪ t.rootP`, and `r.rootP ⊆ t.rootP`. -/
theorem IsTomitaTree.subtree_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    {r t : SearchTree V} (ht : IsTomitaTree G t) (hsub : IsSubtree r t) :
    t.rootC ⊆ r.rootC ∧ r.rootC ⊆ t.rootC ∪ t.rootP ∧ r.rootP ⊆ t.rootP := by
  induction hsub with
  | refl =>
    exact ⟨Finset.Subset.refl _, Finset.subset_union_left, Finset.Subset.refl _⟩
  | child hc _ ih =>
    cases ht with
    | leaf C X => simp at hc
    | branch C P X hP vp hvp vs hnodup hvs cs hlen hroots hvalid =>
      simp only [SearchTree.children_node] at hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hi' : i < vs.length := hlen ▸ hi
      obtain ⟨hC, hP', _⟩ := hroots i hi'
      obtain ⟨h1, h2, h3⟩ := ih (hvalid i hi')
      have hvP : vs[i] ∈ P := by
        have hmem : vs[i] ∈ P \ G.neighborFinset vp :=
          hvs ▸ List.mem_toFinset.mpr (List.getElem_mem hi')
        exact (Finset.mem_sdiff.mp hmem).1
      have hchP_sub : cs[i].rootP ⊆ P := by
        rw [hP']
        exact Finset.inter_subset_left.trans Finset.sdiff_subset
      have hchC_sub : cs[i].rootC ⊆ C ∪ P := by
        rw [hC]
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huC
        · exact Finset.mem_union_right C hvP
        · exact Finset.mem_union_left P huC
      refine ⟨(Finset.subset_insert vs[i] C).trans (hC ▸ h1), ?_, h3.trans hchP_sub⟩
      exact h2.trans (Finset.union_subset hchC_sub (hchP_sub.trans Finset.subset_union_right))

/-- A clique `M` appears in `t.enumeratedCliques` if and only if `t` has an enumerated leaf
labelled by `M`. -/
theorem IsTomitaTree.mem_enumeratedCliques_iff_exists_leaf {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : SearchTree V} (ht : IsTomitaTree G t) {M : Finset V} :
    M ∈ t.enumeratedCliques ↔ ∃ s, IsSubtree s t ∧ IsEnumeratedLeaf s ∧ s.rootC = M := by
  induction ht with
  | leaf C X =>
    rw [SearchTree.enumeratedCliques_node]
    by_cases hX : X = ∅
    · subst hX
      simp only [Finset.not_nonempty_empty, not_false_eq_true, and_self, ↓reduceIte,
        List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨.node M ∅ ∅ [], IsSubtree.refl _, ⟨rfl, rfl, rfl⟩, rfl⟩
      · rintro ⟨s, hsub, _, hM⟩
        cases hsub with
        | refl => exact hM.symm
        | child hc _ => simp at hc
    · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
      simp only [hXne, not_true_eq_false, and_false, ↓reduceIte, List.flatMap_nil,
        List.not_mem_nil, false_iff]
      rintro ⟨s, hsub, hleaf, _⟩
      cases hsub with
      | refl => exact hX hleaf.2.1
      | child hc _ => simp at hc
  | branch C P X hP _ _ vs _ _ cs hlen _ _ ih =>
    rw [SearchTree.enumeratedCliques_node]
    simp only [hP, not_true_eq_false, false_and, ↓reduceIte, List.mem_flatMap]
    constructor
    · rintro ⟨c, hc, hMc⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hi' : i < vs.length := hlen ▸ hi
      obtain ⟨s, hs, hleaf, hM⟩ := (ih i hi').mp hMc
      exact ⟨s, IsSubtree.child hc hs, hleaf, hM⟩
    · rintro ⟨s, hsub, hleaf, hM⟩
      cases hsub with
      | refl => exact (hP.ne_empty hleaf.1).elim
      | child hc hs =>
        simp only [SearchTree.children_node] at hc
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have hi' : i < vs.length := hlen ▸ hi
        exact ⟨cs[i], hc, (ih i hi').mpr ⟨s, hs, hleaf, hM⟩⟩

/-- Subtree exactness of Algorithm 1: under `ProcMCEInv G C P X`, a valid Algorithm 1 tree
enumerates precisely those maximal cliques `M` of `G` with `C ⊆ M ⊆ C ∪ P`. -/
theorem IsTomitaTree.mem_enumeratedCliques_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : SearchTree V} (ht : IsTomitaTree G t)
    (hinv : ProcMCEInv G t.rootC t.rootP t.rootX) {M : Finset V} :
    M ∈ t.enumeratedCliques ↔
      IsMaximalClique G M ∧ t.rootC ⊆ M ∧ M ⊆ t.rootC ∪ t.rootP := by
  induction ht with
  | leaf C X =>
    simp only [SearchTree.rootC_node, SearchTree.rootP_node, SearchTree.rootX_node,
      Finset.union_empty] at hinv ⊢
    rw [SearchTree.enumeratedCliques_node]
    by_cases hX : X = ∅
    · subst hX
      simp only [Finset.not_nonempty_empty, not_false_eq_true, and_self, ↓reduceIte,
        List.mem_singleton]
      have hCmax : IsMaximalClique G C := by
        rw [isMaximalClique_iff_commonNeighbors_eq_empty]
        refine ⟨hinv.isClique, ?_⟩
        rw [← hinv.union_eq_commonNeighbors]
        simp
      constructor
      · rintro rfl
        exact ⟨hCmax, Finset.Subset.refl _, Finset.Subset.refl _⟩
      · rintro ⟨_, hCM, hMC⟩
        exact Finset.Subset.antisymm hMC hCM
    · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
      simp only [hXne, not_true_eq_false, and_false, ↓reduceIte, List.flatMap_nil,
        List.not_mem_nil, false_iff]
      rintro ⟨hMmax, hCM, hMC⟩
      have hEq : M = C := Finset.Subset.antisymm hMC hCM
      subst hEq
      have hcomm : commonNeighbors G M = ∅ :=
        ((isMaximalClique_iff_commonNeighbors_eq_empty G M).mp hMmax).2
      have hXeq : X = ∅ := by
        have hu := hinv.union_eq_commonNeighbors
        simpa [hcomm] using hu
      exact hX hXeq
  | branch C P X hP vp hvp vs _ hvs cs hlen hroots _ ih =>
    simp only [SearchTree.rootC_node, SearchTree.rootP_node, SearchTree.rootX_node] at hinv ⊢
    rw [SearchTree.enumeratedCliques_node]
    simp only [hP, not_true_eq_false, false_and, ↓reduceIte, List.mem_flatMap]
    constructor
    · rintro ⟨c, hc, hMc⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hi' : i < vs.length := hlen ▸ hi
      obtain ⟨hC, hP', hX'⟩ := hroots i hi'
      have hprev_sub : (vs.take i).toFinset ⊆ P := by
        intro u hu
        have hu_mem : u ∈ vs := List.mem_of_mem_take (List.mem_toFinset.mp hu)
        exact (Finset.mem_sdiff.mp (hvs ▸ List.mem_toFinset.mpr hu_mem)).1
      have hv_mem : vs[i] ∈ P :=
        (Finset.mem_sdiff.mp (hvs ▸ List.mem_toFinset.mpr (List.getElem_mem hi'))).1
      have hch_inv : ProcMCEInv G cs[i].rootC cs[i].rootP cs[i].rootX := by
        rw [hC, hP', hX']
        exact hinv.step hprev_sub hv_mem
      obtain ⟨hMmax, hCM', hMCP'⟩ := (ih i hi' hch_inv).mp hMc
      rw [hC] at hCM' hMCP'
      rw [hP'] at hMCP'
      refine ⟨hMmax, (Finset.subset_insert vs[i] C).trans hCM', ?_⟩
      refine hMCP'.trans (Finset.union_subset ?_ ?_)
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huC
        · exact Finset.mem_union_right C hv_mem
        · exact Finset.mem_union_left P huC
      · exact Finset.inter_subset_left.trans
          (Finset.sdiff_subset.trans Finset.subset_union_right)
    · rintro ⟨hMmax, hCM, hMCP⟩
      obtain ⟨w, hw_sdiff, hwM⟩ :=
        hinv.exists_mem_sdiff_neighbor_of_maximal hvp.1 hMmax hMCP
      have hw_vs : w ∈ vs := List.mem_toFinset.mp (hvs.symm ▸ hw_sdiff)
      have hex_idx : ∃ i : ℕ, ∃ hi : i < vs.length, vs[i] ∈ M := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw_vs
        exact ⟨i, hi, hwM⟩
      let i : ℕ := Nat.find hex_idx
      have hi_spec : ∃ hi : i < vs.length, vs[i] ∈ M := Nat.find_spec hex_idx
      obtain ⟨hi, hviM⟩ := hi_spec
      have hi_min : ∀ j < i, ∀ hj : j < vs.length, vs[j] ∉ M := by
        intro j hji hj hM'
        exact Nat.find_min hex_idx hji ⟨hj, hM'⟩
      have hi_cs : i < cs.length := hlen.symm ▸ hi
      obtain ⟨hC, hP', hX'⟩ := hroots i hi
      have hprev_sub : (vs.take i).toFinset ⊆ P := by
        intro u hu
        have hu_mem : u ∈ vs := List.mem_of_mem_take (List.mem_toFinset.mp hu)
        exact (Finset.mem_sdiff.mp (hvs ▸ List.mem_toFinset.mpr hu_mem)).1
      have hv_mem : vs[i] ∈ P :=
        (Finset.mem_sdiff.mp (hvs ▸ List.mem_toFinset.mpr (List.getElem_mem hi))).1
      have hch_inv : ProcMCEInv G cs[i].rootC cs[i].rootP cs[i].rootX := by
        rw [hC, hP', hX']
        exact hinv.step hprev_sub hv_mem
      refine ⟨cs[i], List.getElem_mem hi_cs, (ih i hi hch_inv).mpr ?_⟩
      refine ⟨hMmax, ?_, ?_⟩
      · rw [hC]
        exact Finset.insert_subset hviM hCM
      · have hMclq : G.IsClique (M : Set V) := (isMaximalClique_iff.mp hMmax).1
        rw [hch_inv.subset_union_iff_disjoint_X hMclq
          (by rw [hC]; exact Finset.insert_subset hviM hCM)]
        rw [hX', Finset.disjoint_left]
        intro u huM huX'
        have hdisjX : Disjoint M X := (hinv.subset_union_iff_disjoint_X hMclq hCM).mp hMCP
        rcases Finset.mem_union.mp (Finset.mem_inter.mp huX').1 with huX | huPrev
        · exact Finset.disjoint_left.mp hdisjX huM huX
        · have hu_take : u ∈ vs.take i := List.mem_toFinset.mp huPrev
          obtain ⟨j, hj, hju⟩ := List.getElem_of_mem hu_take
          rw [List.getElem_take] at hju
          have hj_lt_i : j < i := lt_of_lt_of_le hj (List.length_take_le i vs)
          have hj_lt_vs : j < vs.length := lt_trans hj_lt_i hi
          exact hi_min j hj_lt_i hj_lt_vs (hju ▸ huM)

/-- Duplicate-freeness of Algorithm 1: under `ProcMCEInv G C P X`, a valid Algorithm 1 tree
enumerates every yielded maximal clique at most once. -/
theorem IsTomitaTree.enumeratedCliques_nodup {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : SearchTree V} (ht : IsTomitaTree G t)
    (hinv : ProcMCEInv G t.rootC t.rootP t.rootX) :
    t.enumeratedCliques.Nodup := by
  induction ht with
  | leaf C X =>
    rw [SearchTree.enumeratedCliques_node]
    split_ifs <;> simp
  | branch C P X hP vp _ vs hnodup hvs cs hlen hroots hvalid ih =>
    simp only [SearchTree.rootC_node, SearchTree.rootP_node, SearchTree.rootX_node] at hinv
    rw [SearchTree.enumeratedCliques_node]
    simp only [hP, not_true_eq_false, false_and, ↓reduceIte]
    have hinv_ch : ∀ (i : ℕ) (hi : i < cs.length),
        ProcMCEInv G cs[i].rootC cs[i].rootP cs[i].rootX := by
      intro i hi
      have hi' : i < vs.length := hlen ▸ hi
      obtain ⟨hC, hP', hX'⟩ := hroots i hi'
      have hprev_sub : (vs.take i).toFinset ⊆ P := by
        intro u hu
        have hu_mem : u ∈ vs := List.mem_of_mem_take (List.mem_toFinset.mp hu)
        exact (Finset.mem_sdiff.mp (hvs ▸ List.mem_toFinset.mpr hu_mem)).1
      have hv_mem : vs[i] ∈ P :=
        (Finset.mem_sdiff.mp (hvs ▸ List.mem_toFinset.mpr (List.getElem_mem hi'))).1
      rw [hC, hP', hX']
      exact hinv.step hprev_sub hv_mem
    rw [List.nodup_flatMap]
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ih i (hlen ▸ hi) (hinv_ch i hi)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro M hMi hMj
      have hi' : i < vs.length := hlen ▸ hi
      have hj' : j < vs.length := hlen ▸ hj
      obtain ⟨hCi, _, _⟩ := hroots i hi'
      obtain ⟨hCj, _, hXj⟩ := hroots j hj'
      have hM_i := ((hvalid i hi').mem_enumeratedCliques_iff (hinv_ch i hi)).mp hMi
      have hM_j := ((hvalid j hj').mem_enumeratedCliques_iff (hinv_ch j hj)).mp hMj
      have hMclq_j : G.IsClique (M : Set V) := (isMaximalClique_iff.mp hM_j.1).1
      have hvi_in_M : vs[i] ∈ M := hM_i.2.1 (hCi ▸ Finset.mem_insert_self _ _)
      have hvj_in_M : vs[j] ∈ M := hM_j.2.1 (hCj ▸ Finset.mem_insert_self _ _)
      have hvi_ne_vj : vs[i] ≠ vs[j] := fun hEq ↦
        ne_of_lt hij ((List.Nodup.getElem_inj_iff hnodup).mp hEq)
      have hadj : G.Adj vs[j] vs[i] := hMclq_j hvj_in_M hvi_in_M hvi_ne_vj.symm
      have hvi_take : vs[i] ∈ vs.take j := by
        rw [List.mem_iff_getElem]
        refine ⟨i, by simp [Nat.lt_min.mpr ⟨hij, hi'⟩], by simp⟩
      have hvi_in_Xj : vs[i] ∈ cs[j].rootX := by
        rw [hXj, Finset.mem_inter, Finset.mem_union, SimpleGraph.mem_neighborFinset]
        exact ⟨Or.inr (List.mem_toFinset.mpr hvi_take), hadj⟩
      have hdisj_j : Disjoint M cs[j].rootX :=
        ((hinv_ch j hj).subset_union_iff_disjoint_X hMclq_j hM_j.2.1).mp hM_j.2.2
      exact Finset.disjoint_left.mp hdisj_j hvi_in_M hvi_in_Xj

/-- Full correctness of Algorithm 1 (`alg:bk`, `main.tex:266-287`): every valid search tree
$\mathcal{T}_G$ enumerates a duplicate-free list containing precisely the maximal cliques of
`G`. -/
theorem IsTomitaRootTree.correct {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : SearchTree V} (ht : IsTomitaRootTree G t) :
    t.enumeratedCliques.Nodup ∧ ∀ M : Finset V, M ∈ t.enumeratedCliques ↔ IsMaximalClique G M := by
  rcases ht with ⟨hC, hP, hX, htree⟩
  have hinv : ProcMCEInv G t.rootC t.rootP t.rootX := by
    rw [hC, hP, hX]
    exact ProcMCEInv.init G
  refine ⟨htree.enumeratedCliques_nodup hinv, fun M ↦ ?_⟩
  rw [htree.mem_enumeratedCliques_iff hinv, hC, hP]
  simp

end TomitaTree

section ExecutableTomita

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Deterministic Tomita pivot selection: among all vertices in `P ∪ X` maximizing
$|N(u) \cap P|$, pick the least one with respect to the linear order on `V`. -/
def chooseTomitaPivot (G : SimpleGraph V) [DecidableRel G.Adj]
    (P X : Finset V) (hPX : (P ∪ X).Nonempty) : V :=
  let maxDeg := ((P ∪ X).image fun u ↦ #(G.neighborFinset u ∩ P)).max' (hPX.image _)
  ((P ∪ X).filter fun u ↦ #(G.neighborFinset u ∩ P) = maxDeg).min' (by
    have hmem : maxDeg ∈ (P ∪ X).image fun u ↦ #(G.neighborFinset u ∩ P) :=
      Finset.max'_mem _ (hPX.image _)
    obtain ⟨u, hu, huEq⟩ := Finset.mem_image.mp hmem
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, huEq⟩⟩)

/-- `chooseTomitaPivot` satisfies `IsTomitaPivot`. -/
theorem isTomitaPivot_chooseTomitaPivot (G : SimpleGraph V) [DecidableRel G.Adj]
    (P X : Finset V) (hPX : (P ∪ X).Nonempty) :
    IsTomitaPivot G P X (chooseTomitaPivot G P X hPX) := by
  let maxDeg := ((P ∪ X).image fun u ↦ #(G.neighborFinset u ∩ P)).max' (hPX.image _)
  have hne : ((P ∪ X).filter fun u ↦ #(G.neighborFinset u ∩ P) = maxDeg).Nonempty := by
    have hmem : maxDeg ∈ (P ∪ X).image fun u ↦ #(G.neighborFinset u ∩ P) :=
      Finset.max'_mem _ (hPX.image _)
    obtain ⟨u, hu, huEq⟩ := Finset.mem_image.mp hmem
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, huEq⟩⟩
  have hmin_mem :
      chooseTomitaPivot G P X hPX ∈
        (P ∪ X).filter fun u ↦ #(G.neighborFinset u ∩ P) = maxDeg :=
    Finset.min'_mem _ hne
  rcases Finset.mem_filter.mp hmin_mem with ⟨hvp_mem, hvp_deg⟩
  refine ⟨hvp_mem, fun u hu ↦ ?_⟩
  rw [hvp_deg]
  exact Finset.le_max' ((P ∪ X).image fun w ↦ #(G.neighborFinset w ∩ P)) _
    (Finset.mem_image.mpr ⟨u, hu, rfl⟩)

/-- `chooseTomitaPivot` picks the least valid Tomita pivot with respect to the linear order
on `V`. -/
theorem chooseTomitaPivot_le_of_isTomitaPivot (G : SimpleGraph V) [DecidableRel G.Adj]
    {P X : Finset V} (hPX : (P ∪ X).Nonempty) {u : V} (hu : IsTomitaPivot G P X u) :
    chooseTomitaPivot G P X hPX ≤ u := by
  let maxDeg := ((P ∪ X).image fun w ↦ #(G.neighborFinset w ∩ P)).max' (hPX.image _)
  have hu_eq : #(G.neighborFinset u ∩ P) = maxDeg := by
    apply le_antisymm
    · exact Finset.le_max' ((P ∪ X).image fun w ↦ #(G.neighborFinset w ∩ P)) _
        (Finset.mem_image.mpr ⟨u, hu.1, rfl⟩)
    · exact Finset.max'_le _ _ _ fun y hy ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        exact hu.2 w hw
  have hu_mem : u ∈ (P ∪ X).filter fun w ↦ #(G.neighborFinset w ∩ P) = maxDeg :=
    Finset.mem_filter.mpr ⟨hu.1, hu_eq⟩
  exact Finset.min'_le _ u hu_mem

private lemma card_sdiff_inter_neighbor_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {P prev : Finset V} {v : V} (hv : v ∈ P) :
    #((P \ prev) ∩ G.neighborFinset v) < #P := by
  refine Finset.card_lt_card
    ((Finset.ssubset_iff_subset_ne (s := (P \ prev) ∩ G.neighborFinset v) (t := P)).mpr
      ⟨Finset.inter_subset_left.trans Finset.sdiff_subset, fun hEq ↦ ?_⟩)
  have hv_in : v ∈ (P \ prev) ∩ G.neighborFinset v := by
    rw [hEq]
    exact hv
  exact G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp
    (Finset.mem_inter.mp hv_in).2)

/-- Computable recursive construction of the Algorithm 1 search tree rooted at `(C, P, X)`. -/
def tomitaTree (G : SimpleGraph V) [DecidableRel G.Adj]
    (C P X : Finset V) : SearchTree V :=
  if hP : P.Nonempty then
    let vp := chooseTomitaPivot G P X (hP.mono Finset.subset_union_left)
    let vs := (P \ G.neighborFinset vp).sort (· ≤ ·)
    let cs := (List.finRange vs.length).map fun i ↦
      let v := vs[i.1]
      let prev := (vs.take i.1).toFinset
      have hvP : v ∈ P := by
        have hmem : v ∈ P \ G.neighborFinset vp :=
          (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem i.2)
        exact (Finset.mem_sdiff.mp hmem).1
      have _hdec : #((P \ prev) ∩ G.neighborFinset v) < #P :=
        card_sdiff_inter_neighbor_lt G hvP
      tomitaTree G (insert v C) ((P \ prev) ∩ G.neighborFinset v)
        ((X ∪ prev) ∩ G.neighborFinset v)
    SearchTree.node C P X cs
  else
    SearchTree.node C ∅ X []
termination_by P.card

/-- Root projection of `tomitaTree G C P X`. -/
theorem tomitaTree_roots (G : SimpleGraph V) [DecidableRel G.Adj] (C P X : Finset V) :
    (tomitaTree G C P X).rootC = C ∧
    (tomitaTree G C P X).rootP = P ∧
    (tomitaTree G C P X).rootX = X := by
  rw [tomitaTree]
  split_ifs with hP
  · exact ⟨rfl, rfl, rfl⟩
  · have hPeq : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    exact ⟨rfl, hPeq.symm, rfl⟩

/-- Branch equation for `tomitaTree G C P X` when `P` is nonempty. -/
theorem tomitaTree_of_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (C P X : Finset V) (hP : P.Nonempty) :
    let vp := chooseTomitaPivot G P X (hP.mono Finset.subset_union_left)
    let vs := (P \ G.neighborFinset vp).sort (· ≤ ·)
    tomitaTree G C P X = SearchTree.node C P X ((List.finRange vs.length).map fun i ↦
      tomitaTree G (insert vs[i.1] C)
        ((P \ (vs.take i.1).toFinset) ∩ G.neighborFinset vs[i.1])
        ((X ∪ (vs.take i.1).toFinset) ∩ G.neighborFinset vs[i.1])) := by
  dsimp only
  conv_lhs => rw [tomitaTree]
  simp only [hP, ↓reduceDIte]

/-- `tomitaTree G C P X` is always a valid Algorithm 1 search tree. -/
theorem isTomitaTree_tomitaTree (G : SimpleGraph V) [DecidableRel G.Adj]
    (C P X : Finset V) :
    IsTomitaTree G (tomitaTree G C P X) := by
  induction hn : P.card using Nat.strong_induction_on generalizing C P X with
  | _ n ih =>
    rw [tomitaTree]
    split_ifs with hP
    · let vp := chooseTomitaPivot G P X (hP.mono Finset.subset_union_left)
      let vs := (P \ G.neighborFinset vp).sort (· ≤ ·)
      have hget : ∀ (i : ℕ) (hi : i < vs.length),
          ((List.finRange vs.length).map fun j ↦
            tomitaTree G (insert vs[j.1] C)
              ((P \ (vs.take j.1).toFinset) ∩ G.neighborFinset vs[j.1])
              ((X ∪ (vs.take j.1).toFinset) ∩ G.neighborFinset vs[j.1]))[i]'(by simp [hi]) =
          tomitaTree G (insert vs[i] C)
            ((P \ (vs.take i).toFinset) ∩ G.neighborFinset vs[i])
            ((X ∪ (vs.take i).toFinset) ∩ G.neighborFinset vs[i]) := by
        intro i hi
        rw [List.getElem_map]
        have hfin : (List.finRange vs.length)[i]'(by simp [hi]) = ⟨i, hi⟩ :=
          List.getElem_finRange (by simp [hi])
        rw [hfin]
      refine IsTomitaTree.branch C P X hP vp
        (isTomitaPivot_chooseTomitaPivot G P X (hP.mono Finset.subset_union_left))
        vs (Finset.sort_nodup _ _) (by simp [vs]) _ (by simp [vs, vp]) ?_ ?_
      · intro i hi
        rw [hget i hi]
        exact tomitaTree_roots G (insert vs[i] C)
          ((P \ (vs.take i).toFinset) ∩ G.neighborFinset vs[i])
          ((X ∪ (vs.take i).toFinset) ∩ G.neighborFinset vs[i])
      · intro i hi
        rw [hget i hi]
        have hvP : vs[i] ∈ P := by
          have hmem : vs[i] ∈ P \ G.neighborFinset vp :=
            (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hi)
          exact (Finset.mem_sdiff.mp hmem).1
        have hlt : #((P \ (vs.take i).toFinset) ∩ G.neighborFinset vs[i]) < n :=
          hn ▸ card_sdiff_inter_neighbor_lt G hvP
        exact ih _ hlt _ _ _ rfl
    · exact IsTomitaTree.leaf C X

/-- Computable top-level search tree $\mathcal{T}_G$ of Algorithm 1 on `G`. -/
def tomitaRootTree (G : SimpleGraph V) [DecidableRel G.Adj] : SearchTree V :=
  tomitaTree G ∅ Finset.univ ∅

/-- Equation lemma for `tomitaRootTree`. -/
theorem tomitaRootTree_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    tomitaRootTree G = tomitaTree G ∅ Finset.univ ∅ := by
  rfl

/-- `tomitaRootTree G` satisfies `IsTomitaRootTree G`. -/
theorem isTomitaRootTree_tomitaRootTree (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTomitaRootTree G (tomitaRootTree G) := by
  have hroots := tomitaTree_roots G ∅ Finset.univ ∅
  exact ⟨hroots.1, hroots.2.1, hroots.2.2, isTomitaTree_tomitaTree G ∅ Finset.univ ∅⟩

end ExecutableTomita

/-- Every finite simple graph `G` (without requiring a pre-equipped `LinearOrder`) admits a
valid Algorithm 1 search tree $\mathcal{T}_G$. -/
theorem exists_isTomitaRootTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ t : SearchTree V, IsTomitaRootTree G t := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let _lin : LinearOrder V := LinearOrder.lift' e e.injective
  refine ⟨tomitaRootTree G, ?_⟩
  convert isTomitaRootTree_tomitaRootTree G

end Papers.arxiv_2511_03525
