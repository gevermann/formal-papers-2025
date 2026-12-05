module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Li, Tran Nam Trung, Guangjun Zhu,
   "Associated primes of powers of edge ideals of edge-weighted trees", arXiv:2509.04774v1,
   https://arxiv.org/abs/2509.04774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Lattice.Nat

/-!
# Increasing Weighted Tree Definitions and Strong Vertex Covers

This module provides the core combinatorial definitions and API lemmas for increasing
edge-weighted trees, auxiliary neighborhood-deleted graphs, strong vertex covers, and special
vertex counts from Introduction and Section 1 of Jiaxin Li, Tran Nam Trung, and Guangjun Zhu,
*Associated primes of powers of edge ideals of edge-weighted trees* (`arXiv:2509.04774v1`),
reusing canonical `SimpleGraph.IsLeaf`, `SimpleGraph.leafNeighbors`
(`PaperLib.Combinatorics.Caterpillar.Basic`), and `SimpleGraph.setNeighborSet`
(`PaperLib.Combinatorics.Domination.Basic`).

## Main declarations

- `Papers.arxiv_2509_04774.IsIncreasingWalk`,
  `Papers.arxiv_2509_04774.IsStrictlyIncreasingWalk`:
  walks with monotone and strictly monotone edge weights, together with indexed `getVert`
  characterizations and walk operation lemmas.
- `Papers.arxiv_2509_04774.IsPosEdgeWeight`,
  `Papers.arxiv_2509_04774.IsRootedIncreasingWeightedTree`,
  `Papers.arxiv_2509_04774.IsIncreasingWeightedTree`,
  `Papers.arxiv_2509_04774.restrictWeight`:
  positive edge weights, rooted and unrooted increasing weighted trees, and pullback of edge
  weights along vertex maps.
- `Papers.arxiv_2509_04774.setNeighbor`, `Papers.arxiv_2509_04774.nuS`,
  `Papers.arxiv_2509_04774.graphS`, `Papers.arxiv_2509_04774.graphSHom`:
  external neighborhood $N_G(S) = G.\mathrm{setNeighborSet}\ S \setminus S$, minimum incident weight
  $\nu_S(u)$, and threshold-filtered complement graph $G_S$.
- `Papers.arxiv_2509_04774.IsCoverBridgePath`, `Papers.arxiv_2509_04774.IsStrongVertexCover`,
  `Papers.arxiv_2509_04774.IsSpecialVertexOfCover`, `Papers.arxiv_2509_04774.sCover`,
  `Papers.arxiv_2509_04774.IsSpecialVertexOfRoot`, `Papers.arxiv_2509_04774.sRoot`:
  strong vertex covers of $G_\omega$ and special-vertex invariants $s(C)$ and $s(v, G_\omega)$.

## Source correspondence

- Introduction & Section 1 (`main.tex`, lines 127–251, 293–295):
  `IsIncreasingWalk`, `IsStrictlyIncreasingWalk`, `IsPosEdgeWeight`,
  `IsRootedIncreasingWeightedTree`, `IsIncreasingWeightedTree`, `restrictWeight`, `setNeighbor`,
  `nuS`, `graphS`, `IsCoverBridgePath`, `IsStrongVertexCover`, `IsSpecialVertexOfCover`, `sCover`,
  `IsSpecialVertexOfRoot`, `sRoot` (with `SimpleGraph.IsLeaf`, `SimpleGraph.leafNeighbors`, and
  `SimpleGraph.setNeighborSet` from `PaperLib`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_04774

section Definitions

variable {V W : Type*}

/-- A walk `p` in `G` is increasing with respect to edge weights `ω` if consecutive edges along `p`
have nondecreasing weights. -/
def IsIncreasingWalk {G : SimpleGraph V} (ω : Sym2 V → ℕ) {u v : V} (p : G.Walk u v) : Prop :=
  p.edges.IsChain (fun e₁ e₂ ↦ ω e₁ ≤ ω e₂)

/-- Definitional expansion of `IsIncreasingWalk`. -/
lemma isIncreasingWalk_def {G : SimpleGraph V} (ω : Sym2 V → ℕ) {u v : V} (p : G.Walk u v) :
    IsIncreasingWalk ω p = p.edges.IsChain (fun e₁ e₂ ↦ ω e₁ ≤ ω e₂) := by rfl

/-- `IsIncreasingWalk ω p` holds iff `p.edges` is a nondecreasing `ω`-chain. -/
@[simp, grind =]
lemma isIncreasingWalk_iff_isChain {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v : V}
    {p : G.Walk u v} :
    IsIncreasingWalk ω p ↔ p.edges.IsChain (fun e₁ e₂ ↦ ω e₁ ≤ ω e₂) := Iff.rfl

/-- A walk `p` in `G` is strictly increasing with respect to edge weights `ω` if consecutive edges
along `p` have strictly increasing weights. -/
def IsStrictlyIncreasingWalk {G : SimpleGraph V} (ω : Sym2 V → ℕ) {u v : V}
    (p : G.Walk u v) : Prop :=
  p.edges.IsChain (fun e₁ e₂ ↦ ω e₁ < ω e₂)

/-- Definitional expansion of `IsStrictlyIncreasingWalk`. -/
lemma isStrictlyIncreasingWalk_def {G : SimpleGraph V} (ω : Sym2 V → ℕ) {u v : V}
    (p : G.Walk u v) :
    IsStrictlyIncreasingWalk ω p = p.edges.IsChain (fun e₁ e₂ ↦ ω e₁ < ω e₂) := by rfl

/-- `IsStrictlyIncreasingWalk ω p` holds iff `p.edges` is a strictly increasing `ω`-chain. -/
@[simp, grind =]
lemma isStrictlyIncreasingWalk_iff_isChain {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v : V}
    {p : G.Walk u v} :
    IsStrictlyIncreasingWalk ω p ↔ p.edges.IsChain (fun e₁ e₂ ↦ ω e₁ < ω e₂) := Iff.rfl

/-- Indexed vertex characterization of `IsIncreasingWalk`. -/
lemma isIncreasingWalk_iff_getVert {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v : V}
    {p : G.Walk u v} :
    IsIncreasingWalk ω p ↔
      ∀ i : ℕ, i + 2 ≤ p.length →
        ω s(p.getVert i, p.getVert (i + 1)) ≤ ω s(p.getVert (i + 1), p.getVert (i + 2)) := by
  rw [isIncreasingWalk_iff_isChain, List.isChain_iff_getElem]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi' : i + 1 < p.edges.length := by rw [p.length_edges]; omega
    have hstep := h i hi'
    rwa [p.getElem_edges (Nat.lt_of_succ_lt hi'), p.getElem_edges hi'] at hstep
  · have hi_len : i + 2 ≤ p.length := by rw [← p.length_edges]; omega
    rw [p.getElem_edges (Nat.lt_of_succ_lt hi), p.getElem_edges hi]
    exact h i hi_len

/-- Indexed vertex characterization of `IsStrictlyIncreasingWalk`. -/
lemma isStrictlyIncreasingWalk_iff_getVert {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v : V}
    {p : G.Walk u v} :
    IsStrictlyIncreasingWalk ω p ↔
      ∀ i : ℕ, i + 2 ≤ p.length →
        ω s(p.getVert i, p.getVert (i + 1)) < ω s(p.getVert (i + 1), p.getVert (i + 2)) := by
  rw [isStrictlyIncreasingWalk_iff_isChain, List.isChain_iff_getElem]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi' : i + 1 < p.edges.length := by rw [p.length_edges]; omega
    have hstep := h i hi'
    rwa [p.getElem_edges (Nat.lt_of_succ_lt hi'), p.getElem_edges hi'] at hstep
  · have hi_len : i + 2 ≤ p.length := by rw [← p.length_edges]; omega
    rw [p.getElem_edges (Nat.lt_of_succ_lt hi), p.getElem_edges hi]
    exact h i hi_len

/-- Every strictly increasing walk is an increasing walk. -/
lemma IsStrictlyIncreasingWalk.isIncreasingWalk {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v : V}
    {p : G.Walk u v} (hp : IsStrictlyIncreasingWalk ω p) : IsIncreasingWalk ω p :=
  hp.imp fun _ _ h ↦ h.le

lemma isIncreasingWalk_nil {G : SimpleGraph V} (ω : Sym2 V → ℕ) (u : V) :
    IsIncreasingWalk ω (SimpleGraph.Walk.nil : G.Walk u u) :=
  List.isChain_nil

lemma isStrictlyIncreasingWalk_nil {G : SimpleGraph V} (ω : Sym2 V → ℕ) (u : V) :
    IsStrictlyIncreasingWalk ω (SimpleGraph.Walk.nil : G.Walk u u) :=
  List.isChain_nil

lemma isIncreasingWalk_toWalk {G : SimpleGraph V} (ω : Sym2 V → ℕ) {u v : V} (h : G.Adj u v) :
    IsIncreasingWalk ω h.toWalk :=
  List.isChain_singleton _

lemma isStrictlyIncreasingWalk_toWalk {G : SimpleGraph V} (ω : Sym2 V → ℕ) {u v : V}
    (h : G.Adj u v) : IsStrictlyIncreasingWalk ω h.toWalk :=
  List.isChain_singleton _

lemma isIncreasingWalk_copy {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    IsIncreasingWalk ω (p.copy hu hv) ↔ IsIncreasingWalk ω p := by
  simp [IsIncreasingWalk]

lemma isStrictlyIncreasingWalk_copy {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    IsStrictlyIncreasingWalk ω (p.copy hu hv) ↔ IsStrictlyIncreasingWalk ω p := by
  simp [IsStrictlyIncreasingWalk]

/-- Any subwalk of an increasing walk is increasing. -/
lemma IsIncreasingWalk.of_isSubwalk {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u₁ v₁ u₂ v₂ : V}
    {p₁ : G.Walk u₁ v₁} {p₂ : G.Walk u₂ v₂} (hsub : p₁.IsSubwalk p₂)
    (hp₂ : IsIncreasingWalk ω p₂) : IsIncreasingWalk ω p₁ :=
  hp₂.infix hsub.edges_isInfix

/-- Any subwalk of a strictly increasing walk is strictly increasing. -/
lemma IsStrictlyIncreasingWalk.of_isSubwalk {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    {u₁ v₁ u₂ v₂ : V} {p₁ : G.Walk u₁ v₁} {p₂ : G.Walk u₂ v₂} (hsub : p₁.IsSubwalk p₂)
    (hp₂ : IsStrictlyIncreasingWalk ω p₂) : IsStrictlyIncreasingWalk ω p₁ :=
  hp₂.infix hsub.edges_isInfix

lemma IsIncreasingWalk.take {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v : V} {p : G.Walk u v}
    (hp : IsIncreasingWalk ω p) (n : ℕ) : IsIncreasingWalk ω (p.take n) :=
  hp.of_isSubwalk (p.isSubwalk_take n)

lemma IsIncreasingWalk.drop {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v : V} {p : G.Walk u v}
    (hp : IsIncreasingWalk ω p) (n : ℕ) : IsIncreasingWalk ω (p.drop n) :=
  hp.of_isSubwalk (p.isSubwalk_drop n)

lemma IsIncreasingWalk.tail {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v : V} {p : G.Walk u v}
    (hp : IsIncreasingWalk ω p) : IsIncreasingWalk ω p.tail :=
  hp.drop 1

lemma IsIncreasingWalk.dropLast {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v : V} {p : G.Walk u v}
    (hp : IsIncreasingWalk ω p) : IsIncreasingWalk ω p.dropLast :=
  hp.take _

lemma IsIncreasingWalk.of_append_left {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hpq : IsIncreasingWalk ω (p.append q)) :
    IsIncreasingWalk ω p :=
  hpq.of_isSubwalk (SimpleGraph.Walk.isSubwalk_of_append_left rfl)

lemma IsIncreasingWalk.of_append_right {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hpq : IsIncreasingWalk ω (p.append q)) :
    IsIncreasingWalk ω q :=
  hpq.of_isSubwalk (SimpleGraph.Walk.isSubwalk_of_append_right rfl)

lemma isIncreasingWalk_cons {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v w : V} (hadj : G.Adj u v)
    (p : G.Walk v w) :
    IsIncreasingWalk ω (SimpleGraph.Walk.cons hadj p) ↔
      (¬ p.Nil → ω s(u, v) ≤ ω s(v, p.snd)) ∧ IsIncreasingWalk ω p := by
  rw [isIncreasingWalk_iff_isChain, SimpleGraph.Walk.edges_cons, List.isChain_cons,
    ← isIncreasingWalk_iff_isChain]
  refine and_congr_left fun _ ↦ ?_
  cases p with
  | nil => simp
  | cons h₂ q => simp

/-- An edge-weight function `ω : Sym2 V → ℕ` is positive on `G` if every edge of `G` has positive
weight. -/
def IsPosEdgeWeight (G : SimpleGraph V) (ω : Sym2 V → ℕ) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y → 0 < ω s(x, y)

/-- Definitional expansion of `IsPosEdgeWeight`. -/
lemma isPosEdgeWeight_def (G : SimpleGraph V) (ω : Sym2 V → ℕ) :
    IsPosEdgeWeight G ω = ∀ ⦃x y : V⦄, G.Adj x y → 0 < ω s(x, y) := by rfl

/-- `IsPosEdgeWeight G ω` holds iff `0 < ω s(x, y)` whenever `G.Adj x y`. -/
@[simp, grind =]
lemma isPosEdgeWeight_iff {G : SimpleGraph V} {ω : Sym2 V → ℕ} :
    IsPosEdgeWeight G ω ↔ ∀ ⦃x y : V⦄, G.Adj x y → 0 < ω s(x, y) := Iff.rfl

lemma IsPosEdgeWeight.pos {G : SimpleGraph V} {ω : Sym2 V → ℕ} (h : IsPosEdgeWeight G ω)
    {x y : V} (hadj : G.Adj x y) : 0 < ω s(x, y) :=
  h hadj

/-- Pullback of an edge-weight function `ω : Sym2 V → ℕ` along a vertex map `f : W → V`. -/
def restrictWeight (f : W → V) (ω : Sym2 V → ℕ) : Sym2 W → ℕ :=
  fun e ↦ ω (e.map f)

/-- Definitional expansion of `restrictWeight`. -/
lemma restrictWeight_def (f : W → V) (ω : Sym2 V → ℕ) :
    restrictWeight f ω = fun e ↦ ω (e.map f) := by rfl

/-- Evaluation of `restrictWeight` on an unordered pair `s(x, y)`. -/
@[grind =]
lemma restrictWeight_mk (f : W → V) (ω : Sym2 V → ℕ) (x y : W) :
    restrictWeight f ω s(x, y) = ω s(f x, f y) := by rfl

/-- Evaluation of `restrictWeight` on an arbitrary `Sym2 W` element. -/
@[simp]
lemma restrictWeight_apply (f : W → V) (ω : Sym2 V → ℕ) (e : Sym2 W) :
    restrictWeight f ω e = ω (e.map f) := by rfl

/-- Mapping a walk along a graph homomorphism preserves `IsIncreasingWalk` via `restrictWeight`. -/
lemma isIncreasingWalk_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : H →g G)
    (ω : Sym2 V → ℕ) {u v : W} (p : H.Walk u v) :
    IsIncreasingWalk ω (p.map φ) ↔ IsIncreasingWalk (restrictWeight φ ω) p := by
  simp [IsIncreasingWalk, SimpleGraph.Walk.edges_map, List.isChain_map, restrictWeight]

/-- Mapping a walk along a graph homomorphism preserves `IsStrictlyIncreasingWalk` via
`restrictWeight`. -/
lemma isStrictlyIncreasingWalk_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : H →g G)
    (ω : Sym2 V → ℕ) {u v : W} (p : H.Walk u v) :
    IsStrictlyIncreasingWalk ω (p.map φ) ↔ IsStrictlyIncreasingWalk (restrictWeight φ ω) p := by
  simp [IsStrictlyIncreasingWalk, SimpleGraph.Walk.edges_map, List.isChain_map, restrictWeight]

/-- A rooted edge-weighted graph `(G, ω, v)` is a rooted increasing weighted tree if `G` is a tree,
`ω` is positive on edges of `G`, and every simple path from a leaf of `G` to `v` is increasing. -/
def IsRootedIncreasingWeightedTree (G : SimpleGraph V) (ω : Sym2 V → ℕ) (v : V) : Prop :=
  G.IsTree ∧ IsPosEdgeWeight G ω ∧
    ∀ ⦃u : V⦄, G.IsLeaf u → ∀ (p : G.Walk u v), p.IsPath → IsIncreasingWalk ω p

/-- Definitional expansion of `IsRootedIncreasingWeightedTree`. -/
lemma isRootedIncreasingWeightedTree_def (G : SimpleGraph V) (ω : Sym2 V → ℕ) (v : V) :
    IsRootedIncreasingWeightedTree G ω v =
      (G.IsTree ∧ IsPosEdgeWeight G ω ∧
        ∀ ⦃u : V⦄, G.IsLeaf u → ∀ (p : G.Walk u v), p.IsPath → IsIncreasingWalk ω p) := by rfl

/-- Unfolding equivalence for `IsRootedIncreasingWeightedTree`. -/
@[simp, grind =]
lemma isRootedIncreasingWeightedTree_iff {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v : V} :
    IsRootedIncreasingWeightedTree G ω v ↔
      G.IsTree ∧ IsPosEdgeWeight G ω ∧
        ∀ ⦃u : V⦄, G.IsLeaf u → ∀ (p : G.Walk u v), p.IsPath → IsIncreasingWalk ω p := Iff.rfl

lemma IsRootedIncreasingWeightedTree.isTree {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v : V}
    (h : IsRootedIncreasingWeightedTree G ω v) : G.IsTree := h.1

lemma IsRootedIncreasingWeightedTree.isPosEdgeWeight {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v : V}
    (h : IsRootedIncreasingWeightedTree G ω v) : IsPosEdgeWeight G ω := h.2.1

lemma IsRootedIncreasingWeightedTree.isIncreasingWalk_of_isLeaf {G : SimpleGraph V}
    {ω : Sym2 V → ℕ} {v : V} (h : IsRootedIncreasingWeightedTree G ω v) {u : V}
    (hu : G.IsLeaf u) (p : G.Walk u v) (hp : p.IsPath) : IsIncreasingWalk ω p :=
  h.2.2 hu p hp

/-- An edge-weighted graph `(G, ω)` is an increasing weighted tree if it admits a root `v` making
`(G, ω, v)` a rooted increasing weighted tree. -/
def IsIncreasingWeightedTree (G : SimpleGraph V) (ω : Sym2 V → ℕ) : Prop :=
  ∃ v : V, IsRootedIncreasingWeightedTree G ω v

/-- Definitional expansion of `IsIncreasingWeightedTree`. -/
lemma isIncreasingWeightedTree_def (G : SimpleGraph V) (ω : Sym2 V → ℕ) :
    IsIncreasingWeightedTree G ω = ∃ v : V, IsRootedIncreasingWeightedTree G ω v := by rfl

/-- Unfolding equivalence for `IsIncreasingWeightedTree`. -/
@[simp, grind =]
lemma isIncreasingWeightedTree_iff {G : SimpleGraph V} {ω : Sym2 V → ℕ} :
    IsIncreasingWeightedTree G ω ↔ ∃ v : V, IsRootedIncreasingWeightedTree G ω v := Iff.rfl

lemma IsRootedIncreasingWeightedTree.isIncreasingWeightedTree {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    {v : V} (h : IsRootedIncreasingWeightedTree G ω v) : IsIncreasingWeightedTree G ω :=
  ⟨v, h⟩

lemma IsIncreasingWeightedTree.isTree {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (h : IsIncreasingWeightedTree G ω) : G.IsTree :=
  let ⟨_, hv⟩ := h; hv.isTree

lemma IsIncreasingWeightedTree.isPosEdgeWeight {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (h : IsIncreasingWeightedTree G ω) : IsPosEdgeWeight G ω :=
  let ⟨_, hv⟩ := h; hv.isPosEdgeWeight

/-- The external neighborhood $N_G(S) = G.\mathrm{setNeighborSet}\ S \setminus S$ of a vertex
subset `S`, expressed via `SimpleGraph.setNeighborSet`. -/
def setNeighbor (G : SimpleGraph V) (S : Set V) : Set V :=
  G.setNeighborSet S \ S

/-- Definitional expansion of `setNeighbor`. -/
lemma setNeighbor_def (G : SimpleGraph V) (S : Set V) :
    setNeighbor G S = G.setNeighborSet S \ S := by rfl

/-- Membership criterion for `setNeighbor G S`. -/
@[simp, grind =]
lemma mem_setNeighbor_iff {G : SimpleGraph V} {S : Set V} {u : V} :
    u ∈ setNeighbor G S ↔ u ∉ S ∧ ∃ z ∈ S, G.Adj u z := by
  simp only [setNeighbor, Set.mem_sdiff, SimpleGraph.mem_setNeighborSet]
  exact ⟨fun ⟨⟨z, hzS, hzu⟩, huS⟩ ↦ ⟨huS, z, hzS, hzu.symm⟩,
    fun ⟨huS, z, hzS, huz⟩ ↦ ⟨⟨z, hzS, huz.symm⟩, huS⟩⟩

/-- When `S` is an independent set of `G`, `setNeighbor G S` coincides with
`G.setNeighborSet S`. -/
lemma setNeighbor_eq_setNeighborSet_of_isIndepSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) :
    setNeighbor G S = G.setNeighborSet S := by
  ext u
  simp only [mem_setNeighbor_iff, SimpleGraph.mem_setNeighborSet]
  refine ⟨fun ⟨_, z, hzS, huz⟩ ↦ ⟨z, hzS, huz.symm⟩, fun ⟨z, hzS, hzu⟩ ↦ ?_⟩
  exact ⟨fun huS ↦ hS hzS huS hzu.ne hzu, z, hzS, hzu.symm⟩

/-- Every vertex in `setNeighbor G Cᶜ` belongs to `C`. -/
lemma setNeighbor_compl_subset {G : SimpleGraph V} {C : Set V} :
    setNeighbor G Cᶜ ⊆ C :=
  fun _ hu ↦ not_not.mp hu.2

/-- Minimum incident edge weight $\nu_S(u) = \min \{\omega(u z) \mid z \in S \cap N_G(u)\}$ from
`u` to `S`. -/
noncomputable def nuS (G : SimpleGraph V) (ω : Sym2 V → ℕ) (S : Set V) (u : V) : ℕ :=
  sInf ((fun z ↦ ω s(u, z)) '' (S ∩ G.neighborSet u))

/-- Definitional expansion of `nuS`. -/
lemma nuS_def (G : SimpleGraph V) (ω : Sym2 V → ℕ) (S : Set V) (u : V) :
    nuS G ω S u = sInf ((fun z ↦ ω s(u, z)) '' (S ∩ G.neighborSet u)) := by rfl

/-- If `u ∈ setNeighbor G S`, then `nuS G ω S u` is attained at some neighbor `z ∈ S ∩ N_G(u)`. -/
lemma exists_mem_nuS_eq {G : SimpleGraph V} {ω : Sym2 V → ℕ} {S : Set V} {u : V}
    (hu : u ∈ setNeighbor G S) :
    ∃ z ∈ S ∩ G.neighborSet u, nuS G ω S u = ω s(u, z) := by
  obtain ⟨-, z₀, hz₀S, huz₀⟩ := mem_setNeighbor_iff.mp hu
  have hne : ((fun z ↦ ω s(u, z)) '' (S ∩ G.neighborSet u)).Nonempty :=
    ⟨ω s(u, z₀), z₀, ⟨hz₀S, huz₀⟩, rfl⟩
  obtain ⟨z, hz, hval⟩ := Nat.sInf_mem hne
  exact ⟨z, hz, hval.symm⟩

/-- `nuS G ω S u` is at most `ω s(u, z)` for every `z ∈ S` adjacent to `u`. -/
lemma nuS_le {G : SimpleGraph V} {ω : Sym2 V → ℕ} {S : Set V} {u z : V}
    (hz : z ∈ S) (hadj : G.Adj u z) :
    nuS G ω S u ≤ ω s(u, z) :=
  Nat.sInf_le ⟨z, ⟨hz, hadj⟩, rfl⟩

/-- Under positive edge weights, `nuS G ω S u > 0` for every `u ∈ setNeighbor G S`. -/
lemma nuS_pos {G : SimpleGraph V} {ω : Sym2 V → ℕ} {S : Set V} {u : V}
    (hω : IsPosEdgeWeight G ω) (hu : u ∈ setNeighbor G S) :
    0 < nuS G ω S u := by
  obtain ⟨z, ⟨_, hadj⟩, hval⟩ := exists_mem_nuS_eq hu
  rw [hval]
  exact hω hadj

/-- The auxiliary subgraph $G_S$ on `↑Sᶜ = {x : V // x ∉ S}` obtained from the induced subgraph on
`V \ S` by deleting every edge `x y` with `x ∈ N_G(S)` and `ω(x y) ≥ ν_S(x)` (symmetrically for
`y`). -/
def graphS (G : SimpleGraph V) (ω : Sym2 V → ℕ) (S : Set V) : SimpleGraph ↑Sᶜ where
  Adj x y :=
    G.Adj x.1 y.1 ∧
      (x.1 ∈ setNeighbor G S → ω s(x.1, y.1) < nuS G ω S x.1) ∧
      (y.1 ∈ setNeighbor G S → ω s(x.1, y.1) < nuS G ω S y.1)
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.2, by rw [Sym2.eq_swap]; exact h.2.1⟩⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

/-- Definitional expansion of adjacency in `graphS G ω S`. -/
@[simp, grind =]
lemma graphS_adj {G : SimpleGraph V} {ω : Sym2 V → ℕ} {S : Set V} {x y : ↑Sᶜ} :
    (graphS G ω S).Adj x y ↔
      G.Adj x.1 y.1 ∧
        (x.1 ∈ setNeighbor G S → ω s(x.1, y.1) < nuS G ω S x.1) ∧
        (y.1 ∈ setNeighbor G S → ω s(x.1, y.1) < nuS G ω S y.1) := Iff.rfl

/-- `graphS G ω S` is a spanning subgraph of the induced subgraph `G.induce Sᶜ`. -/
lemma graphS_le_induce (G : SimpleGraph V) (ω : Sym2 V → ℕ) (S : Set V) :
    graphS G ω S ≤ G.induce Sᶜ :=
  fun _ _ h ↦ h.1

/-- Canonical graph homomorphism from `graphS G ω S` to `G`. -/
@[expose] def graphSHom (G : SimpleGraph V) (ω : Sym2 V → ℕ) (S : Set V) : graphS G ω S →g G where
  toFun := Subtype.val
  map_rel' h := (graphS_adj.mp h).1

@[simp]
lemma graphSHom_apply (G : SimpleGraph V) (ω : Sym2 V → ℕ) (S : Set V) (x : ↑Sᶜ) :
    graphSHom G ω S x = x.1 := by rfl

/-- A walk `p : G.Walk w x` is a cover bridge path for a vertex cover `C` if `p` is a simple path
of length at least `1`, all vertices of `p` before `x` avoid `N_G(V \ C)`, and the last edge of `p`
has weight strictly less than `ν_{V \ C}(x)`. -/
def IsCoverBridgePath (G : SimpleGraph V) (ω : Sym2 V → ℕ) (C : Set V) {w x : V}
    (p : G.Walk w x) : Prop :=
  p.IsPath ∧ 1 ≤ p.length ∧ (∀ i < p.length, p.getVert i ∉ setNeighbor G Cᶜ) ∧
    ω s(p.getVert (p.length - 1), x) < nuS G ω Cᶜ x

/-- Definitional expansion of `IsCoverBridgePath`. -/
lemma isCoverBridgePath_def (G : SimpleGraph V) (ω : Sym2 V → ℕ) (C : Set V) {w x : V}
    (p : G.Walk w x) :
    IsCoverBridgePath G ω C p =
      (p.IsPath ∧ 1 ≤ p.length ∧ (∀ i < p.length, p.getVert i ∉ setNeighbor G Cᶜ) ∧
        ω s(p.getVert (p.length - 1), x) < nuS G ω Cᶜ x) := by rfl

/-- Unfolding equivalence for `IsCoverBridgePath`. -/
@[simp, grind =]
lemma isCoverBridgePath_iff {G : SimpleGraph V} {ω : Sym2 V → ℕ} {C : Set V} {w x : V}
    {p : G.Walk w x} :
    IsCoverBridgePath G ω C p ↔
      p.IsPath ∧ 1 ≤ p.length ∧ (∀ i < p.length, p.getVert i ∉ setNeighbor G Cᶜ) ∧
        ω s(p.getVert (p.length - 1), x) < nuS G ω Cᶜ x := Iff.rfl

/-- A vertex cover `C` of `G` is a strong vertex cover of `G_ω` if `C ≠ V` and either `C` is a
minimal vertex cover of `G` or every `w ∈ C \ N_G(V \ C)` admits a cover bridge path to some
`x ∈ N_G(V \ C)`. -/
def IsStrongVertexCover (G : SimpleGraph V) (ω : Sym2 V → ℕ) (C : Set V) : Prop :=
  G.IsVertexCover C ∧ C ≠ Set.univ ∧
    (G.IsMinimalVertexCover C ∨
      ∀ w ∈ C \ setNeighbor G Cᶜ, ∃ x ∈ setNeighbor G Cᶜ, ∃ p : G.Walk w x,
        IsCoverBridgePath G ω C p)

/-- Definitional expansion of `IsStrongVertexCover`. -/
lemma isStrongVertexCover_def (G : SimpleGraph V) (ω : Sym2 V → ℕ) (C : Set V) :
    IsStrongVertexCover G ω C =
      (G.IsVertexCover C ∧ C ≠ Set.univ ∧
        (G.IsMinimalVertexCover C ∨
          ∀ w ∈ C \ setNeighbor G Cᶜ, ∃ x ∈ setNeighbor G Cᶜ, ∃ p : G.Walk w x,
            IsCoverBridgePath G ω C p)) := by rfl

/-- Unfolding equivalence for `IsStrongVertexCover`. -/
@[simp, grind =]
lemma isStrongVertexCover_iff {G : SimpleGraph V} {ω : Sym2 V → ℕ} {C : Set V} :
    IsStrongVertexCover G ω C ↔
      G.IsVertexCover C ∧ C ≠ Set.univ ∧
        (G.IsMinimalVertexCover C ∨
          ∀ w ∈ C \ setNeighbor G Cᶜ, ∃ x ∈ setNeighbor G Cᶜ, ∃ p : G.Walk w x,
            IsCoverBridgePath G ω C p) := Iff.rfl

/-- Characterization of minimal vertex covers in terms of `C \ setNeighbor G Cᶜ = ∅`: a vertex
cover `C` is minimal iff every vertex of `C` is adjacent to some vertex outside `C`. -/
lemma isMinimalVertexCover_iff_sdiff_setNeighbor_compl_eq_empty {G : SimpleGraph V} {C : Set V} :
    G.IsMinimalVertexCover C ↔ G.IsVertexCover C ∧ C \ setNeighbor G Cᶜ = ∅ := by
  rw [SimpleGraph.isMinimalVertexCover_iff]
  refine and_congr_right fun hC ↦ ?_
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hmin w ⟨hwC, hwN⟩ ↦ ?_, fun hall D hD hDC w hwC ↦ ?_⟩
  · simp only [mem_setNeighbor_iff, Set.mem_compl_iff, not_not] at hwN
    push Not at hwN
    have hcover' : G.IsVertexCover (C \ {w}) := by
      intro a b hab
      rcases hC hab with haC | hbC
      · by_cases haw : a = w
        · subst haw
          exact Or.inr ⟨not_not.mp fun hbC ↦ hwN hwC b hbC hab, hab.ne.symm⟩
        · exact Or.inl ⟨haC, haw⟩
      · by_cases hbw : b = w
        · subst hbw
          exact Or.inl ⟨not_not.mp fun haC ↦ hwN hwC a haC hab.symm, hab.ne⟩
        · exact Or.inr ⟨hbC, hbw⟩
    have hsub := hmin hcover' Set.sdiff_subset
    exact (hsub hwC).2 rfl
  · by_contra hwD
    have hwN : w ∈ setNeighbor G Cᶜ := by
      by_contra hnot
      exact hall w ⟨hwC, hnot⟩
    obtain ⟨-, z, hzCc, hwz⟩ := mem_setNeighbor_iff.mp hwN
    rcases hD hwz with hwD' | hzD
    · exact hwD hwD'
    · exact hzCc (hDC hzD)

/-- Equivalent bridge-only characterization of `IsStrongVertexCover`: since a minimal vertex cover
has `C \ setNeighbor G Cᶜ = ∅`, the minimal-cover disjunct is subsumed by universal quantification
over `w ∈ C \ setNeighbor G Cᶜ`. -/
lemma isStrongVertexCover_iff_forall_bridge {G : SimpleGraph V} {ω : Sym2 V → ℕ} {C : Set V} :
    IsStrongVertexCover G ω C ↔
      G.IsVertexCover C ∧ C ≠ Set.univ ∧
        ∀ w ∈ C \ setNeighbor G Cᶜ, ∃ x ∈ setNeighbor G Cᶜ, ∃ p : G.Walk w x,
          IsCoverBridgePath G ω C p := by
  rw [isStrongVertexCover_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, Or.inr⟩
  rintro (hmin | hbr)
  · have hemp := (isMinimalVertexCover_iff_sdiff_setNeighbor_compl_eq_empty.mp hmin).2
    intro w hw
    rw [hemp] at hw
    exact hw.elim
  · exact hbr

/-- A vertex `u` is a special vertex of a vertex cover `C` if `u` is the second vertex `w_2` of a
cover bridge path `w = w_1 → w_2 → w_3 → ⋯ → w_k = x` of length at least `2` from some
`w ∈ C \ N_G(V \ C)` to some `x ∈ N_G(V \ C)` satisfying `ω(w_1 w_2) = ω(w_2 w_3)`. -/
def IsSpecialVertexOfCover (G : SimpleGraph V) (ω : Sym2 V → ℕ) (C : Set V) (u : V) : Prop :=
  ∃ w ∈ C \ setNeighbor G Cᶜ, ∃ x ∈ setNeighbor G Cᶜ, ∃ p : G.Walk w x,
    IsCoverBridgePath G ω C p ∧ 2 ≤ p.length ∧ p.getVert 1 = u ∧
      ω s(p.getVert 0, p.getVert 1) = ω s(p.getVert 1, p.getVert 2)

/-- Definitional expansion of `IsSpecialVertexOfCover`. -/
lemma isSpecialVertexOfCover_def (G : SimpleGraph V) (ω : Sym2 V → ℕ) (C : Set V) (u : V) :
    IsSpecialVertexOfCover G ω C u =
      (∃ w ∈ C \ setNeighbor G Cᶜ, ∃ x ∈ setNeighbor G Cᶜ, ∃ p : G.Walk w x,
        IsCoverBridgePath G ω C p ∧ 2 ≤ p.length ∧ p.getVert 1 = u ∧
          ω s(p.getVert 0, p.getVert 1) = ω s(p.getVert 1, p.getVert 2)) := by rfl

/-- Unfolding equivalence for `IsSpecialVertexOfCover`. -/
@[simp, grind =]
lemma isSpecialVertexOfCover_iff {G : SimpleGraph V} {ω : Sym2 V → ℕ} {C : Set V} {u : V} :
    IsSpecialVertexOfCover G ω C u ↔
      ∃ w ∈ C \ setNeighbor G Cᶜ, ∃ x ∈ setNeighbor G Cᶜ, ∃ p : G.Walk w x,
        IsCoverBridgePath G ω C p ∧ 2 ≤ p.length ∧ p.getVert 1 = u ∧
          ω s(p.getVert 0, p.getVert 1) = ω s(p.getVert 1, p.getVert 2) := Iff.rfl

/-- The number $s(C)$ of special vertices of a vertex cover `C`. -/
noncomputable def sCover (G : SimpleGraph V) (ω : Sym2 V → ℕ) (C : Set V) : ℕ :=
  {u : V | IsSpecialVertexOfCover G ω C u}.ncard

/-- Definitional expansion of `sCover`. -/
lemma sCover_def (G : SimpleGraph V) (ω : Sym2 V → ℕ) (C : Set V) :
    sCover G ω C = {u : V | IsSpecialVertexOfCover G ω C u}.ncard := by rfl

/-- A vertex `w` is a special vertex of a rooted graph `(G_ω, v)` if there is a simple path
`u → w → x → ⋯ → v` of length at least `2` to `v` with `ω(u w) = ω(w x)`. -/
def IsSpecialVertexOfRoot (G : SimpleGraph V) (ω : Sym2 V → ℕ) (v w : V) : Prop :=
  ∃ (u : V) (p : G.Walk u v),
    p.IsPath ∧ 2 ≤ p.length ∧ p.getVert 1 = w ∧
      ω s(p.getVert 0, p.getVert 1) = ω s(p.getVert 1, p.getVert 2)

/-- Definitional expansion of `IsSpecialVertexOfRoot`. -/
lemma isSpecialVertexOfRoot_def (G : SimpleGraph V) (ω : Sym2 V → ℕ) (v w : V) :
    IsSpecialVertexOfRoot G ω v w =
      (∃ (u : V) (p : G.Walk u v),
        p.IsPath ∧ 2 ≤ p.length ∧ p.getVert 1 = w ∧
          ω s(p.getVert 0, p.getVert 1) = ω s(p.getVert 1, p.getVert 2)) := by rfl

/-- Unfolding equivalence for `IsSpecialVertexOfRoot`. -/
@[simp, grind =]
lemma isSpecialVertexOfRoot_iff {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v w : V} :
    IsSpecialVertexOfRoot G ω v w ↔
      ∃ (u : V) (p : G.Walk u v),
        p.IsPath ∧ 2 ≤ p.length ∧ p.getVert 1 = w ∧
          ω s(p.getVert 0, p.getVert 1) = ω s(p.getVert 1, p.getVert 2) := Iff.rfl

/-- The number $s(v, G_\omega)$ of special vertices of a rooted graph `(G_ω, v)`. -/
noncomputable def sRoot (G : SimpleGraph V) (ω : Sym2 V → ℕ) (v : V) : ℕ :=
  {w : V | IsSpecialVertexOfRoot G ω v w}.ncard

/-- Definitional expansion of `sRoot`. -/
lemma sRoot_def (G : SimpleGraph V) (ω : Sym2 V → ℕ) (v : V) :
    sRoot G ω v = {w : V | IsSpecialVertexOfRoot G ω v w}.ncard := by rfl

end Definitions

end Papers.arxiv_2509_04774

end
