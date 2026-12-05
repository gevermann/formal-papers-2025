module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import PaperLib.Combinatorics.Hypergraph.BergePath
public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.Metric
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.Combinatorics.Hypergraph.TreeLike

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Hypergraph Operations and Structural Predicates for Avoider–Enforcer Games

Foundational hypergraph operations and structural predicates on `Hypergraph V` for the
Avoider–Enforcer positional game formalization of `arXiv:2503.21672`:

- Transversal dual `hypergraphDual` ($H^T$), Avoider-move contraction `contractVertex` ($H^{+x}$)
  and `contractSet` ($H^{+X}$), Enforcer-move deletion `deleteVertex` ($H^{-y}$), and hypergraph
  union `hypergraphUnion` ($H_1 \cup H_2$) and disjoint sum `hypergraphSum`.
- Indistinguishable vertices `AreIndistinguishable`, parity predicates `IsEven` / `IsOdd`,
  leaf-edges `IsLeafEdge`, cut vertices `IsCutVertex` / `IsNonCutVertex`, and bridges between
  `SimpleGraph` and `2`-uniform `Hypergraph`.

## Main declarations

- `Papers.arxiv_2503_21672.hypergraphDual`, `Papers.arxiv_2503_21672.contractVertex`,
  `Papers.arxiv_2503_21672.contractSet`, `Papers.arxiv_2503_21672.deleteVertex`,
  `Papers.arxiv_2503_21672.hypergraphUnion`, `Papers.arxiv_2503_21672.hypergraphSum`
- `Papers.arxiv_2503_21672.AreIndistinguishable`,
  `Papers.arxiv_2503_21672.contractVertex_deleteVertex_eq_of_indistinguishable`
- `Papers.arxiv_2503_21672.IsEven`, `Papers.arxiv_2503_21672.IsOdd`,
  `Papers.arxiv_2503_21672.IsLeafEdge`, `Papers.arxiv_2503_21672.IsCutVertex`,
  `Papers.arxiv_2503_21672.IsNonCutVertex`
- `Papers.arxiv_2503_21672.toSimpleGraph`,
  `Papers.arxiv_2503_21672.toSimpleGraph_toHypergraphMap`

## Source correspondence

- `main.tex` (`arXiv:2503.21672`, Section `\ref{sec:general}`,
  lines 146–171, 449–462): hypergraph terminology, $H^T$, $H^{+x}$, $H^{-y}$, $H_1 \cup H_2$,
  leaf-edges, cut vertices, and indistinguishable vertices.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

section ParityAndBasic

variable {V : Type*}

/-- A hypergraph `H` is *even* if its vertex set is finite and has even cardinality. -/
def IsEven (H : Hypergraph V) : Prop :=
  V(H).Finite ∧ Even H.order

/-- Definitional unfolding of `IsEven`. -/
lemma isEven_def (H : Hypergraph V) : IsEven H ↔ V(H).Finite ∧ Even H.order := by
  exact Iff.rfl

/-- A hypergraph `H` is *odd* if its vertex set is finite and has odd cardinality. -/
def IsOdd (H : Hypergraph V) : Prop :=
  V(H).Finite ∧ Odd H.order

/-- Definitional unfolding of `IsOdd`. -/
lemma isOdd_def (H : Hypergraph V) : IsOdd H ↔ V(H).Finite ∧ Odd H.order := by
  exact Iff.rfl

/-- Every finite hypergraph is either even or odd. -/
theorem isEven_or_isOdd {H : Hypergraph V} (hV : V(H).Finite) :
    IsEven H ∨ IsOdd H := by
  rcases Nat.even_or_odd H.order with h | h
  · exact Or.inl ⟨hV, h⟩
  · exact Or.inr ⟨hV, h⟩

/-- No hypergraph is both even and odd. -/
theorem not_isEven_and_isOdd {H : Hypergraph V} : ¬ (IsEven H ∧ IsOdd H) := by
  rintro ⟨⟨_, he⟩, ⟨_, ho⟩⟩
  exact (Nat.not_odd_iff_even.mpr he) ho

/-- A finite hypergraph is odd if and only if it is not even. -/
theorem isOdd_iff_not_isEven {H : Hypergraph V} (hV : V(H).Finite) :
    IsOdd H ↔ ¬ IsEven H :=
  ⟨fun ho he ↦ not_isEven_and_isOdd ⟨he, ho⟩,
    fun hne ↦ (isEven_or_isOdd hV).resolve_left hne⟩

/-- An odd hypergraph has nonempty vertex set. -/
theorem IsOdd.nonempty_vertexSet {H : Hypergraph V} (h : IsOdd H) : V(H).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 : H.order = 0 := by simp [Hypergraph.order_def, hne]
  have : Odd 0 := h0 ▸ h.2
  simp at this

/-- An edge `e ∈ E(H)` is a *leaf-edge* of `H` if at most one vertex in `e` has degree strictly
greater than `1` in `H`. -/
def IsLeafEdge (H : Hypergraph V) (e : Set V) : Prop :=
  e ∈ E(H) ∧ {v ∈ e | 1 < H.degree v}.Subsingleton

/-- Definitional unfolding of `IsLeafEdge`. -/
lemma isLeafEdge_def (H : Hypergraph V) (e : Set V) :
    IsLeafEdge H e ↔ e ∈ E(H) ∧ {v ∈ e | 1 < H.degree v}.Subsingleton := by
  exact Iff.rfl

/-- Characterization of `IsLeafEdge`. -/
@[grind =]
theorem isLeafEdge_iff {H : Hypergraph V} {e : Set V} :
    IsLeafEdge H e ↔ e ∈ E(H) ∧ {v ∈ e | 1 < H.degree v}.Subsingleton := by
  exact Iff.rfl

end ParityAndBasic

section Operators

variable {V W : Type*}

private lemma sdiff_singleton_eq_self {α : Type*} {s : Set α} {x : α} (hx : x ∉ s) :
    s \ {x} = s := by
  ext y
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro hy rfl
  exact hx hy

/-- The *transversal dual* $H^T$ of a hypergraph `H`: same vertex set `V(H)`, whose hyperedges
are the subsets `T ⊆ V(H)` that intersect every edge of `H` (transversals of `H`). -/
def hypergraphDual (H : Hypergraph V) : Hypergraph V where
  vertexSet := V(H)
  edgeSet := {T : Set V | T ⊆ V(H) ∧ H.IsVertexCover T}
  subset_vertexSet_of_mem_edgeSet' _ hT := hT.1

/-- Definitional unfolding of `hypergraphDual`. -/
lemma hypergraphDual_def (H : Hypergraph V) :
    hypergraphDual H =
      { vertexSet := V(H)
        edgeSet := {T : Set V | T ⊆ V(H) ∧ H.IsVertexCover T}
        subset_vertexSet_of_mem_edgeSet' := fun _ hT ↦ hT.1 } := by
  rfl

@[simp]
theorem hypergraphDual_vertexSet (H : Hypergraph V) :
    V(hypergraphDual H) = V(H) := by
  rfl

@[simp, grind =]
theorem mem_hypergraphDual_edgeSet_iff {H : Hypergraph V} {T : Set V} :
    T ∈ E(hypergraphDual H) ↔ T ⊆ V(H) ∧ H.IsVertexCover T := by
  exact Iff.rfl

/-- The empty set is an edge of $H^T$ if and only if `E(H) = ∅`. -/
theorem empty_mem_hypergraphDual_edgeSet_iff (H : Hypergraph V) :
    ∅ ∈ E(hypergraphDual H) ↔ E(H) = ∅ := by
  simp [Hypergraph.isVertexCover_iff, Set.eq_empty_iff_forall_notMem]

/-- Removing a vertex set `X` as Avoider's picks: $H^{+X}$ has vertex set `V(H) \ X` and
edge set `{e \ X | e ∈ E(H)}`. -/
def contractSet (H : Hypergraph V) (X : Set V) : Hypergraph V where
  vertexSet := V(H) \ X
  edgeSet := (fun e : Set V ↦ e \ X) '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩
    exact Set.sdiff_subset_sdiff_left (H.subset_vertexSet_of_mem_edgeSet he)

/-- Definitional unfolding of `contractSet`. -/
lemma contractSet_def (H : Hypergraph V) (X : Set V) :
    contractSet H X =
      { vertexSet := V(H) \ X
        edgeSet := (fun e : Set V ↦ e \ X) '' E(H)
        subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, he, h⟩ ↦
          h ▸ Set.sdiff_subset_sdiff_left (H.subset_vertexSet_of_mem_edgeSet he) } := by
  rfl

@[simp]
theorem contractSet_vertexSet (H : Hypergraph V) (X : Set V) :
    V(contractSet H X) = V(H) \ X := by
  rfl

@[simp, grind =]
theorem mem_contractSet_edgeSet_iff {H : Hypergraph V} {X e : Set V} :
    e ∈ E(contractSet H X) ↔ ∃ e₀ ∈ E(H), e₀ \ X = e := by
  exact Iff.rfl

@[simp]
theorem contractSet_empty (H : Hypergraph V) : contractSet H ∅ = H := by
  ext <;> simp

theorem contractSet_contractSet (H : Hypergraph V) (X Y : Set V) :
    contractSet (contractSet H X) Y = contractSet H (X ∪ Y) := by
  ext v
  · simp [Set.sdiff_sdiff]
  · simp only [mem_contractSet_edgeSet_iff]
    constructor
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
      exact ⟨e₀, he₀, Set.sdiff_sdiff.symm⟩
    · rintro ⟨e₀, he₀, rfl⟩
      exact ⟨e₀ \ X, ⟨e₀, he₀, rfl⟩, Set.sdiff_sdiff⟩

/-- Avoider's vertex-update operator $H^{+x}$: removes `x` from `V(H)` and removes `x` from every
hyperedge of `H`. -/
def contractVertex (H : Hypergraph V) (x : V) : Hypergraph V :=
  contractSet H {x}

/-- Definitional unfolding of `contractVertex`. -/
lemma contractVertex_def (H : Hypergraph V) (x : V) :
    contractVertex H x = contractSet H {x} := by
  rfl

@[simp]
theorem contractVertex_vertexSet (H : Hypergraph V) (x : V) :
    V(contractVertex H x) = V(H) \ {x} := by
  rfl

@[simp, grind =]
theorem mem_contractVertex_edgeSet_iff {H : Hypergraph V} {x : V} {e : Set V} :
    e ∈ E(contractVertex H x) ↔ ∃ e₀ ∈ E(H), e₀ \ {x} = e := by
  exact Iff.rfl

theorem finite_vertexSet_contractVertex {H : Hypergraph V} (hV : V(H).Finite) (x : V) :
    V(contractVertex H x).Finite :=
  hV.sdiff

theorem order_contractVertex_of_mem {H : Hypergraph V} (hV : V(H).Finite) {x : V}
    (hx : x ∈ V(H)) : (contractVertex H x).order + 1 = H.order := by
  have hins : insert x (V(H) \ {x}) = V(H) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hz, _⟩) <;> assumption
    · intro hz
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr ⟨hz, hzx⟩
  have hnc := Set.ncard_insert_of_notMem (fun h : x ∈ V(H) \ {x} ↦ h.2 rfl) hV.sdiff
  rw [hins] at hnc
  rw [Hypergraph.order_def, contractVertex_vertexSet, Hypergraph.order_def, hnc]

/-- Enforcer's vertex-deletion operator $H^{-y}$: removes `y` from `V(H)` and drops every
hyperedge of `H` containing `y`. Equivalently, `H.induce (V(H) \ {y})`. -/
def deleteVertex (H : Hypergraph V) (y : V) : Hypergraph V :=
  H.induce (V(H) \ {y})

/-- Definitional unfolding of `deleteVertex`. -/
lemma deleteVertex_def (H : Hypergraph V) (y : V) :
    deleteVertex H y = H.induce (V(H) \ {y}) := by
  rfl

@[simp]
theorem deleteVertex_vertexSet (H : Hypergraph V) (y : V) :
    V(deleteVertex H y) = V(H) \ {y} := by
  simp [deleteVertex_def]

@[simp, grind =]
theorem mem_deleteVertex_edgeSet_iff {H : Hypergraph V} {y : V} {e : Set V} :
    e ∈ E(deleteVertex H y) ↔ e ∈ E(H) ∧ y ∉ e := by
  simp only [deleteVertex_def, Hypergraph.mem_induce_edgeSet_iff]
  refine and_congr_right fun he ↦ ?_
  constructor
  · intro hsub hy
    exact (hsub hy).2 (Set.mem_singleton y)
  · intro hy x hx
    exact ⟨H.mem_vertexSet_of_mem_edgeSet he hx, fun hxy ↦ hy (hxy ▸ hx)⟩

theorem finite_vertexSet_deleteVertex {H : Hypergraph V} (hV : V(H).Finite) (y : V) :
    V(deleteVertex H y).Finite := by
  rw [deleteVertex_vertexSet]
  exact hV.sdiff

theorem order_deleteVertex_of_mem {H : Hypergraph V} (hV : V(H).Finite) {y : V}
    (hy : y ∈ V(H)) : (deleteVertex H y).order + 1 = H.order := by
  have hins : insert y (V(H) \ {y}) = V(H) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hz, _⟩) <;> assumption
    · intro hz
      by_cases hzy : z = y
      · exact Or.inl hzy
      · exact Or.inr ⟨hz, hzy⟩
  have hnc := Set.ncard_insert_of_notMem (fun h : y ∈ V(H) \ {y} ↦ h.2 rfl) hV.sdiff
  rw [hins] at hnc
  rw [Hypergraph.order_def, deleteVertex_vertexSet, Hypergraph.order_def, hnc]

theorem deleteVertex_isSubhypergraph (H : Hypergraph V) (y : V) :
    (deleteVertex H y).IsSubhypergraph H :=
  H.isSubhypergraph_induce _

theorem deleteVertex_isBounded {H : Hypergraph V} {k : ℕ} (hb : H.IsBounded k) (y : V) :
    (deleteVertex H y).IsBounded k :=
  hb.induce _

theorem deleteVertex_isUniform {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) (y : V) :
    (deleteVertex H y).IsUniform r := by
  intro e he
  exact hu e (mem_deleteVertex_edgeSet_iff.mp he).1

theorem deleteVertex_isLinear {H : Hypergraph V} (hlin : H.IsLinear) (y : V) :
    (deleteVertex H y).IsLinear := by
  rw [Hypergraph.isLinear_def]
  intro e₁ he₁ e₂ he₂ hne
  exact hlin.inter_subsingleton (mem_deleteVertex_edgeSet_iff.mp he₁).1
    (mem_deleteVertex_edgeSet_iff.mp he₂).1 hne

theorem deleteVertex_comm (H : Hypergraph V) (x y : V) :
    deleteVertex (deleteVertex H x) y = deleteVertex (deleteVertex H y) x := by
  ext v
  · simp [Set.mem_sdiff, and_comm, and_left_comm]
  · simp [and_comm, and_left_comm]

theorem contractVertex_comm (H : Hypergraph V) (x y : V) :
    contractVertex (contractVertex H x) y = contractVertex (contractVertex H y) x := by
  rw [contractVertex_def, contractVertex_def, contractSet_contractSet, Set.union_comm,
    ← contractSet_contractSet, ← contractVertex_def, ← contractVertex_def]

theorem contractVertex_deleteVertex_comm (H : Hypergraph V) {x y : V} (hxy : x ≠ y) :
    deleteVertex (contractVertex H x) y = contractVertex (deleteVertex H y) x := by
  ext v
  · simp [Set.mem_sdiff, and_comm, and_left_comm]
  · simp only [mem_deleteVertex_edgeSet_iff, mem_contractVertex_edgeSet_iff]
    constructor
    · rintro ⟨⟨e₀, he₀, rfl⟩, hny⟩
      refine ⟨e₀, ⟨he₀, fun hy ↦ hny ⟨hy, hxy.symm⟩⟩, rfl⟩
    · rintro ⟨e₀, ⟨he₀, hny⟩, rfl⟩
      exact ⟨⟨e₀, he₀, rfl⟩, fun hy ↦ hny hy.1⟩

/-- Every edge of $H^{-y}$ is also an edge of $H^{+y}$. -/
theorem deleteVertex_isSubhypergraph_contractVertex (H : Hypergraph V) (y : V) :
    (deleteVertex H y).IsSubhypergraph (contractVertex H y) := by
  refine ⟨by simp, fun e he ↦ ?_⟩
  rw [mem_deleteVertex_edgeSet_iff] at he
  exact mem_contractVertex_edgeSet_iff.mpr ⟨e, he.1, sdiff_singleton_eq_self he.2⟩

/-- Duality commutes with Avoider/Enforcer vertex moves: `(H^T)^{+x} = (H^{-x})^T`. -/
theorem contractVertex_hypergraphDual (H : Hypergraph V) (x : V) :
    contractVertex (hypergraphDual H) x = hypergraphDual (deleteVertex H x) := by
  ext T
  · simp
  · simp only [mem_contractVertex_edgeSet_iff, mem_hypergraphDual_edgeSet_iff,
      deleteVertex_vertexSet, Hypergraph.isVertexCover_iff, mem_deleteVertex_edgeSet_iff]
    constructor
    · rintro ⟨T₀, ⟨hT₀V, hT₀cov⟩, rfl⟩
      refine ⟨Set.sdiff_subset_sdiff_left hT₀V, fun e ⟨he, hxe⟩ ↦ ?_⟩
      obtain ⟨w, hwe, hwT₀⟩ := hT₀cov e he
      exact ⟨w, hwe, hwT₀, fun hwx ↦ hxe (hwx ▸ hwe)⟩
    · rintro ⟨hTV, hTcov⟩
      by_cases hxV : x ∈ V(H)
      · refine ⟨insert x T, ⟨Set.insert_subset hxV (hTV.trans Set.sdiff_subset), fun e he ↦ ?_⟩,
          ?_⟩
        · by_cases hxe : x ∈ e
          · exact ⟨x, hxe, Set.mem_insert x T⟩
          · obtain ⟨w, hwe, hwT⟩ := hTcov e ⟨he, hxe⟩
            exact ⟨w, hwe, Set.mem_insert_of_mem x hwT⟩
        · have hxT : x ∉ T := fun h ↦ (hTV h).2 (Set.mem_singleton x)
          simp [hxT]
      · refine ⟨T, ⟨hTV.trans Set.sdiff_subset, fun e he ↦ ?_⟩, ?_⟩
        · have hxe : x ∉ e := fun h ↦ hxV (H.mem_vertexSet_of_mem_edgeSet he h)
          exact hTcov e ⟨he, hxe⟩
        · have hxT : x ∉ T := fun h ↦ (hTV h).2 (Set.mem_singleton x)
          simp [hxT]

/-- Duality commutes with Enforcer/Avoider vertex moves: `(H^T)^{-y} = (H^{+y})^T`. -/
theorem deleteVertex_hypergraphDual (H : Hypergraph V) (y : V) :
    deleteVertex (hypergraphDual H) y = hypergraphDual (contractVertex H y) := by
  ext T
  · simp
  · simp only [mem_deleteVertex_edgeSet_iff, mem_hypergraphDual_edgeSet_iff,
      contractVertex_vertexSet, Hypergraph.isVertexCover_iff, mem_contractVertex_edgeSet_iff]
    constructor
    · rintro ⟨⟨hTV, hTcov⟩, hyT⟩
      refine ⟨Set.subset_sdiff_singleton hTV hyT, ?_⟩
      rintro _ ⟨e₀, he₀, rfl⟩
      obtain ⟨w, hwe₀, hwT⟩ := hTcov e₀ he₀
      exact ⟨w, ⟨hwe₀, fun hwy ↦ hyT (hwy ▸ hwT)⟩, hwT⟩
    · rintro ⟨hTV, hTcov⟩
      refine ⟨⟨hTV.trans Set.sdiff_subset, fun e₀ he₀ ↦ ?_⟩,
        fun h ↦ (hTV h).2 (Set.mem_singleton y)⟩
      obtain ⟨w, hw, hwT⟩ := hTcov (e₀ \ {y}) ⟨e₀, he₀, rfl⟩
      exact ⟨w, hw.1, hwT⟩

/-- Cut vertex predicate on a hypergraph: `y ∈ V(H)` is a cut vertex of connected `H` if `H^{-y}`
is not connected. -/
def IsCutVertex (H : Hypergraph V) (y : V) : Prop :=
  H.IsConnected ∧ y ∈ V(H) ∧ ¬ (deleteVertex H y).IsConnected

/-- Definitional unfolding of `IsCutVertex`. -/
lemma isCutVertex_def (H : Hypergraph V) (y : V) :
    IsCutVertex H y ↔ H.IsConnected ∧ y ∈ V(H) ∧ ¬ (deleteVertex H y).IsConnected := by
  exact Iff.rfl

/-- Non-cut vertex predicate: `y ∈ V(H)` is a non-cut vertex of connected `H` if `H^{-y}`
is connected. -/
def IsNonCutVertex (H : Hypergraph V) (y : V) : Prop :=
  H.IsConnected ∧ y ∈ V(H) ∧ (deleteVertex H y).IsConnected

/-- Definitional unfolding of `IsNonCutVertex`. -/
lemma isNonCutVertex_def (H : Hypergraph V) (y : V) :
    IsNonCutVertex H y ↔ H.IsConnected ∧ y ∈ V(H) ∧ (deleteVertex H y).IsConnected := by
  exact Iff.rfl

/-- In a connected hypergraph, `y ∈ V(H)` is a non-cut vertex iff it is not a cut vertex. -/
theorem isNonCutVertex_iff_not_isCutVertex {H : Hypergraph V} (hc : H.IsConnected) {y : V}
    (hy : y ∈ V(H)) : IsNonCutVertex H y ↔ ¬ IsCutVertex H y := by
  simp [isNonCutVertex_def, isCutVertex_def, hc, hy]

/-- The union $H_1 \cup H_2$ of two hypergraphs on `V`. -/
def hypergraphUnion (H₁ H₂ : Hypergraph V) : Hypergraph V where
  vertexSet := V(H₁) ∪ V(H₂)
  edgeSet := E(H₁) ∪ E(H₂)
  subset_vertexSet_of_mem_edgeSet' _ he :=
    he.elim (fun h ↦ (H₁.subset_vertexSet_of_mem_edgeSet h).trans Set.subset_union_left)
      fun h ↦ (H₂.subset_vertexSet_of_mem_edgeSet h).trans Set.subset_union_right

/-- Definitional unfolding of `hypergraphUnion`. -/
lemma hypergraphUnion_def (H₁ H₂ : Hypergraph V) :
    hypergraphUnion H₁ H₂ =
      { vertexSet := V(H₁) ∪ V(H₂)
        edgeSet := E(H₁) ∪ E(H₂)
        subset_vertexSet_of_mem_edgeSet' := fun _ he ↦
          he.elim (fun h ↦ (H₁.subset_vertexSet_of_mem_edgeSet h).trans Set.subset_union_left)
            fun h ↦ (H₂.subset_vertexSet_of_mem_edgeSet h).trans Set.subset_union_right } := by
  rfl

@[simp]
theorem hypergraphUnion_vertexSet (H₁ H₂ : Hypergraph V) :
    V(hypergraphUnion H₁ H₂) = V(H₁) ∪ V(H₂) := by
  rfl

@[simp]
theorem hypergraphUnion_edgeSet (H₁ H₂ : Hypergraph V) :
    E(hypergraphUnion H₁ H₂) = E(H₁) ∪ E(H₂) := by
  rfl

theorem hypergraphUnion_comm (H₁ H₂ : Hypergraph V) :
    hypergraphUnion H₁ H₂ = hypergraphUnion H₂ H₁ := by
  ext <;> simp [or_comm]

theorem hypergraphUnion_assoc (H₁ H₂ H₃ : Hypergraph V) :
    hypergraphUnion (hypergraphUnion H₁ H₂) H₃ = hypergraphUnion H₁ (hypergraphUnion H₂ H₃) := by
  ext <;> simp [or_assoc]

theorem finite_vertexSet_hypergraphUnion {H₁ H₂ : Hypergraph V} (h₁ : V(H₁).Finite)
    (h₂ : V(H₂).Finite) : V(hypergraphUnion H₁ H₂).Finite :=
  h₁.union h₂

theorem isSubhypergraph_hypergraphUnion_left (H₁ H₂ : Hypergraph V) :
    H₁.IsSubhypergraph (hypergraphUnion H₁ H₂) :=
  ⟨Set.subset_union_left, Set.subset_union_left⟩

theorem isSubhypergraph_hypergraphUnion_right (H₁ H₂ : Hypergraph V) :
    H₂.IsSubhypergraph (hypergraphUnion H₁ H₂) :=
  ⟨Set.subset_union_right, Set.subset_union_right⟩

theorem contractVertex_hypergraphUnion_left {H₁ H₂ : Hypergraph V} (hdisj : Disjoint V(H₁) V(H₂))
    {x : V} (hx : x ∈ V(H₁)) :
    contractVertex (hypergraphUnion H₁ H₂) x = hypergraphUnion (contractVertex H₁ x) H₂ := by
  have hx₂ : x ∉ V(H₂) := Set.disjoint_left.mp hdisj hx
  ext e
  · simp only [contractVertex_vertexSet, hypergraphUnion_vertexSet, Set.mem_sdiff, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1 | h2, hnx⟩
      · exact Or.inl ⟨h1, hnx⟩
      · exact Or.inr h2
    · rintro (⟨h1, hnx⟩ | h2)
      · exact ⟨Or.inl h1, hnx⟩
      · exact ⟨Or.inr h2, fun h ↦ hx₂ (h ▸ h2)⟩
  · simp only [mem_contractVertex_edgeSet_iff, hypergraphUnion_edgeSet, Set.mem_union]
    constructor
    · rintro ⟨e₀, he₀ | he₀, rfl⟩
      · exact Or.inl ⟨e₀, he₀, rfl⟩
      · refine Or.inr ?_
        have hnx : x ∉ e₀ := fun h ↦ hx₂ (H₂.mem_vertexSet_of_mem_edgeSet he₀ h)
        rwa [sdiff_singleton_eq_self hnx]
    · rintro (⟨e₀, he₀, rfl⟩ | he₀)
      · exact ⟨e₀, Or.inl he₀, rfl⟩
      · have hnx : x ∉ e := fun h ↦ hx₂ (H₂.mem_vertexSet_of_mem_edgeSet he₀ h)
        exact ⟨e, Or.inr he₀, sdiff_singleton_eq_self hnx⟩

theorem contractVertex_hypergraphUnion_right {H₁ H₂ : Hypergraph V} (hdisj : Disjoint V(H₁) V(H₂))
    {x : V} (hx : x ∈ V(H₂)) :
    contractVertex (hypergraphUnion H₁ H₂) x = hypergraphUnion H₁ (contractVertex H₂ x) := by
  rw [hypergraphUnion_comm, contractVertex_hypergraphUnion_left hdisj.symm hx, hypergraphUnion_comm]

theorem deleteVertex_hypergraphUnion_left {H₁ H₂ : Hypergraph V} (hdisj : Disjoint V(H₁) V(H₂))
    {y : V} (hy : y ∈ V(H₁)) :
    deleteVertex (hypergraphUnion H₁ H₂) y = hypergraphUnion (deleteVertex H₁ y) H₂ := by
  have hy₂ : y ∉ V(H₂) := Set.disjoint_left.mp hdisj hy
  ext e
  · simp only [deleteVertex_vertexSet, hypergraphUnion_vertexSet, Set.mem_sdiff, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1 | h2, hny⟩
      · exact Or.inl ⟨h1, hny⟩
      · exact Or.inr h2
    · rintro (⟨h1, hny⟩ | h2)
      · exact ⟨Or.inl h1, hny⟩
      · exact ⟨Or.inr h2, fun h ↦ hy₂ (h ▸ h2)⟩
  · simp only [mem_deleteVertex_edgeSet_iff, hypergraphUnion_edgeSet, Set.mem_union]
    constructor
    · rintro ⟨he | he, hny⟩
      · exact Or.inl ⟨he, hny⟩
      · exact Or.inr he
    · rintro (⟨he, hny⟩ | he)
      · exact ⟨Or.inl he, hny⟩
      · exact ⟨Or.inr he, fun hy' ↦ hy₂ (H₂.mem_vertexSet_of_mem_edgeSet he hy')⟩

theorem deleteVertex_hypergraphUnion_right {H₁ H₂ : Hypergraph V} (hdisj : Disjoint V(H₁) V(H₂))
    {y : V} (hy : y ∈ V(H₂)) :
    deleteVertex (hypergraphUnion H₁ H₂) y = hypergraphUnion H₁ (deleteVertex H₂ y) := by
  rw [hypergraphUnion_comm, deleteVertex_hypergraphUnion_left hdisj.symm hy, hypergraphUnion_comm]

theorem order_hypergraphUnion_of_disjoint {H₁ H₂ : Hypergraph V} (h₁ : V(H₁).Finite)
    (h₂ : V(H₂).Finite) (hdisj : Disjoint V(H₁) V(H₂)) :
    (hypergraphUnion H₁ H₂).order = H₁.order + H₂.order := by
  rw [Hypergraph.order_def, hypergraphUnion_vertexSet, Set.ncard_union_eq hdisj h₁ h₂,
    Hypergraph.order_def, Hypergraph.order_def]

/-- External disjoint union of two hypergraphs `H₁ : Hypergraph V₁` and `H₂ : Hypergraph V₂` on
`V₁ ⊕ V₂`. -/
def hypergraphSum (H₁ : Hypergraph V) (H₂ : Hypergraph W) : Hypergraph (V ⊕ W) :=
  hypergraphUnion (H₁.image Sum.inl) (H₂.image Sum.inr)

/-- Definitional unfolding of `hypergraphSum`. -/
lemma hypergraphSum_def (H₁ : Hypergraph V) (H₂ : Hypergraph W) :
    hypergraphSum H₁ H₂ = hypergraphUnion (H₁.image Sum.inl) (H₂.image Sum.inr) := by
  rfl

@[simp]
theorem hypergraphSum_vertexSet (H₁ : Hypergraph V) (H₂ : Hypergraph W) :
    V(hypergraphSum H₁ H₂) = Sum.inl '' V(H₁) ∪ Sum.inr '' V(H₂) := by
  rfl

@[simp]
theorem hypergraphSum_edgeSet (H₁ : Hypergraph V) (H₂ : Hypergraph W) :
    E(hypergraphSum H₁ H₂) =
      (Set.image Sum.inl '' E(H₁)) ∪ (Set.image Sum.inr '' E(H₂)) := by
  rfl

theorem disjoint_image_inl_inr (H₁ : Hypergraph V) (H₂ : Hypergraph W) :
    Disjoint V(H₁.image Sum.inl) V(H₂.image Sum.inr) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
  exact Sum.inl_ne_inr h.symm

/-- Two distinct vertices `x, y ∈ V(H)` are *indistinguishable* in `H` if swapping `x` and `y`
preserves membership in `E(H)` for every edge containing exactly one of them. -/
def AreIndistinguishable (H : Hypergraph V) (x y : V) : Prop :=
  x ∈ V(H) ∧ y ∈ V(H) ∧ x ≠ y ∧
    (∀ e ∈ E(H), x ∈ e → y ∉ e → insert y (e \ {x}) ∈ E(H)) ∧
    (∀ e ∈ E(H), y ∈ e → x ∉ e → insert x (e \ {y}) ∈ E(H))

/-- Definitional unfolding of `AreIndistinguishable`. -/
lemma areIndistinguishable_def (H : Hypergraph V) (x y : V) :
    AreIndistinguishable H x y ↔
      x ∈ V(H) ∧ y ∈ V(H) ∧ x ≠ y ∧
        (∀ e ∈ E(H), x ∈ e → y ∉ e → insert y (e \ {x}) ∈ E(H)) ∧
        (∀ e ∈ E(H), y ∈ e → x ∉ e → insert x (e \ {y}) ∈ E(H)) := by
  exact Iff.rfl

theorem AreIndistinguishable.symm {H : Hypergraph V} {x y : V} (h : AreIndistinguishable H x y) :
    AreIndistinguishable H y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

/-- If `x` and `y` are indistinguishable in `H`, then $H^{+x-y} = H^{+y-x}$. -/
theorem contractVertex_deleteVertex_eq_of_indistinguishable {H : Hypergraph V} {x y : V}
    (h : AreIndistinguishable H x y) :
    deleteVertex (contractVertex H x) y = deleteVertex (contractVertex H y) x := by
  have aux : ∀ {a b : V}, AreIndistinguishable H a b →
      E(deleteVertex (contractVertex H a) b) ⊆ E(deleteVertex (contractVertex H b) a) := by
    intro a b hab f hf
    rw [mem_deleteVertex_edgeSet_iff, mem_contractVertex_edgeSet_iff] at hf ⊢
    rcases hf with ⟨⟨e, he, rfl⟩, hbf⟩
    have hbe : b ∉ e := fun hbe ↦ hbf ⟨hbe, hab.2.2.1.symm⟩
    by_cases hae : a ∈ e
    · refine ⟨⟨insert b (e \ {a}), hab.2.2.2.1 e he hae hbe, ?_⟩, ?_⟩
      · ext z
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | ⟨hze, hza⟩, hzb⟩
          · exact False.elim (hzb rfl)
          · exact ⟨hze, hza⟩
        · rintro ⟨hze, hza⟩
          exact ⟨Or.inr ⟨hze, hza⟩, fun hzb ↦ hbe (hzb ▸ hze)⟩
      · intro ha'
        exact ha'.2 (Set.mem_singleton a)
    · refine ⟨⟨e, he, ?_⟩, fun hmem ↦ hae hmem.1⟩
      rw [sdiff_singleton_eq_self hae, sdiff_singleton_eq_self hbe]
  ext v
  · simp [Set.mem_sdiff, and_comm, and_left_comm]
  · exact ⟨fun hv ↦ aux h hv, fun hv ↦ aux h.symm hv⟩

end Operators

section SimpleGraphBridge

variable {V W : Type*}

private def isoToHypergraphEquiv {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    V(G₁.toHypergraph) ≃ V(G₂.toHypergraph) where
  toFun v := ⟨e v.1, (SimpleGraph.toHypergraph_vertexSet G₂).symm ▸ Set.mem_univ _⟩
  invFun w := ⟨e.symm w.1, (SimpleGraph.toHypergraph_vertexSet G₁).symm ▸ Set.mem_univ _⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)

/-- Hypergraph isomorphism induced by a graph isomorphism `e : G₁ ≃g G₂`. -/
def isoToHypergraphIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    G₁.toHypergraph.Iso G₂.toHypergraph :=
  Hypergraph.Iso.ofBijectiveEdges (isoToHypergraphEquiv e)
    (fun s hs ↦ by
      rcases (SimpleGraph.toHypergraph_edgeSet G₁ ▸ hs) with ⟨u, v, huv, rfl⟩
      have heq : Hypergraph.mapSet (isoToHypergraphEquiv e) ({u, v} : Set V) =
          ({e u, e v} : Set W) := by
        ext w
        rw [Hypergraph.mem_mapSet_iff]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.exists]
        constructor
        · rintro ⟨a, ha, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨u, (SimpleGraph.toHypergraph_vertexSet G₁).symm ▸ Set.mem_univ _,
              Or.inl rfl, rfl⟩
          · exact ⟨v, (SimpleGraph.toHypergraph_vertexSet G₁).symm ▸ Set.mem_univ _,
              Or.inr rfl, rfl⟩
      rw [heq, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
      exact e.map_rel_iff.mpr huv)
    (fun t ht ↦ by
      rcases (SimpleGraph.toHypergraph_edgeSet G₂ ▸ ht) with ⟨u, v, huv, rfl⟩
      have heq : Hypergraph.mapSet (isoToHypergraphEquiv e).symm ({u, v} : Set W) =
          ({e.symm u, e.symm v} : Set V) := by
        ext w
        rw [Hypergraph.mem_mapSet_iff]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.exists]
        constructor
        · rintro ⟨a, ha, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨u, (SimpleGraph.toHypergraph_vertexSet G₂).symm ▸ Set.mem_univ _,
              Or.inl rfl, rfl⟩
          · exact ⟨v, (SimpleGraph.toHypergraph_vertexSet G₂).symm ▸ Set.mem_univ _,
              Or.inr rfl, rfl⟩
      rw [heq, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
      exact e.symm.map_rel_iff.mpr huv)

private def deleteVertexToHypergraphEquiv (G : SimpleGraph V) (y : V) :
    V(deleteVertex G.toHypergraph y) ≃ V((G.induce {v : V | v ≠ y}).toHypergraph) where
  toFun v :=
    ⟨⟨v.1, by
        have hv := v.2
        simp only [deleteVertex_vertexSet, Set.mem_sdiff, Set.mem_singleton_iff] at hv
        exact hv.2⟩,
      (SimpleGraph.toHypergraph_vertexSet _).symm ▸ Set.mem_univ _⟩
  invFun w :=
    ⟨w.1.1, by
      rw [deleteVertex_vertexSet, Set.mem_sdiff, Set.mem_singleton_iff,
        SimpleGraph.toHypergraph_vertexSet]
      exact ⟨Set.mem_univ _, w.1.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Deleting a vertex from `G.toHypergraph` is isomorphic to
`(G.induce {v | v ≠ y}).toHypergraph`. -/
def deleteVertexToHypergraphIso (G : SimpleGraph V) (y : V) :
    (deleteVertex G.toHypergraph y).Iso (G.induce {v : V | v ≠ y}).toHypergraph :=
  Hypergraph.Iso.ofBijectiveEdges (deleteVertexToHypergraphEquiv G y)
    (fun e he ↦ by
      rw [mem_deleteVertex_edgeSet_iff, SimpleGraph.toHypergraph_edgeSet] at he
      rcases he with ⟨⟨u, v, huv, rfl⟩, hy⟩
      have hu : u ≠ y := fun h ↦ hy (h ▸ Set.mem_insert u {v})
      have hv : v ≠ y := fun h ↦ hy (h ▸ Set.mem_insert_of_mem u (Set.mem_singleton v))
      have heq : Hypergraph.mapSet (deleteVertexToHypergraphEquiv G y) ({u, v} : Set V) =
          ({⟨u, hu⟩, ⟨v, hv⟩} : Set {v : V // v ≠ y}) := by
        ext w
        rw [Hypergraph.mem_mapSet_iff]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.exists]
        constructor
        · rintro ⟨a, ha, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · refine ⟨u, ?_, Or.inl rfl, rfl⟩
            rw [deleteVertex_vertexSet, Set.mem_sdiff, Set.mem_singleton_iff,
              SimpleGraph.toHypergraph_vertexSet]
            exact ⟨Set.mem_univ _, hu⟩
          · refine ⟨v, ?_, Or.inr rfl, rfl⟩
            rw [deleteVertex_vertexSet, Set.mem_sdiff, Set.mem_singleton_iff,
              SimpleGraph.toHypergraph_vertexSet]
            exact ⟨Set.mem_univ _, hv⟩
      rw [heq, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
      exact huv)
    (fun e he ↦ by
      rcases (SimpleGraph.toHypergraph_edgeSet _ ▸ he) with ⟨u, v, huv, rfl⟩
      have heq : Hypergraph.mapSet (deleteVertexToHypergraphEquiv G y).symm
          ({u, v} : Set {v : V // v ≠ y}) = ({u.1, v.1} : Set V) := by
        ext w
        rw [Hypergraph.mem_mapSet_iff]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx | hx, rfl⟩
          · exact Or.inl (congrArg Subtype.val hx)
          · exact Or.inr (congrArg Subtype.val hx)
        · rintro (rfl | rfl)
          · exact ⟨⟨u, (SimpleGraph.toHypergraph_vertexSet _).symm ▸ Set.mem_univ _⟩,
              Or.inl rfl, rfl⟩
          · exact ⟨⟨v, (SimpleGraph.toHypergraph_vertexSet _).symm ▸ Set.mem_univ _⟩,
              Or.inr rfl, rfl⟩
      rw [heq, mem_deleteVertex_edgeSet_iff, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff]
      exact ⟨huv, by
        rintro (h | h)
        · exact u.2 h.symm
        · exact v.2 h.symm⟩)

/-- Underlying simple graph on `V(H)` formed by the `2`-element edges of a hypergraph `H`. -/
def toSimpleGraph (H : Hypergraph V) : SimpleGraph V(H) where
  Adj u v := u ≠ v ∧ ({u.1, v.1} : Set V) ∈ E(H)
  symm.symm _ _ h := ⟨h.1.symm, Set.pair_comm _ _ ▸ h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `toSimpleGraph`. -/
lemma toSimpleGraph_adj (H : Hypergraph V) (u v : V(H)) :
    (toSimpleGraph H).Adj u v ↔ u ≠ v ∧ ({u.1, v.1} : Set V) ∈ E(H) := by
  exact Iff.rfl

/-- If `H` is `2`-uniform, then embedding `toSimpleGraph H` via `Subtype.val` recovers `H`
identically. -/
theorem toSimpleGraph_toHypergraphMap {H : Hypergraph V} (hu : H.IsUniform 2) :
    (toSimpleGraph H).toHypergraphMap (Function.Embedding.subtype (· ∈ V(H))) = H := by
  ext x
  · simp [SimpleGraph.toHypergraphMap_vertexSet]
  · simp only [SimpleGraph.toHypergraphMap_edgeSet, Function.Embedding.coe_subtype,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, v, ⟨_, huv⟩, rfl⟩
      exact huv
    · intro hx
      have hx2 : x.ncard = 2 := hu.ncard_eq hx
      obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hx2
      have ha : a ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet hx (Set.mem_insert a {b})
      have hb : b ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet hx (Set.mem_insert_of_mem a rfl)
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨fun h ↦ hab (congrArg Subtype.val h), hx⟩, rfl⟩

/-- Transporting a disjoint sum of two simple graphs `(G₁ ⊕g G₂).toHypergraph` matches
`hypergraphSum G₁.toHypergraph G₂.toHypergraph`. -/
theorem sum_toHypergraph_eq_hypergraphSum (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    (G₁ ⊕g G₂).toHypergraph = hypergraphSum G₁.toHypergraph G₂.toHypergraph := by
  ext e
  · simp only [SimpleGraph.toHypergraph_vertexSet, hypergraphSum_vertexSet]
    cases e <;> simp
  · simp only [SimpleGraph.toHypergraph_edgeSet, hypergraphSum_edgeSet, Set.mem_ofPred_eq,
      Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      cases u with
      | inl u =>
        cases v with
        | inl v =>
          rw [SimpleGraph.sum_adj_inl] at huv
          exact Or.inl ⟨{u, v}, ⟨u, v, huv, rfl⟩, by ext z; cases z <;> simp⟩
        | inr v => simp [SimpleGraph.sum_adj] at huv
      | inr u =>
        cases v with
        | inl v => simp [SimpleGraph.sum_adj] at huv
        | inr v =>
          rw [SimpleGraph.sum_adj_inr] at huv
          exact Or.inr ⟨{u, v}, ⟨u, v, huv, rfl⟩, by ext z; cases z <;> simp⟩
    · rintro (⟨_, ⟨u, v, huv, rfl⟩, rfl⟩ | ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl u, Sum.inl v, SimpleGraph.sum_adj_inl.mpr huv,
          by ext z; cases z <;> simp⟩
      · exact ⟨Sum.inr u, Sum.inr v, SimpleGraph.sum_adj_inr.mpr huv,
          by ext z; cases z <;> simp⟩

end SimpleGraphBridge

end Papers.arxiv_2503_21672
