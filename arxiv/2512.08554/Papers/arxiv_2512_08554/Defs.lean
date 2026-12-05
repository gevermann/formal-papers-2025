module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Induced Tree and Path Polytopes of Chordal Graphs

This module defines the graph-theoretic and polyhedral objects studied in
Alexandre Dupont-Bouillard, *Extended formulations for induced tree and path polytopes of
chordal graphs* (`arXiv:2512.08554`), reusing canonical `Mathlib` and `PaperLib` carriers
(`SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.pathGraph`, `SimpleGraph.IsChordal`,
`SimpleGraph.quotientGraph`, `convexHull`, `extremePoints`, `Bornology.IsBounded`).

## Main definitions

- `ExtIdx`, `ExtVec`, `ExtIntVec`, `intToReal`: extended vertex-and-edge vector space
  `ℝ^(V ⊕ E(G))` and its integer lattice `ℤ^(V ⊕ E(G))`.
- `IsInducedTree`, `IsInducedPath`, `IsPathExtremity`, `IsPathInterior`: induced trees,
  induced paths, and path extremities/interior vertices.
- `extIncidenceInt`, `extIncidence`: extended incidence vectors `ξ^W = (χ^W, ζ^{E(W)})`.
- `conicHull`, `IsIntConeComb`, `IsHilbertBasisOf`, `HasIDP`, `IsBinaryPolytope`:
  polyhedral cones, Hilbert bases, integer decomposition property (IDP), and binary polytopes.
- `treeCone`, `treePolytopeSystem`, `inducedTreePolytope`: the cone `𝒞_T(G)`, system `𝒯(G)`,
  and induced tree polytope.
- `pathCone`, `pathPolytopeSystem`, `inducedPathPolytope`, `pathInequalityVec`:
  the cone `𝒞_P(G)`, system `𝒫(G)`, induced path polytope, and clique-orbit inequalities.
- `commonNeighbors`, `IsOrbitDefiningClique`, `affineDim`, `IsValidInequality`,
  `IsFacetDefining`, `contractEdges`: common-neighbor sets `C_G(W)`, orbit-defining cliques,
  polyhedral dimension and facets, and edge-set contraction `G / F`.
-/

public section

namespace Papers.arxiv_2512_08554

open SimpleGraph
open scoped Pointwise

/-! ### Extended Vertex-and-Edge Vector Space -/

/-- Index set `V ⊕ E(G)` for the extended variable space of a simple graph `G`. -/
abbrev ExtIdx {V : Type*} (G : SimpleGraph V) : Type _ :=
  V ⊕ G.edgeSet

/-- Real vectors `(x, y) ∈ ℝ^V × ℝ^{E(G)}` in the extended variable space of `G`. -/
abbrev ExtVec {V : Type*} (G : SimpleGraph V) : Type _ :=
  ExtIdx G → ℝ

/-- Integer vectors `(x, y) ∈ ℤ^V × ℤ^{E(G)}` in the extended variable space of `G`. -/
abbrev ExtIntVec {V : Type*} (G : SimpleGraph V) : Type _ :=
  ExtIdx G → ℤ

/-- Coercion of an integer vector `ι → ℤ` into `ι → ℝ`. -/
@[expose] def intToReal {ι : Type*} (z : ι → ℤ) : ι → ℝ :=
  fun i ↦ (z i : ℝ)

@[simp]
theorem intToReal_apply {ι : Type*} (z : ι → ℤ) (i : ι) :
    intToReal z i = (z i : ℝ) := rfl

@[simp]
theorem intToReal_zero {ι : Type*} : intToReal (0 : ι → ℤ) = 0 := by
  funext i; simp

@[simp]
theorem intToReal_add {ι : Type*} (z₁ z₂ : ι → ℤ) :
    intToReal (z₁ + z₂) = intToReal z₁ + intToReal z₂ := by
  funext i; simp

theorem intToReal_smul {ι : Type*} (c : ℤ) (z : ι → ℤ) :
    intToReal (c • z) = (c : ℝ) • intToReal z := by
  funext i; simp

theorem intToReal_sum {ι α : Type*} (s : Finset α) (f : α → (ι → ℤ)) :
    intToReal (∑ a ∈ s, f a) = ∑ a ∈ s, intToReal (f a) := by
  funext i
  simp [intToReal]

theorem intToReal_injective {ι : Type*} : Function.Injective (intToReal (ι := ι)) := by
  intro z₁ z₂ h
  funext i
  exact Int.cast_injective (congrFun h i)

/-- Vertex coordinate `x_v` of an extended real vector. -/
@[expose] def vertexVal {V : Type*} {G : SimpleGraph V} (z : ExtVec G) (v : V) : ℝ :=
  z (.inl v)

/-- Edge coordinate `y_{uv}` of an extended real vector (zero when `u` and `v` are non-adjacent). -/
noncomputable def edgeVal {V : Type*} {G : SimpleGraph V} (z : ExtVec G) (u v : V) : ℝ := by
  classical
  exact if h : G.Adj u v then z (.inr ⟨s(u, v), h⟩) else 0

theorem edgeVal_of_adj {V : Type*} {G : SimpleGraph V} (z : ExtVec G) {u v : V}
    (h : G.Adj u v) : edgeVal z u v = z (.inr ⟨s(u, v), h⟩) := by
  classical
  simp [edgeVal, h]

theorem edgeVal_of_not_adj {V : Type*} {G : SimpleGraph V} (z : ExtVec G) {u v : V}
    (h : ¬ G.Adj u v) : edgeVal z u v = 0 := by
  classical
  simp [edgeVal, h]

theorem edgeVal_symm {V : Type*} {G : SimpleGraph V} (z : ExtVec G) (u v : V) :
    edgeVal z u v = edgeVal z v u := by
  by_cases h : G.Adj u v
  · rw [edgeVal_of_adj z h, edgeVal_of_adj z h.symm]
    congr 1
    apply congrArg Sum.inr
    exact Subtype.ext Sym2.eq_swap
  · rw [edgeVal_of_not_adj z h, edgeVal_of_not_adj z (fun h' ↦ h h'.symm)]

theorem edgeVal_add {V : Type*} {G : SimpleGraph V} (z₁ z₂ : ExtVec G) (u v : V) :
    edgeVal (z₁ + z₂) u v = edgeVal z₁ u v + edgeVal z₂ u v := by
  by_cases h : G.Adj u v
  · simp [edgeVal_of_adj, h]
  · simp [edgeVal_of_not_adj, h]

theorem edgeVal_smul {V : Type*} {G : SimpleGraph V} (c : ℝ) (z : ExtVec G) (u v : V) :
    edgeVal (c • z) u v = c * edgeVal z u v := by
  by_cases h : G.Adj u v
  · simp [edgeVal_of_adj, h]
  · simp [edgeVal_of_not_adj, h]

theorem edgeVal_sum {V α : Type*} {G : SimpleGraph V} (s : Finset α) (f : α → ExtVec G)
    (u v : V) : edgeVal (∑ a ∈ s, f a) u v = ∑ a ∈ s, edgeVal (f a) u v := by
  by_cases h : G.Adj u v
  · simp [edgeVal_of_adj, h]
  · simp [edgeVal_of_not_adj, h]

theorem edgeVal_nonneg {V : Type*} {G : SimpleGraph V} {z : ExtVec G}
    (hz : ∀ e : G.edgeSet, 0 ≤ z (.inr e)) (u v : V) : 0 ≤ edgeVal z u v := by
  by_cases h : G.Adj u v
  · rw [edgeVal_of_adj z h]; exact hz _
  · rw [edgeVal_of_not_adj z h]

/-- Integer edge coordinate `y_{uv}` of an extended integer vector. -/
noncomputable def edgeIntVal {V : Type*} {G : SimpleGraph V} (z : ExtIntVec G) (u v : V) : ℤ := by
  classical
  exact if h : G.Adj u v then z (.inr ⟨s(u, v), h⟩) else 0

theorem edgeIntVal_of_adj {V : Type*} {G : SimpleGraph V} (z : ExtIntVec G) {u v : V}
    (h : G.Adj u v) : edgeIntVal z u v = z (.inr ⟨s(u, v), h⟩) := by
  classical
  simp [edgeIntVal, h]

theorem edgeIntVal_of_not_adj {V : Type*} {G : SimpleGraph V} (z : ExtIntVec G) {u v : V}
    (h : ¬ G.Adj u v) : edgeIntVal z u v = 0 := by
  classical
  simp [edgeIntVal, h]

theorem edgeIntVal_symm {V : Type*} {G : SimpleGraph V} (z : ExtIntVec G) (u v : V) :
    edgeIntVal z u v = edgeIntVal z v u := by
  by_cases h : G.Adj u v
  · rw [edgeIntVal_of_adj z h, edgeIntVal_of_adj z h.symm]
    congr 1
    apply congrArg Sum.inr
    exact Subtype.ext Sym2.eq_swap
  · rw [edgeIntVal_of_not_adj z h, edgeIntVal_of_not_adj z (fun h' ↦ h h'.symm)]

theorem edgeVal_intToReal {V : Type*} {G : SimpleGraph V} (z : ExtIntVec G) (u v : V) :
    edgeVal (intToReal z) u v = (edgeIntVal z u v : ℝ) := by
  by_cases h : G.Adj u v
  · rw [edgeVal_of_adj _ h, edgeIntVal_of_adj _ h]; rfl
  · rw [edgeVal_of_not_adj _ h, edgeIntVal_of_not_adj _ h, Int.cast_zero]

/-! ### Common Neighbors, Induced Trees, Induced Paths, and Incidence Vectors -/

/-- The set `C_G(W)` of vertices outside `W` that are adjacent to every vertex of `W`. -/
def commonNeighbors {V : Type*} (G : SimpleGraph V) (W : Set V) : Set V :=
  {z : V | z ∉ W ∧ ∀ w ∈ W, G.Adj z w}

theorem mem_commonNeighbors_iff {V : Type*} {G : SimpleGraph V} {W : Set V} {z : V} :
    z ∈ commonNeighbors G W ↔ z ∉ W ∧ ∀ w ∈ W, G.Adj z w := Iff.rfl

/-- Finite set `C_G(W)` of vertices complete to `W` in `G`. -/
noncomputable def commonNeighborsFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (W : Set V) : Finset V := by
  classical
  exact Finset.univ.filter fun z ↦ z ∉ W ∧ ∀ w ∈ W, G.Adj z w

theorem mem_commonNeighborsFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {W : Set V} {z : V} :
    z ∈ commonNeighborsFinset G W ↔ z ∈ commonNeighbors G W := by
  classical
  simp [commonNeighborsFinset, commonNeighbors]

/-- A finite vertex subset `W` is an induced tree of `G` if `G[W]` is a tree
(connected and acyclic, hence nonempty). -/
def IsInducedTree {V : Type*} (G : SimpleGraph V) (W : Finset V) : Prop :=
  (G.induce (W : Set V)).IsTree

theorem isInducedTree_iff {V : Type*} {G : SimpleGraph V} {W : Finset V} :
    IsInducedTree G W ↔ (G.induce (W : Set V)).IsTree := Iff.rfl

theorem IsInducedTree.nonempty {V : Type*} {G : SimpleGraph V} {W : Finset V}
    (h : IsInducedTree G W) : W.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := h.connected.nonempty
  exact ⟨v, hv⟩

theorem isInducedTree_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    IsInducedTree G {v} := by
  have : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  have : Subsingleton (({v} : Finset V) : Set V) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    apply Subtype.ext
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact ha.trans hb.symm⟩
  exact SimpleGraph.IsTree.of_subsingleton

theorem isInducedTree_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : IsInducedTree G ({u, v} : Finset V) := by
  have hne : u ≠ v := h.ne
  let e : pathGraph 2 ≃g G.induce (({u, v} : Finset V) : Set V) :=
    { toFun := fun i ↦ if i = 0 then ⟨u, by simp⟩ else ⟨v, by simp⟩
      invFun := fun x ↦ if x.1 = u then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> simp [hne.symm]
      map_rel_iff' := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [pathGraph_adj, h, h.symm] }
  exact (SimpleGraph.Iso.isTree_iff e).mp (SimpleGraph.isTree_pathGraph.mpr (by omega))

/-- A finite vertex subset `W` is an induced path of `G` if `G[W]` is isomorphic to a
nonempty path graph `pathGraph n` (`n ≥ 1`). -/
def IsInducedPath {V : Type*} (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Nonempty (pathGraph n ≃g G.induce (W : Set V))

theorem isInducedPath_iff {V : Type*} {G : SimpleGraph V} {W : Finset V} :
    IsInducedPath G W ↔ ∃ n : ℕ, 0 < n ∧ Nonempty (pathGraph n ≃g G.induce (W : Set V)) :=
  Iff.rfl

theorem IsInducedPath.isInducedTree {V : Type*} {G : SimpleGraph V} {W : Finset V}
    (h : IsInducedPath G W) : IsInducedTree G W := by
  obtain ⟨n, hn, ⟨e⟩⟩ := h
  exact (SimpleGraph.Iso.isTree_iff e).mp (SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn))

theorem IsInducedPath.nonempty {V : Type*} {G : SimpleGraph V} {W : Finset V}
    (h : IsInducedPath G W) : W.Nonempty :=
  h.isInducedTree.nonempty

theorem isInducedPath_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    IsInducedPath G {v} := by
  refine ⟨1, Nat.one_pos, ⟨?_⟩⟩
  exact
    { toFun := fun _ ↦ ⟨v, by simp⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
        exact hx.symm
      map_rel_iff' := by
        intro i j
        fin_cases i; fin_cases j
        simp }

theorem isInducedPath_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : IsInducedPath G ({u, v} : Finset V) := by
  have hne : u ≠ v := h.ne
  refine ⟨2, by omega, ⟨?_⟩⟩
  exact
    { toFun := fun i ↦ if i = 0 then ⟨u, by simp⟩ else ⟨v, by simp⟩
      invFun := fun x ↦ if x.1 = u then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> simp [hne.symm]
      map_rel_iff' := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [pathGraph_adj, h, h.symm] }

theorem isInducedPath_triple {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hnac : ¬ G.Adj a c) (hac : a ≠ c) :
    IsInducedPath G ({a, b, c} : Finset V) := by
  have hba : a ≠ b := hab.ne
  have hcb : b ≠ c := hbc.ne
  have hnca : ¬ G.Adj c a := fun h ↦ hnac h.symm
  refine ⟨3, by omega, ⟨?_⟩⟩
  exact
    { toFun := fun i ↦
        if i = 0 then ⟨a, by simp⟩
        else if i = 1 then ⟨b, by simp⟩
        else ⟨c, by simp⟩
      invFun := fun x ↦
        if x.1 = a then 0
        else if x.1 = b then 1
        else 2
      left_inv := fun i ↦ by
        fin_cases i <;> simp [hba.symm, hac.symm, hcb.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> simp [hba.symm, hac.symm, hcb.symm]
      map_rel_iff' := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [pathGraph_adj, hab, hab.symm, hbc, hbc.symm, hnac, hnca] }

/-- `u` is an extremity of the vertex subset `W` (meaning `u ∈ W` has at most one neighbor
in `W`). For an induced path `W`, this coincides with being an endpoint of the path. -/
def IsPathExtremity {V : Type*} (G : SimpleGraph V) (W : Finset V) (u : V) : Prop :=
  u ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W, G.Adj u a → G.Adj u b → a = b

/-- `u` lies in the interior of the vertex subset `W` (meaning `u ∈ W` has at least two
distinct neighbors in `W`). For an induced path `W`, this coincides with having degree `2`
in `G[W]`. -/
def IsPathInterior {V : Type*} (G : SimpleGraph V) (W : Finset V) (u : V) : Prop :=
  u ∈ W ∧ ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj u a ∧ G.Adj u b

theorem isPathExtremity_iff_not_isPathInterior {V : Type*} {G : SimpleGraph V} {W : Finset V}
    {u : V} (hu : u ∈ W) : IsPathExtremity G W u ↔ ¬ IsPathInterior G W u := by
  simp only [IsPathExtremity, IsPathInterior, hu, true_and, not_exists, not_and]
  constructor
  · intro h a ha b hb hne hua hub; exact hne (h a ha b hb hua hub)
  · intro h a ha b hb hua hub
    by_contra hne
    exact h a ha b hb hne hua hub

theorem IsInducedPath.card_neighbors_le_two {V : Type*} {G : SimpleGraph V} {W : Finset V}
    (hP : IsInducedPath G W) {u a b c : V} (hu : u ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hua : G.Adj u a) (hub : G.Adj u b) (huc : G.Adj u c) : a = b ∨ a = c ∨ b = c := by
  obtain ⟨n, _, ⟨e⟩⟩ := hP
  let iu := e.symm ⟨u, hu⟩
  let ia := e.symm ⟨a, ha⟩
  let ib := e.symm ⟨b, hb⟩
  let ic := e.symm ⟨c, hc⟩
  have ha' : (pathGraph n).Adj iu ia := (e.symm.map_rel_iff).mpr hua
  have hb' : (pathGraph n).Adj iu ib := (e.symm.map_rel_iff).mpr hub
  have hc' : (pathGraph n).Adj iu ic := (e.symm.map_rel_iff).mpr huc
  rw [pathGraph_adj] at ha' hb' hc'
  have hval : ia.val = ib.val ∨ ia.val = ic.val ∨ ib.val = ic.val := by omega
  rcases hval with h | h | h
  · left
    have := congrArg (fun x ↦ (e x).1) (Fin.ext h)
    simpa [ia, ib] using this
  · right; left
    have := congrArg (fun x ↦ (e x).1) (Fin.ext h)
    simpa [ia, ic] using this
  · right; right
    have := congrArg (fun x ↦ (e x).1) (Fin.ext h)
    simpa [ib, ic] using this

/-- Extended integer incidence vector `ξ^W = (χ^W, ζ^{E(W)}) ∈ {0, 1}^{V ⊕ E(G)}` of a finite
vertex subset `W`. -/
noncomputable def extIncidenceInt {V : Type*} (G : SimpleGraph V) (W : Finset V) : ExtIntVec G := by
  classical
  exact fun idx ↦ match idx with
    | .inl v => if v ∈ W then 1 else 0
    | .inr e => if ∀ v ∈ e.1, v ∈ W then 1 else 0

/-- Extended real incidence vector `ξ^W ∈ {0, 1}^{V ⊕ E(G)}` of a finite vertex subset `W`. -/
noncomputable def extIncidence {V : Type*} (G : SimpleGraph V) (W : Finset V) : ExtVec G :=
  intToReal (extIncidenceInt G W)

theorem extIncidenceInt_inl_of_mem {V : Type*} (G : SimpleGraph V) {W : Finset V} {v : V}
    (hv : v ∈ W) : extIncidenceInt G W (.inl v) = 1 := by
  classical
  simp [extIncidenceInt, hv]

theorem extIncidenceInt_inl_of_notMem {V : Type*} (G : SimpleGraph V) {W : Finset V} {v : V}
    (hv : v ∉ W) : extIncidenceInt G W (.inl v) = 0 := by
  classical
  simp [extIncidenceInt, hv]

theorem extIncidenceInt_inl {V : Type*} (G : SimpleGraph V) (W : Finset V) (v : V)
    [Decidable (v ∈ W)] : extIncidenceInt G W (.inl v) = if v ∈ W then 1 else 0 := by
  by_cases hv : v ∈ W
  · simp [hv, extIncidenceInt_inl_of_mem G hv]
  · simp [hv, extIncidenceInt_inl_of_notMem G hv]

theorem extIncidenceInt_inr_of_mem {V : Type*} (G : SimpleGraph V) {W : Finset V}
    {e : G.edgeSet} (he : ∀ v ∈ e.1, v ∈ W) : extIncidenceInt G W (.inr e) = 1 := by
  classical
  unfold extIncidenceInt
  dsimp only
  split_ifs
  rfl

theorem extIncidenceInt_inr_of_notMem {V : Type*} (G : SimpleGraph V) {W : Finset V}
    {e : G.edgeSet} (he : ¬ ∀ v ∈ e.1, v ∈ W) : extIncidenceInt G W (.inr e) = 0 := by
  classical
  unfold extIncidenceInt
  dsimp only
  split_ifs
  rfl

theorem extIncidenceInt_inr {V : Type*} (G : SimpleGraph V) (W : Finset V) (e : G.edgeSet)
    [Decidable (∀ v ∈ e.1, v ∈ W)] :
    extIncidenceInt G W (.inr e) = if ∀ v ∈ e.1, v ∈ W then 1 else 0 := by
  split_ifs with he
  · exact extIncidenceInt_inr_of_mem G he
  · exact extIncidenceInt_inr_of_notMem G he

theorem extIncidence_inl_of_mem {V : Type*} (G : SimpleGraph V) {W : Finset V} {v : V}
    (hv : v ∈ W) : extIncidence G W (.inl v) = 1 := by
  rw [extIncidence, intToReal_apply, extIncidenceInt_inl_of_mem G hv, Int.cast_one]

theorem extIncidence_inl_of_notMem {V : Type*} (G : SimpleGraph V) {W : Finset V} {v : V}
    (hv : v ∉ W) : extIncidence G W (.inl v) = 0 := by
  rw [extIncidence, intToReal_apply, extIncidenceInt_inl_of_notMem G hv, Int.cast_zero]

theorem extIncidence_inl {V : Type*} (G : SimpleGraph V) (W : Finset V) (v : V)
    [Decidable (v ∈ W)] : extIncidence G W (.inl v) = if v ∈ W then 1 else 0 := by
  rw [extIncidence, intToReal_apply, extIncidenceInt_inl]
  split_ifs <;> simp

theorem extIncidence_inr_of_mem {V : Type*} (G : SimpleGraph V) {W : Finset V}
    {e : G.edgeSet} (he : ∀ v ∈ e.1, v ∈ W) : extIncidence G W (.inr e) = 1 := by
  rw [extIncidence, intToReal_apply, extIncidenceInt_inr_of_mem G he, Int.cast_one]

theorem extIncidence_inr_of_notMem {V : Type*} (G : SimpleGraph V) {W : Finset V}
    {e : G.edgeSet} (he : ¬ ∀ v ∈ e.1, v ∈ W) : extIncidence G W (.inr e) = 0 := by
  rw [extIncidence, intToReal_apply, extIncidenceInt_inr_of_notMem G he, Int.cast_zero]

theorem extIncidence_inr {V : Type*} (G : SimpleGraph V) (W : Finset V) (e : G.edgeSet)
    [Decidable (∀ v ∈ e.1, v ∈ W)] :
    extIncidence G W (.inr e) = if ∀ v ∈ e.1, v ∈ W then 1 else 0 := by
  rw [extIncidence, intToReal_apply, extIncidenceInt_inr]
  split_ifs <;> simp

theorem edgeIntVal_extIncidenceInt_of_mem {V : Type*} {G : SimpleGraph V} {W : Finset V}
    {u v : V} (h : G.Adj u v) (hu : u ∈ W) (hv : v ∈ W) :
    edgeIntVal (extIncidenceInt G W) u v = 1 := by
  rw [edgeIntVal_of_adj _ h, extIncidenceInt_inr_of_mem]
  intro x hx
  rw [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl <;> assumption

theorem edgeIntVal_extIncidenceInt_of_not {V : Type*} {G : SimpleGraph V} {W : Finset V}
    {u v : V} (h : ¬ (G.Adj u v ∧ u ∈ W ∧ v ∈ W)) :
    edgeIntVal (extIncidenceInt G W) u v = 0 := by
  by_cases hadj : G.Adj u v
  · rw [edgeIntVal_of_adj _ hadj, extIncidenceInt_inr_of_notMem]
    intro hmem
    exact h ⟨hadj, hmem u (Sym2.mem_mk_left u v), hmem v (Sym2.mem_mk_right u v)⟩
  · exact edgeIntVal_of_not_adj _ hadj

theorem edgeIntVal_extIncidenceInt {V : Type*} (G : SimpleGraph V) (W : Finset V) (u v : V)
    [Decidable (G.Adj u v ∧ u ∈ W ∧ v ∈ W)] :
    edgeIntVal (extIncidenceInt G W) u v = if G.Adj u v ∧ u ∈ W ∧ v ∈ W then 1 else 0 := by
  by_cases h : G.Adj u v ∧ u ∈ W ∧ v ∈ W
  · simp [h, edgeIntVal_extIncidenceInt_of_mem h.1 h.2.1 h.2.2]
  · simp [h, edgeIntVal_extIncidenceInt_of_not h]

theorem edgeVal_extIncidence_of_mem {V : Type*} {G : SimpleGraph V} {W : Finset V}
    {u v : V} (h : G.Adj u v) (hu : u ∈ W) (hv : v ∈ W) :
    edgeVal (extIncidence G W) u v = 1 := by
  rw [extIncidence, edgeVal_intToReal, edgeIntVal_extIncidenceInt_of_mem h hu hv, Int.cast_one]

theorem edgeVal_extIncidence_of_not {V : Type*} {G : SimpleGraph V} {W : Finset V}
    {u v : V} (h : ¬ (G.Adj u v ∧ u ∈ W ∧ v ∈ W)) :
    edgeVal (extIncidence G W) u v = 0 := by
  rw [extIncidence, edgeVal_intToReal, edgeIntVal_extIncidenceInt_of_not h, Int.cast_zero]

theorem edgeVal_extIncidence {V : Type*} (G : SimpleGraph V) (W : Finset V) (u v : V)
    [Decidable (G.Adj u v ∧ u ∈ W ∧ v ∈ W)] :
    edgeVal (extIncidence G W) u v = if G.Adj u v ∧ u ∈ W ∧ v ∈ W then 1 else 0 := by
  rw [extIncidence, edgeVal_intToReal, edgeIntVal_extIncidenceInt]
  split_ifs <;> simp

theorem extIncidence_binary {V : Type*} (G : SimpleGraph V) (W : Finset V) (idx : ExtIdx G) :
    extIncidence G W idx = 0 ∨ extIncidence G W idx = 1 := by
  classical
  cases idx with
  | inl v => rw [extIncidence_inl]; split_ifs <;> simp
  | inr e => rw [extIncidence_inr]; split_ifs <;> simp

theorem extIncidenceInt_nonneg {V : Type*} (G : SimpleGraph V) (W : Finset V) (idx : ExtIdx G) :
    0 ≤ extIncidenceInt G W idx := by
  classical
  cases idx with
  | inl v => rw [extIncidenceInt_inl]; split_ifs <;> norm_num
  | inr e => rw [extIncidenceInt_inr]; split_ifs <;> norm_num

/-- The linear functional `x(V) - y(E)` defining the hyperplane `x(V) - y(E) = 1`. -/
noncomputable def eulerFunctional {V : Type*} [Fintype V] (G : SimpleGraph V)
    (z : ExtVec G) : ℝ := by
  classical
  exact (∑ v : V, z (.inl v)) - ∑ e : G.edgeSet, z (.inr e)

theorem eulerFunctional_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (z : ExtVec G) :
    eulerFunctional G z = (∑ v : V, z (.inl v)) - ∑ e : G.edgeSet, z (.inr e) := by
  classical
  unfold eulerFunctional
  congr 1
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun _ _ ↦ rfl

theorem eulerFunctional_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    eulerFunctional G 0 = 0 := by
  classical
  simp [eulerFunctional_eq]

theorem eulerFunctional_add {V : Type*} [Fintype V] (G : SimpleGraph V) (z₁ z₂ : ExtVec G) :
    eulerFunctional G (z₁ + z₂) = eulerFunctional G z₁ + eulerFunctional G z₂ := by
  classical
  simp only [eulerFunctional_eq, Pi.add_apply, Finset.sum_add_distrib]
  ring

theorem eulerFunctional_smul {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℝ) (z : ExtVec G) :
    eulerFunctional G (c • z) = c * eulerFunctional G z := by
  classical
  simp only [eulerFunctional_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem eulerFunctional_sum {V α : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset α)
    (f : α → ExtVec G) :
    eulerFunctional G (∑ a ∈ s, f a) = ∑ a ∈ s, eulerFunctional G (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eulerFunctional_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, eulerFunctional_add, ih]

/-- For every induced tree `W`, `x(V) - y(E) = |W| - |E(G[W])| = 1`. -/
theorem eulerFunctional_extIncidence_of_isInducedTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} {W : Finset V} (hT : IsInducedTree G W) :
    eulerFunctional G (extIncidence G W) = 1 := by
  classical
  rw [eulerFunctional_eq]
  have hv : ∑ v : V, extIncidence G W (.inl v) = (W.card : ℝ) := by
    simp [extIncidence_inl]
  have hmap : ∀ e : (G.induce (W : Set V)).edgeSet,
      e.1.map Subtype.val ∈ G.edgeSet ∧ ∀ v ∈ e.1.map Subtype.val, v ∈ W := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      refine ⟨he, ?_⟩
      intro x hx
      rw [Sym2.mem_map] at hx
      rcases hx with ⟨y, _, rfl⟩
      exact y.2
  let f : (G.induce (W : Set V)).edgeSet → {e : G.edgeSet // ∀ v ∈ e.1, v ∈ W} :=
    fun e ↦ ⟨⟨e.1.map Subtype.val, (hmap e).1⟩, (hmap e).2⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
      apply Subtype.ext
      have h' : e₁.map Subtype.val = e₂.map Subtype.val := congrArg (fun x ↦ x.1.1) h
      exact Sym2.map.injective Subtype.val_injective h'
    · rintro ⟨⟨e, he⟩, hW⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ W := hW u (Sym2.mem_mk_left u v)
        have hv' : v ∈ W := hW v (Sym2.mem_mk_right u v)
        refine ⟨⟨s(⟨u, hu⟩, ⟨v, hv'⟩), he⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        simp [f]
  have hcard : Fintype.card {e : G.edgeSet // ∀ v ∈ e.1, v ∈ W} =
      (G.induce (W : Set V)).edgeFinset.card := by
    rw [← Fintype.card_of_bijective hf_bij, ← Set.toFinset_card]
    rfl
  have he : ∑ e : G.edgeSet, extIncidence G W (.inr e) =
      ((G.induce (W : Set V)).edgeFinset.card : ℝ) := by
    have hsum : ∑ e : G.edgeSet, extIncidence G W (.inr e) =
        ∑ e : G.edgeSet, (if ∀ v ∈ e.1, v ∈ W then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun e _ ↦ extIncidence_inr G W e
    rw [hsum, Finset.sum_boole, ← Fintype.card_subtype, hcard]
  have htree := hT.card_edgeFinset
  have hWcard : Fintype.card (W : Set V) = W.card := Fintype.card_coe W
  rw [hWcard] at htree
  rw [hv, he]
  have htreeR : ((G.induce (W : Set V)).edgeFinset.card : ℝ) + 1 = (W.card : ℝ) := by
    exact_mod_cast htree
  linarith

/-! ### Cones, Hilbert Bases, IDP, and Binary Polytopes -/

/-- The real conic hull `cone(S)` of a set `S ⊆ ℝ^ι`. -/
def conicHull {ι : Type*} (S : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x | ∃ (s : Finset (ι → ℝ)), (s : Set (ι → ℝ)) ⊆ S ∧
    ∃ c : (ι → ℝ) → ℝ, (∀ v ∈ s, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • v}

theorem mem_conicHull_iff {ι : Type*} {S : Set (ι → ℝ)} {x : ι → ℝ} :
    x ∈ conicHull S ↔ ∃ (s : Finset (ι → ℝ)), (s : Set (ι → ℝ)) ⊆ S ∧
      ∃ c : (ι → ℝ) → ℝ, (∀ v ∈ s, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • v := Iff.rfl

/-- `z ∈ ℤ^ι` is a nonnegative integer linear combination of elements of `S ⊆ ℤ^ι`. -/
def IsIntConeComb {ι : Type*} (S : Set (ι → ℤ)) (z : ι → ℤ) : Prop :=
  ∃ (s : Finset (ι → ℤ)), (s : Set (ι → ℤ)) ⊆ S ∧
    ∃ lam : (ι → ℤ) → ℕ, z = ∑ v ∈ s, (lam v : ℤ) • v

theorem isIntConeComb_iff {ι : Type*} {S : Set (ι → ℤ)} {z : ι → ℤ} :
    IsIntConeComb S z ↔ ∃ (s : Finset (ι → ℤ)), (s : Set (ι → ℤ)) ⊆ S ∧
      ∃ lam : (ι → ℤ) → ℕ, z = ∑ v ∈ s, (lam v : ℤ) • v := Iff.rfl

/-- A set of integer vectors `S ⊆ ℤ^ι` forms a Hilbert basis of a real cone `C ⊆ ℝ^ι`
if `S ⊆ C`, `cone(S) = C`, and every integer point in `C` is a nonnegative integer
combination of elements of `S`. -/
def IsHilbertBasisOf {ι : Type*} (S : Set (ι → ℤ)) (C : Set (ι → ℝ)) : Prop :=
  intToReal '' S ⊆ C ∧ conicHull (intToReal '' S) = C ∧
    ∀ z : ι → ℤ, intToReal z ∈ C → IsIntConeComb S z

theorem isHilbertBasisOf_iff {ι : Type*} {S : Set (ι → ℤ)} {C : Set (ι → ℝ)} :
    IsHilbertBasisOf S C ↔ intToReal '' S ⊆ C ∧ conicHull (intToReal '' S) = C ∧
      ∀ z : ι → ℤ, intToReal z ∈ C → IsIntConeComb S z := Iff.rfl

/-- A set `P ⊆ ℝ^ι` has the integer decomposition property (IDP) if for every `k : ℕ`,
every integer point in the dilation `k • P` is the sum of `k` integer points of `P`. -/
def HasIDP {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  ∀ (k : ℕ) (z : ι → ℤ), intToReal z ∈ (k : ℝ) • P →
    ∃ f : Fin k → (ι → ℤ), (∀ i, intToReal (f i) ∈ P) ∧ z = ∑ i, f i

theorem hasIDP_iff {ι : Type*} {P : Set (ι → ℝ)} :
    HasIDP P ↔ ∀ (k : ℕ) (z : ι → ℤ), intToReal z ∈ (k : ℝ) • P →
      ∃ f : Fin k → (ι → ℤ), (∀ i, intToReal (f i) ∈ P) ∧ z = ∑ i, f i := Iff.rfl

/-- A real vector `x : ι → ℝ` is binary if every coordinate belongs to `{0, 1}`. -/
def IsBinaryVec {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1

theorem isBinaryVec_iff {ι : Type*} {x : ι → ℝ} :
    IsBinaryVec x ↔ ∀ i, x i = 0 ∨ x i = 1 := Iff.rfl

/-- A set `P ⊆ ℝ^ι` is a binary polytope (in the sense of the paper's Definitions section:
a bounded polyhedron whose extreme points are all binary). -/
def IsBinaryPolytope {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  Bornology.IsBounded P ∧ ∀ x ∈ P.extremePoints ℝ, IsBinaryVec x

theorem isBinaryPolytope_iff {ι : Type*} {P : Set (ι → ℝ)} :
    IsBinaryPolytope P ↔ Bornology.IsBounded P ∧ ∀ x ∈ P.extremePoints ℝ, IsBinaryVec x :=
  Iff.rfl

/-! ### Induced Tree and Induced Path Cones and Polytopes -/

/-- The set of extended integer incidence vectors of induced trees of `G`. -/
def inducedTreeIntVectors {V : Type*} (G : SimpleGraph V) : Set (ExtIntVec G) :=
  {z | ∃ W : Finset V, IsInducedTree G W ∧ z = extIncidenceInt G W}

theorem mem_inducedTreeIntVectors_iff {V : Type*} {G : SimpleGraph V} {z : ExtIntVec G} :
    z ∈ inducedTreeIntVectors G ↔ ∃ W : Finset V, IsInducedTree G W ∧ z = extIncidenceInt G W :=
  Iff.rfl

/-- The set of extended real incidence vectors of induced trees of `G`. -/
def inducedTreeVectors {V : Type*} (G : SimpleGraph V) : Set (ExtVec G) :=
  intToReal '' inducedTreeIntVectors G

theorem inducedTreeVectors_eq {V : Type*} (G : SimpleGraph V) :
    inducedTreeVectors G = intToReal '' inducedTreeIntVectors G := by rfl

theorem mem_inducedTreeVectors_iff {V : Type*} {G : SimpleGraph V} {z : ExtVec G} :
    z ∈ inducedTreeVectors G ↔ ∃ W : Finset V, IsInducedTree G W ∧ z = extIncidence G W := by
  constructor
  · rintro ⟨w, ⟨W, hW, rfl⟩, rfl⟩; exact ⟨W, hW, rfl⟩
  · rintro ⟨W, hW, rfl⟩; exact ⟨extIncidenceInt G W, ⟨W, hW, rfl⟩, rfl⟩

/-- The induced tree cone `cone {ξ^W : W is an induced tree of G}`. -/
def inducedTreeCone {V : Type*} (G : SimpleGraph V) : Set (ExtVec G) :=
  conicHull (inducedTreeVectors G)

theorem inducedTreeCone_eq {V : Type*} (G : SimpleGraph V) :
    inducedTreeCone G = conicHull (inducedTreeVectors G) := by rfl

/-- The induced tree polytope `conv {ξ^W : W is an induced tree of G}`. -/
def inducedTreePolytope {V : Type*} (G : SimpleGraph V) : Set (ExtVec G) :=
  convexHull ℝ (inducedTreeVectors G)

theorem inducedTreePolytope_eq {V : Type*} (G : SimpleGraph V) :
    inducedTreePolytope G = convexHull ℝ (inducedTreeVectors G) := by rfl

/-- The polyhedral cone `𝒞_T(G)` defined by inequalities (1)–(3) of the paper:
for each vertex `v` and maximal clique `K ∈ Ω^v`, `∑_{u ∈ K \ {v}} y_{uv} ≤ x_v`,
together with `x ≥ 0` and `y ≥ 0` (note `edgeVal z v v = 0` since `G` is loopless). -/
def treeCone {V : Type*} (G : SimpleGraph V) : Set (ExtVec G) :=
  {z | (∀ v : V, 0 ≤ z (.inl v)) ∧
    (∀ e : G.edgeSet, 0 ≤ z (.inr e)) ∧
    ∀ (v : V) (K : Finset V), v ∈ K → Maximal G.IsClique (K : Set V) →
      ∑ u ∈ K, edgeVal z v u ≤ z (.inl v)}

theorem mem_treeCone_iff {V : Type*} {G : SimpleGraph V} {z : ExtVec G} :
    z ∈ treeCone G ↔ (∀ v : V, 0 ≤ z (.inl v)) ∧
      (∀ e : G.edgeSet, 0 ≤ z (.inr e)) ∧
      ∀ (v : V) (K : Finset V), v ∈ K → Maximal G.IsClique (K : Set V) →
        ∑ u ∈ K, edgeVal z v u ≤ z (.inl v) := Iff.rfl

/-- The linear system `𝒯(G) = 𝒞_T(G) ∩ {(x, y) : x(V) - y(E) = 1}` (equation (4)). -/
def treePolytopeSystem {V : Type*} [Fintype V] (G : SimpleGraph V) : Set (ExtVec G) :=
  {z ∈ treeCone G | eulerFunctional G z = 1}

theorem mem_treePolytopeSystem_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {z : ExtVec G} :
    z ∈ treePolytopeSystem G ↔ z ∈ treeCone G ∧ eulerFunctional G z = 1 := Iff.rfl

/-- The set of extended integer incidence vectors of induced paths of `G`. -/
def inducedPathIntVectors {V : Type*} (G : SimpleGraph V) : Set (ExtIntVec G) :=
  {z | ∃ W : Finset V, IsInducedPath G W ∧ z = extIncidenceInt G W}

theorem mem_inducedPathIntVectors_iff {V : Type*} {G : SimpleGraph V} {z : ExtIntVec G} :
    z ∈ inducedPathIntVectors G ↔ ∃ W : Finset V, IsInducedPath G W ∧ z = extIncidenceInt G W :=
  Iff.rfl

/-- The set of extended real incidence vectors of induced paths of `G`. -/
def inducedPathVectors {V : Type*} (G : SimpleGraph V) : Set (ExtVec G) :=
  intToReal '' inducedPathIntVectors G

theorem inducedPathVectors_eq {V : Type*} (G : SimpleGraph V) :
    inducedPathVectors G = intToReal '' inducedPathIntVectors G := by rfl

theorem mem_inducedPathVectors_iff {V : Type*} {G : SimpleGraph V} {z : ExtVec G} :
    z ∈ inducedPathVectors G ↔ ∃ W : Finset V, IsInducedPath G W ∧ z = extIncidence G W := by
  constructor
  · rintro ⟨w, ⟨W, hW, rfl⟩, rfl⟩; exact ⟨W, hW, rfl⟩
  · rintro ⟨W, hW, rfl⟩; exact ⟨extIncidenceInt G W, ⟨W, hW, rfl⟩, rfl⟩

/-- The induced path cone `cone {ξ^W : W is an induced path of G}`. -/
def inducedPathCone {V : Type*} (G : SimpleGraph V) : Set (ExtVec G) :=
  conicHull (inducedPathVectors G)

theorem inducedPathCone_eq {V : Type*} (G : SimpleGraph V) :
    inducedPathCone G = conicHull (inducedPathVectors G) := by rfl

/-- The induced path polytope `conv {ξ^W : W is an induced path of G}`. -/
def inducedPathPolytope {V : Type*} (G : SimpleGraph V) : Set (ExtVec G) :=
  convexHull ℝ (inducedPathVectors G)

theorem inducedPathPolytope_eq {V : Type*} (G : SimpleGraph V) :
    inducedPathPolytope G = convexHull ℝ (inducedPathVectors G) := by rfl

/-- The left-hand side `y(δ(w, C(K ∪ {w}))) + 2 y(δ(w, K))` of inequality (6). -/
noncomputable def pathInequalityLHS {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V)
    (K : Finset V) (z : ExtVec G) : ℝ :=
  (∑ u ∈ commonNeighborsFinset G (insert w (K : Set V)), edgeVal z w u) +
    2 * ∑ u ∈ K, edgeVal z w u

/-- The normal vector `a_{w, K} ∈ ℝ^{V ⊕ E(G)}` such that `a_{w, K} ⬝ᵥ z ≤ 0` is
precisely inequality (6): `y(δ(w, C(K ∪ {w}))) + 2 y(δ(w, K)) - 2 x_w ≤ 0`. -/
noncomputable def pathInequalityVec {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V)
    (K : Finset V) : ExtVec G := by
  classical
  exact fun idx ↦ match idx with
    | .inl v => if v = w then -2 else 0
    | .inr e =>
      if ∃ u ∈ K, e.1 = s(w, u) then 2
      else if ∃ u ∈ commonNeighborsFinset G (insert w (K : Set V)), e.1 = s(w, u) then 1
      else 0

theorem pathInequalityVec_ne_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V)
    (K : Finset V) : pathInequalityVec G w K ≠ 0 := by
  classical
  intro h
  have hw := congrFun h (.inl w)
  simp [pathInequalityVec] at hw

theorem pathInequalityVec_dotProduct {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : V) (K : Finset V) (hK : (K : Set V) ⊆ G.neighborSet w)
    (z : ExtVec G) :
    pathInequalityVec G w K ⬝ᵥ z = pathInequalityLHS G w K z - 2 * z (.inl w) := by
  classical
  rw [dotProduct, Fintype.sum_sum_type]
  have hv : ∑ v : V, pathInequalityVec G w K (.inl v) * z (.inl v) = -2 * z (.inl w) := by
    simp [pathInequalityVec]
  have hdisj : Disjoint K (commonNeighborsFinset G (insert w (K : Set V))) := by
    rw [Finset.disjoint_left]
    intro u huK huC
    rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff] at huC
    exact huC.1 (Set.mem_insert_of_mem w huK)
  have hCsub : (commonNeighborsFinset G (insert w (K : Set V)) : Set V) ⊆ G.neighborSet w := by
    intro u hu
    rw [Finset.mem_coe, mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff] at hu
    exact (hu.2 w (Set.mem_insert w _)).symm
  have hsum_set : ∀ (S : Finset V), (S : Set V) ⊆ G.neighborSet w →
      ∑ e : G.edgeSet, (if ∃ u ∈ S, e.1 = s(w, u) then z (.inr e) else 0) =
        ∑ u ∈ S, edgeVal z w u := by
    intro S hS
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun u hu ↦ ⟨s(w, u), hS hu⟩) ?_ ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu, rfl⟩⟩
    · intro u₁ _ u₂ _ h
      have h' : s(w, u₁) = s(w, u₂) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · rintro ⟨e, he⟩ hmem
      obtain ⟨_, u, hu, rfl⟩ := Finset.mem_filter.mp hmem
      exact ⟨u, hu, rfl⟩
    · intro u hu
      exact edgeVal_of_adj z (hS hu)
  have he : ∑ e : G.edgeSet, pathInequalityVec G w K (.inr e) * z (.inr e) =
      pathInequalityLHS G w K z := by
    have hsplit : ∀ e : G.edgeSet,
        pathInequalityVec G w K (.inr e) * z (.inr e) =
          (if ∃ u ∈ commonNeighborsFinset G (insert w (K : Set V)), e.1 = s(w, u)
            then z (.inr e) else 0) +
          2 * (if ∃ u ∈ K, e.1 = s(w, u) then z (.inr e) else 0) := by
      intro e
      simp only [pathInequalityVec]
      by_cases h1 : ∃ u ∈ K, e.1 = s(w, u)
      · have h2 : ¬ ∃ u ∈ commonNeighborsFinset G (insert w (K : Set V)), e.1 = s(w, u) := by
          rintro ⟨u₂, hu₂, he₂⟩
          obtain ⟨u₁, hu₁, he₁⟩ := h1
          have heq : s(w, u₁) = s(w, u₂) := he₁.symm.trans he₂
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.disjoint_left.mp hdisj hu₁ hu₂
          · exact (G.ne_of_adj (hK hu₁)) rfl
        simp [h1, h2]
      · by_cases h2 : ∃ u ∈ commonNeighborsFinset G (insert w (K : Set V)), e.1 = s(w, u)
        · simp [h1, h2]
        · simp [h1, h2]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_set _ hCsub, hsum_set _ hK, pathInequalityLHS]
  rw [hv, he]
  ring

/-- The polyhedral cone `𝒞_P(G)` defined by inequalities (6)–(8) of the paper:
for each vertex `w` and clique `K ⊆ N(w)`,
`y(δ(w, C(K ∪ {w}))) + 2 y(δ(w, K)) ≤ 2 x_w`, together with `x ≥ 0` and `y ≥ 0`. -/
def pathCone {V : Type*} [Fintype V] (G : SimpleGraph V) : Set (ExtVec G) :=
  {z | (∀ v : V, 0 ≤ z (.inl v)) ∧
    (∀ e : G.edgeSet, 0 ≤ z (.inr e)) ∧
    ∀ (w : V) (K : Finset V), (K : Set V) ⊆ G.neighborSet w → G.IsClique (K : Set V) →
      pathInequalityLHS G w K z ≤ 2 * z (.inl w)}

theorem mem_pathCone_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {z : ExtVec G} :
    z ∈ pathCone G ↔ (∀ v : V, 0 ≤ z (.inl v)) ∧
      (∀ e : G.edgeSet, 0 ≤ z (.inr e)) ∧
      ∀ (w : V) (K : Finset V), (K : Set V) ⊆ G.neighborSet w → G.IsClique (K : Set V) →
        pathInequalityLHS G w K z ≤ 2 * z (.inl w) := Iff.rfl

/-- The linear system `𝒫(G) = 𝒞_P(G) ∩ {(x, y) : x(V) - y(E) = 1}` (equation (11)). -/
def pathPolytopeSystem {V : Type*} [Fintype V] (G : SimpleGraph V) : Set (ExtVec G) :=
  {z ∈ pathCone G | eulerFunctional G z = 1}

theorem mem_pathPolytopeSystem_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {z : ExtVec G} :
    z ∈ pathPolytopeSystem G ↔ z ∈ pathCone G ∧ eulerFunctional G z = 1 := Iff.rfl

/-! ### Orbit-Defining Cliques, Dimension, Facets, and Edge-Set Contraction -/

/-- A clique `K ⊆ N(w)` defines an orbit of `w` if there is no strictly larger clique
`K' ⊆ N(w)` (`K ⊂ K'`) with `K ∪ {w} ∪ C(K ∪ {w}) ⊆ K' ∪ {w} ∪ C(K' ∪ {w})`. -/
def IsOrbitDefiningClique {V : Type*} (G : SimpleGraph V) (w : V) (K : Set V) : Prop :=
  K ⊆ G.neighborSet w ∧ G.IsClique K ∧
    ∀ K' : Set V, K' ⊆ G.neighborSet w → G.IsClique K' → K ⊂ K' →
      ¬ (insert w K ∪ commonNeighbors G (insert w K) ⊆
          insert w K' ∪ commonNeighbors G (insert w K'))

theorem isOrbitDefiningClique_iff {V : Type*} {G : SimpleGraph V} {w : V} {K : Set V} :
    IsOrbitDefiningClique G w K ↔
      K ⊆ G.neighborSet w ∧ G.IsClique K ∧
        ∀ K' : Set V, K' ⊆ G.neighborSet w → G.IsClique K' → K ⊂ K' →
          ¬ (insert w K ∪ commonNeighbors G (insert w K) ⊆
              insert w K' ∪ commonNeighbors G (insert w K')) := Iff.rfl

/-- `S ⊆ ℝ^ι` contains `k` affinely independent points. -/
def HasAffIndepCard {ι : Type*} (S : Set (ι → ℝ)) (k : ℕ) : Prop :=
  ∃ f : Fin k → (ι → ℝ), (∀ i, f i ∈ S) ∧ AffineIndependent ℝ f

theorem hasAffIndepCard_iff {ι : Type*} {S : Set (ι → ℝ)} {k : ℕ} :
    HasAffIndepCard S k ↔ ∃ f : Fin k → (ι → ℝ), (∀ i, f i ∈ S) ∧ AffineIndependent ℝ f :=
  Iff.rfl

/-- The polyhedral dimension of `S ⊆ ℝ^ι`: the maximum number of affinely independent
points in `S` minus `1` (giving `-1` for `S = ∅`). -/
noncomputable def affineDim {ι : Type*} (S : Set (ι → ℝ)) : ℤ :=
  ((sSup {k : ℕ | HasAffIndepCard S k} : ℕ) : ℤ) - 1

theorem affineDim_eq {ι : Type*} (S : Set (ι → ℝ)) :
    affineDim S = ((sSup {k : ℕ | HasAffIndepCard S k} : ℕ) : ℤ) - 1 := by rfl

/-- A linear inequality `a ⬝ᵥ x ≤ α` with `a ≠ 0` is valid for `P ⊆ ℝ^ι`. -/
def IsValidInequality {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (a : ι → ℝ) (α : ℝ) : Prop :=
  a ≠ 0 ∧ ∀ x ∈ P, a ⬝ᵥ x ≤ α

theorem isValidInequality_iff {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} {a : ι → ℝ} {α : ℝ} :
    IsValidInequality P a α ↔ a ≠ 0 ∧ ∀ x ∈ P, a ⬝ᵥ x ≤ α := Iff.rfl

/-- A valid inequality `a ⬝ᵥ x ≤ α` defines a facet of `P ⊆ ℝ^ι` if
`dim(P ∩ {x : a ⬝ᵥ x = α}) = dim P - 1`. -/
def IsFacetDefining {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (a : ι → ℝ) (α : ℝ) : Prop :=
  IsValidInequality P a α ∧ affineDim (P ∩ {x | a ⬝ᵥ x = α}) + 1 = affineDim P

theorem isFacetDefining_iff {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} {a : ι → ℝ} {α : ℝ} :
    IsFacetDefining P a α ↔
      IsValidInequality P a α ∧ affineDim (P ∩ {x | a ⬝ᵥ x = α}) + 1 = affineDim P := Iff.rfl

/-- Equivalence relation on `V` generated by contracting every edge of `G` lying in `F`. -/
def edgeSetSetoid {V : Type*} (G : SimpleGraph V) (F : Set (Sym2 V)) : Setoid V :=
  ⟨Relation.EqvGen (fun u v ↦ G.Adj u v ∧ s(u, v) ∈ F), Relation.EqvGen.is_equivalence _⟩

theorem edgeSetSetoid_rel_iff {V : Type*} {G : SimpleGraph V} {F : Set (Sym2 V)} {u v : V} :
    (edgeSetSetoid G F).r u v ↔ Relation.EqvGen (fun a b ↦ G.Adj a b ∧ s(a, b) ∈ F) u v :=
  Iff.rfl

/-- Contraction `G / F` of an arbitrary set of edges `F ⊆ E(G)` in a simple graph `G`,
defined as the quotient graph collapsing each connected component of `(V, E(G) ∩ F)`. -/
def contractEdges {V : Type*} (G : SimpleGraph V) (F : Set (Sym2 V)) :
    SimpleGraph (Quotient (edgeSetSetoid G F)) :=
  G.quotientGraph (edgeSetSetoid G F)

theorem contractEdges_eq {V : Type*} (G : SimpleGraph V) (F : Set (Sym2 V)) :
    contractEdges G F = G.quotientGraph (edgeSetSetoid G F) := by rfl

theorem isPathExtremity_iff {V : Type*} {G : SimpleGraph V} {W : Finset V} {u : V} :
    IsPathExtremity G W u ↔ u ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W, G.Adj u a → G.Adj u b → a = b := Iff.rfl

theorem isPathInterior_iff {V : Type*} {G : SimpleGraph V} {W : Finset V} {u : V} :
    IsPathInterior G W u ↔ u ∈ W ∧ ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj u a ∧ G.Adj u b := Iff.rfl

theorem pathInequalityLHS_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V)
    (K : Finset V) (z : ExtVec G) :
    pathInequalityLHS G w K z =
      (∑ u ∈ commonNeighborsFinset G (insert w (K : Set V)), edgeVal z w u) +
        2 * ∑ u ∈ K, edgeVal z w u := by rfl

end Papers.arxiv_2512_08554
