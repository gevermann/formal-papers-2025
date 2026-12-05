module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Soft Tree Containment via Low Scanwidth

Core graph-theoretic, phylogenetic-network, scanwidth, resolution, display, soft pseudo-embedding,
and signature definitions for *Exploiting Low Scanwidth to Resolve Soft Polytomies*
(`arXiv:2511.20771`, `main.tex`).

## Main definitions

* `FinDigraph`: finite loopless directed graph on an ambient vertex type `V`, linked to Mathlib's
  `Digraph V` via `FinDigraph.toDigraph`.
* `FinDigraph.IsDAG`, `FinDigraph.IsOutTree`, `FinDigraph.IsNetwork`, `FinDigraph.IsTree`:
  directed acyclic graphs, out-trees, phylogenetic networks, and phylogenetic trees.
* `IsTreeExtension`, `gwSet`, `hwSet`, `scanwidthOf`, `scanwidth`, `IsCanonicalTreeExtension`:
  tree extensions, scanwidth, and canonical tree extensions.
* `IsSubdivStep`, `IsSubdivisionOf`, `IsOutSplitStep`, `IsInSplitStep`, `IsBinaryOutResolution`,
  `IsBinaryInResolution`, `IsBinaryResolution`, `IsLeafRespectingIso`, `FirmlyDisplays`,
  `SoftlyDisplays`: graph operations, binary resolutions, and firm/soft display (`def:fdsd`).
* `BinNetSetup`, `ExtStrictReaches`, `IsDownwardClosedSubforest`, `IsTopArcSetFor`, `DirPath`,
  `EventuallyArcDisjoint`, `IsSoftPseudoEmbedding`, `IsSignature`, `IsValidSignature`:
  objects of Section 3.1 (`as:NTGamma` through `lem:vsigtoparc`).
-/

public section

namespace Papers.arxiv_2511_20771

/-! ### Finite Directed Graphs -/

/-- A finite loopless directed graph `D = (V, A)` on an ambient vertex type `V`, with vertex set
`verts` and arc set `arcs ⊆ {(u, v) ∈ verts × verts | u ≠ v}`. -/
@[ext]
structure FinDigraph (V : Type*) where
  /-- The finite vertex set `V(D)`. -/
  verts : Finset V
  /-- The finite arc set `A(D)`. -/
  arcs : Finset (V × V)
  /-- Every arc's tail belongs to `verts`. -/
  fst_mem_verts : ∀ {u v : V}, (u, v) ∈ arcs → u ∈ verts
  /-- Every arc's head belongs to `verts`. -/
  snd_mem_verts : ∀ {u v : V}, (u, v) ∈ arcs → v ∈ verts
  /-- The digraph has no self-loops. -/
  loopless : ∀ {u v : V}, (u, v) ∈ arcs → u ≠ v

namespace FinDigraph

variable {V : Type*}

/-- The underlying Mathlib `Digraph V` induced by `D.arcs`. -/
@[expose] def toDigraph (D : FinDigraph V) : Digraph V where
  Adj u v := (u, v) ∈ D.arcs

@[simp]
theorem toDigraph_adj (D : FinDigraph V) (u v : V) :
    D.toDigraph.Adj u v ↔ (u, v) ∈ D.arcs :=
  Iff.rfl

/-- The empty digraph `(∅, ∅)`. -/
@[expose] def empty : FinDigraph V where
  verts := ∅
  arcs := ∅
  fst_mem_verts h := by simp at h
  snd_mem_verts h := by simp at h
  loopless h := by simp at h

instance : Inhabited (FinDigraph V) := ⟨empty⟩

/-- Reachability `u ≥_D v`: there is a directed path (possibly length `0`) from `u` to `v` in
`D`. -/
structure Reaches (D : FinDigraph V) (u v : V) : Prop where
  /-- The start vertex lies in `V(D)`. -/
  src_mem : u ∈ D.verts
  /-- The target vertex lies in `V(D)`. -/
  tgt_mem : v ∈ D.verts
  /-- Directed reachability along arcs of `D`. -/
  path : Relation.ReflTransGen D.toDigraph.Adj u v

/-- Strict reachability `u >_D v`: the irreflexive kernel of `≥_D`. -/
structure StrictReaches (D : FinDigraph V) (u v : V) : Prop where
  /-- `u ≥_D v`. -/
  reaches : D.Reaches u v
  /-- `u ≠ v`. -/
  ne : u ≠ v

/-- Reflexivity of reachability on `V(D)`. -/
theorem reaches_refl {D : FinDigraph V} {v : V} (hv : v ∈ D.verts) : D.Reaches v v :=
  ⟨hv, hv, .refl⟩

/-- Transitivity of reachability. -/
theorem reaches_trans {D : FinDigraph V} {u v w : V}
    (h1 : D.Reaches u v) (h2 : D.Reaches v w) : D.Reaches u w :=
  ⟨h1.src_mem, h2.tgt_mem, h1.path.trans h2.path⟩

/-- Every arc yields reachability. -/
theorem reaches_of_arc {D : FinDigraph V} {u v : V} (h : (u, v) ∈ D.arcs) : D.Reaches u v :=
  ⟨D.fst_mem_verts h, D.snd_mem_verts h, Relation.ReflTransGen.single h⟩

/-- Every arc yields strict reachability (by looplessness). -/
theorem strictReaches_of_arc {D : FinDigraph V} {u v : V} (h : (u, v) ∈ D.arcs) :
    D.StrictReaches u v :=
  ⟨reaches_of_arc h, D.loopless h⟩

/-- Weak connectivity: `D` is non-empty and its underlying undirected graph is connected. -/
structure IsWeaklyConnected (D : FinDigraph V) : Prop where
  /-- `V(D)` is non-empty. -/
  verts_nonempty : D.verts.Nonempty
  /-- Every pair of vertices is joined by an undirected walk. -/
  connected : ∀ u ∈ D.verts, ∀ v ∈ D.verts,
    Relation.ReflTransGen (fun x y => (x, y) ∈ D.arcs ∨ (y, x) ∈ D.arcs) u v

/-- `D' ⊆ D`: `D'` is a subdigraph of `D`. -/
structure IsSubdigraph (D' D : FinDigraph V) : Prop where
  /-- Vertex inclusion `V(D') ⊆ V(D)`. -/
  verts_subset : D'.verts ⊆ D.verts
  /-- Arc inclusion `A(D') ⊆ A(D)`. -/
  arcs_subset : D'.arcs ⊆ D.arcs

/-- A directed acyclic graph (DAG): a non-empty finite digraph without directed cycles. -/
structure IsDAG (D : FinDigraph V) : Prop where
  /-- `V(D)` is non-empty. -/
  verts_nonempty : D.verts.Nonempty
  /-- No directed cycle from any vertex back to itself. -/
  acyclic : ∀ v, ¬ Relation.TransGen D.toDigraph.Adj v v

variable [DecidableEq V]

/-- The set of incoming arcs `A⁻_D(v) = {(u, v) ∈ A(D)}`. -/
@[expose] def inArcs (D : FinDigraph V) (v : V) : Finset (V × V) :=
  D.arcs.filter fun e => e.2 = v

/-- The set of outgoing arcs `A⁺_D(v) = {(v, w) ∈ A(D)}`. -/
@[expose] def outArcs (D : FinDigraph V) (v : V) : Finset (V × V) :=
  D.arcs.filter fun e => e.1 = v

/-- The set of parents (in-neighbors) `V⁻_D(v)` of `v`. -/
@[expose] def inNeighbors (D : FinDigraph V) (v : V) : Finset V :=
  (D.inArcs v).image Prod.fst

/-- The set of children (out-neighbors) `V⁺_D(v)` of `v`. -/
@[expose] def outNeighbors (D : FinDigraph V) (v : V) : Finset V :=
  (D.outArcs v).image Prod.snd

/-- The in-degree `deg⁻_D(v) = |V⁻_D(v)|`. -/
@[expose] def inDeg (D : FinDigraph V) (v : V) : ℕ :=
  (D.inNeighbors v).card

/-- The in-degree equals the cardinality of the in-neighbor finset. -/
theorem inDeg_eq_card_inNeighbors (D : FinDigraph V) (v : V) :
    D.inDeg v = (D.inNeighbors v).card :=
  rfl

/-- The out-degree `deg⁺_D(v) = |V⁺_D(v)|`. -/
@[expose] def outDeg (D : FinDigraph V) (v : V) : ℕ :=
  (D.outNeighbors v).card

/-- The out-degree equals the cardinality of the out-neighbor finset. -/
theorem outDeg_eq_card_outNeighbors (D : FinDigraph V) (v : V) :
    D.outDeg v = (D.outNeighbors v).card :=
  rfl

/-- The total degree `deg_D(v) = deg⁻_D(v) + deg⁺_D(v)`. -/
@[expose] def deg (D : FinDigraph V) (v : V) : ℕ :=
  D.inDeg v + D.outDeg v

/-- The maximum out-degree `Δ_D = max_{v ∈ V(D)} deg⁺_D(v)`. -/
@[expose] def maxOutDeg (D : FinDigraph V) : ℕ :=
  D.verts.sup D.outDeg

/-- The maximum in-degree `max_{v ∈ V(D)} deg⁻_D(v)`. -/
@[expose] def maxInDeg (D : FinDigraph V) : ℕ :=
  D.verts.sup D.inDeg

/-- A digraph is binary if its maximum in-degree and maximum out-degree are both at most `2`. -/
structure IsBinary (D : FinDigraph V) : Prop where
  /-- Maximum in-degree is at most `2`. -/
  maxInDeg_le : D.maxInDeg ≤ 2
  /-- Maximum out-degree is at most `2`. -/
  maxOutDeg_le : D.maxOutDeg ≤ 2

/-- A vertex `r ∈ V(D)` is a root of `D` if `deg⁻_D(r) = 0`. -/
structure IsRoot (D : FinDigraph V) (r : V) : Prop where
  /-- `r ∈ V(D)`. -/
  mem_verts : r ∈ D.verts
  /-- `deg⁻_D(r) = 0`. -/
  inDeg_zero : D.inDeg r = 0

/-- A digraph is rooted if it has a unique root. -/
@[expose] def IsRooted (D : FinDigraph V) : Prop :=
  ∃! r, D.IsRoot r

/-- The unique root `root(D)` of a rooted digraph `D`. -/
noncomputable def root (D : FinDigraph V) (h : D.IsRooted) : V :=
  h.choose

/-- `D.root h` is indeed a root of `D`. -/
theorem root_isRoot (D : FinDigraph V) (h : D.IsRooted) : D.IsRoot (D.root h) :=
  h.choose_spec.1

/-- `D.root h` belongs to `D.verts`. -/
theorem root_mem_verts (D : FinDigraph V) (h : D.IsRooted) : D.root h ∈ D.verts :=
  (D.root_isRoot h).mem_verts

/-- `D.root h` has in-degree `0`. -/
theorem inDeg_root (D : FinDigraph V) (h : D.IsRooted) : D.inDeg (D.root h) = 0 :=
  (D.root_isRoot h).inDeg_zero

/-- Any root of a rooted digraph equals `D.root h`. -/
theorem eq_root_of_isRoot {D : FinDigraph V} (h : D.IsRooted) {r : V} (hr : D.IsRoot r) :
    r = D.root h :=
  h.choose_spec.2 r hr

/-- The set of leaves `L(D) = {v ∈ V(D) | deg⁺_D(v) = 0}`. -/
@[expose] def leaves (D : FinDigraph V) : Finset V :=
  D.verts.filter fun v => D.outDeg v = 0

@[simp]
theorem mem_inArcs {D : FinDigraph V} {v : V} {e : V × V} :
    e ∈ D.inArcs v ↔ e ∈ D.arcs ∧ e.2 = v :=
  Finset.mem_filter

@[simp]
theorem mem_outArcs {D : FinDigraph V} {v : V} {e : V × V} :
    e ∈ D.outArcs v ↔ e ∈ D.arcs ∧ e.1 = v :=
  Finset.mem_filter

/-- Membership in `inNeighbors` is equivalent to an incoming arc. -/
theorem mem_inNeighbors {D : FinDigraph V} {v u : V} :
    u ∈ D.inNeighbors v ↔ (u, v) ∈ D.arcs := by
  simp only [inNeighbors, Finset.mem_image, mem_inArcs, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hab, hb⟩, ha⟩ => by subst ha; subst hb; exact hab,
    fun h => ⟨u, v, ⟨h, rfl⟩, rfl⟩⟩

/-- Membership in `outNeighbors` is equivalent to an outgoing arc. -/
theorem mem_outNeighbors {D : FinDigraph V} {v w : V} :
    w ∈ D.outNeighbors v ↔ (v, w) ∈ D.arcs := by
  simp only [outNeighbors, Finset.mem_image, mem_outArcs, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hab, ha⟩, hb⟩ => by subst ha; subst hb; exact hab,
    fun h => ⟨v, w, ⟨h, rfl⟩, rfl⟩⟩

/-- The number of incoming arcs equals `inDeg`. -/
theorem card_inArcs_eq_inDeg (D : FinDigraph V) (v : V) : (D.inArcs v).card = D.inDeg v := by
  rw [inDeg, inNeighbors, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ hfst
  have h1 := (mem_inArcs.mp he₁).2
  have h2 := (mem_inArcs.mp he₂).2
  exact Prod.ext hfst (h1.trans h2.symm)

/-- The number of outgoing arcs equals `outDeg`. -/
theorem card_outArcs_eq_outDeg (D : FinDigraph V) (v : V) : (D.outArcs v).card = D.outDeg v := by
  rw [outDeg, outNeighbors, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ hsnd
  have h1 := (mem_outArcs.mp he₁).2
  have h2 := (mem_outArcs.mp he₂).2
  exact Prod.ext (h1.trans h2.symm) hsnd

/-- Membership characterization for `leaves`. -/
theorem mem_leaves {D : FinDigraph V} {v : V} :
    v ∈ D.leaves ↔ v ∈ D.verts ∧ D.outDeg v = 0 :=
  Finset.mem_filter

/-- `outDeg v = 0` iff `v` has no outgoing arcs. -/
theorem outDeg_eq_zero_iff {D : FinDigraph V} {v : V} :
    D.outDeg v = 0 ↔ ∀ w, (v, w) ∉ D.arcs := by
  rw [outDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h w hw => h w (mem_outNeighbors.mpr hw),
    fun h w hw => h w (mem_outNeighbors.mp hw)⟩

/-- `inDeg v = 0` iff `v` has no incoming arcs. -/
theorem inDeg_eq_zero_iff {D : FinDigraph V} {v : V} :
    D.inDeg v = 0 ↔ ∀ u, (u, v) ∉ D.arcs := by
  rw [inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h u hu => h u (mem_inNeighbors.mpr hu),
    fun h u hu => h u (mem_inNeighbors.mp hu)⟩

/-- `outDeg v ≤ maxOutDeg` for every `v ∈ V(D)`. -/
theorem outDeg_le_maxOutDeg {D : FinDigraph V} {v : V} (hv : v ∈ D.verts) :
    D.outDeg v ≤ D.maxOutDeg :=
  Finset.le_sup (f := D.outDeg) hv

/-- `inDeg v ≤ maxInDeg` for every `v ∈ V(D)`. -/
theorem inDeg_le_maxInDeg {D : FinDigraph V} {v : V} (hv : v ∈ D.verts) :
    D.inDeg v ≤ D.maxInDeg :=
  Finset.le_sup (f := D.inDeg) hv

/-- Removing a vertex set `U` from `D` produces `D - U`. -/
@[expose] def deleteVerts (D : FinDigraph V) (U : Finset V) : FinDigraph V where
  verts := D.verts \ U
  arcs := D.arcs.filter fun e => e.1 ∉ U ∧ e.2 ∉ U
  fst_mem_verts h := by
    rw [Finset.mem_filter] at h
    exact Finset.mem_sdiff.mpr ⟨D.fst_mem_verts h.1, h.2.1⟩
  snd_mem_verts h := by
    rw [Finset.mem_filter] at h
    exact Finset.mem_sdiff.mpr ⟨D.snd_mem_verts h.1, h.2.2⟩
  loopless h := D.loopless (Finset.mem_filter.mp h).1

/-- Removing a single vertex `v` from `D` produces `D - v`. -/
@[expose] def deleteVert (D : FinDigraph V) (v : V) : FinDigraph V :=
  D.deleteVerts {v}

/-- The induced subdigraph `D[U]` on `V(D) ∩ U`. -/
@[expose] def induce (D : FinDigraph V) (U : Finset V) : FinDigraph V where
  verts := D.verts ∩ U
  arcs := D.arcs.filter fun e => e.1 ∈ U ∧ e.2 ∈ U
  fst_mem_verts h := by
    rw [Finset.mem_filter] at h
    exact Finset.mem_inter.mpr ⟨D.fst_mem_verts h.1, h.2.1⟩
  snd_mem_verts h := by
    rw [Finset.mem_filter] at h
    exact Finset.mem_inter.mpr ⟨D.snd_mem_verts h.1, h.2.2⟩
  loopless h := D.loopless (Finset.mem_filter.mp h).1

/-- The union `D₁ ∪ D₂ = (V(D₁) ∪ V(D₂), A(D₁) ∪ A(D₂))`. -/
@[expose] def union (D₁ D₂ : FinDigraph V) : FinDigraph V where
  verts := D₁.verts ∪ D₂.verts
  arcs := D₁.arcs ∪ D₂.arcs
  fst_mem_verts h := by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.mem_union_left _ (D₁.fst_mem_verts h1)
    · exact Finset.mem_union_right _ (D₂.fst_mem_verts h2)
  snd_mem_verts h := by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.mem_union_left _ (D₁.snd_mem_verts h1)
    · exact Finset.mem_union_right _ (D₂.snd_mem_verts h2)
  loopless h := by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact D₁.loopless h1
    · exact D₂.loopless h2

/-- `D'` is a leaf-monotone subdigraph of `D`: `D' ⊆ D` and `L(D') ⊆ L(D)`. -/
structure IsLeafMonotoneSubdigraph (D' D : FinDigraph V) : Prop where
  /-- `D'` is a subdigraph of `D`. -/
  isSubdigraph : D'.IsSubdigraph D
  /-- Every leaf of `D'` is a leaf of `D`. -/
  leaves_subset : D'.leaves ⊆ D.leaves

/-- An out-tree: a rooted DAG in which every vertex has in-degree at most `1`. -/
structure IsOutTree (D : FinDigraph V) : Prop where
  /-- The out-tree is a DAG. -/
  isDAG : D.IsDAG
  /-- The out-tree is rooted. -/
  isRooted : D.IsRooted
  /-- Every vertex has in-degree at most `1`. -/
  inDeg_le_one : ∀ v ∈ D.verts, D.inDeg v ≤ 1

/-- A phylogenetic network: a rooted DAG whose root has out-degree at least `2` and in which each
non-root vertex either has in-degree `1` (tree vertex) or out-degree `1` (reticulation),
but not both. -/
structure IsNetwork (D : FinDigraph V) : Prop where
  /-- The network is a DAG. -/
  isDAG : D.IsDAG
  /-- The network is rooted. -/
  isRooted : D.IsRooted
  /-- The root has out-degree at least `2`. -/
  root_outDeg : 2 ≤ D.outDeg (D.root isRooted)
  /-- Every non-root vertex has either `inDeg = 1` or `outDeg = 1`, but not both. -/
  nonroot_deg : ∀ v ∈ D.verts, v ≠ D.root isRooted →
    (D.inDeg v = 1 ∧ D.outDeg v ≠ 1) ∨ (D.outDeg v = 1 ∧ D.inDeg v ≠ 1)

/-- A phylogenetic tree: a phylogenetic network with no reticulations (equivalently, an
out-tree). -/
structure IsTree (D : FinDigraph V) : Prop where
  /-- The tree is a phylogenetic network. -/
  isNetwork : D.IsNetwork
  /-- The tree is an out-tree (no reticulations). -/
  isOutTree : D.IsOutTree

/-- The subtree `D_u = D[{w ∈ V(D) | u ≥_D w}]` rooted at `u` in a DAG `D`. -/
noncomputable def subtree (D : FinDigraph V) (u : V) : FinDigraph V := by
  classical
  exact D.induce (D.verts.filter fun w => D.Reaches u w)

/-- Subtree vertex membership: `w ∈ V(D_u) ↔ u ≥_D w`. -/
theorem mem_subtree_verts {D : FinDigraph V} {u w : V} :
    w ∈ (D.subtree u).verts ↔ D.Reaches u w := by
  classical
  simp only [subtree, induce, Finset.mem_inter, Finset.mem_filter]
  exact ⟨fun h => h.2.2, fun h => ⟨h.tgt_mem, h.tgt_mem, h⟩⟩

/-- Subtree arc membership: `(a, b) ∈ A(D_u) ↔ (a, b) ∈ A(D) ∧ u ≥_D a ∧ u ≥_D b`. -/
theorem mem_subtree_arcs {D : FinDigraph V} {u a b : V} :
    (a, b) ∈ (D.subtree u).arcs ↔ (a, b) ∈ D.arcs ∧ D.Reaches u a ∧ D.Reaches u b := by
  classical
  simp only [subtree, induce, Finset.mem_filter]
  exact ⟨fun ⟨h, ha, hb⟩ => ⟨h, ha.2, hb.2⟩,
    fun ⟨h, ha, hb⟩ => ⟨h, ⟨D.fst_mem_verts h, ha⟩, ⟨D.snd_mem_verts h, hb⟩⟩⟩

/-- Attach a new root `ρ ∉ V(D)` with a single arc `(ρ, root(D))` to a rooted digraph `D`. -/
noncomputable def addRoot (D : FinDigraph V) (ρ : V) (hρ : ρ ∉ D.verts) (hR : D.IsRooted) :
    FinDigraph V where
  verts := insert ρ D.verts
  arcs := insert (ρ, D.root hR) D.arcs
  fst_mem_verts h := by
    rcases Finset.mem_insert.mp h with h1 | h2
    · cases h1; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (D.fst_mem_verts h2)
  snd_mem_verts h := by
    rcases Finset.mem_insert.mp h with h1 | h2
    · cases h1; exact Finset.mem_insert_of_mem (D.root_mem_verts hR)
    · exact Finset.mem_insert_of_mem (D.snd_mem_verts h2)
  loopless h := by
    rcases Finset.mem_insert.mp h with h1 | h2
    · cases h1; exact fun heq => hρ (heq ▸ D.root_mem_verts hR)
    · exact D.loopless h2

@[simp]
theorem addRoot_verts (D : FinDigraph V) (ρ : V) (hρ : ρ ∉ D.verts) (hR : D.IsRooted) :
    (D.addRoot ρ hρ hR).verts = insert ρ D.verts := by rfl

@[simp]
theorem addRoot_arcs (D : FinDigraph V) (ρ : V) (hρ : ρ ∉ D.verts) (hR : D.IsRooted) :
    (D.addRoot ρ hρ hR).arcs = insert (ρ, D.root hR) D.arcs := by rfl

end FinDigraph

/-! ### Scanwidth and Tree Extensions -/

section Scanwidth

variable {V : Type*}

/-- The scanwidth arc set `GW^D_t(Γ) = {(u, v) ∈ A(D) | u >_Γ t ≥_Γ v}` cut above `t`. -/
noncomputable def gwSet (D Γ : FinDigraph V) (t : V) : Finset (V × V) := by
  classical
  exact D.arcs.filter fun e => Γ.StrictReaches e.1 t ∧ Γ.Reaches t e.2

/-- The arc set `HW^D_t(Γ) = {(u, v) ∈ A(D) | u ≥_Γ t >_Γ v}` cut right below `t`. -/
noncomputable def hwSet (D Γ : FinDigraph V) (t : V) : Finset (V × V) := by
  classical
  exact D.arcs.filter fun e => Γ.Reaches e.1 t ∧ Γ.StrictReaches t e.2

/-- The scanwidth `sw_D(Γ) = max_{t ∈ V(Γ)} |GW^D_t(Γ)|` of a tree extension `Γ`. -/
noncomputable def scanwidthOf (D Γ : FinDigraph V) : ℕ :=
  Γ.verts.sup fun t => (gwSet D Γ t).card

/-- Membership characterization for `gwSet`. -/
theorem mem_gwSet {D Γ : FinDigraph V} {t : V} {e : V × V} :
    e ∈ gwSet D Γ t ↔ e ∈ D.arcs ∧ Γ.StrictReaches e.1 t ∧ Γ.Reaches t e.2 := by
  classical
  simp [gwSet]

/-- Membership characterization for `hwSet`. -/
theorem mem_hwSet {D Γ : FinDigraph V} {t : V} {e : V × V} :
    e ∈ hwSet D Γ t ↔ e ∈ D.arcs ∧ Γ.Reaches e.1 t ∧ Γ.StrictReaches t e.2 := by
  classical
  simp [hwSet]

/-- The cardinality of `GW^D_t(Γ)` is at most `sw_D(Γ)`. -/
theorem card_gwSet_le_scanwidthOf {D Γ : FinDigraph V} {t : V} (ht : t ∈ Γ.verts) :
    (gwSet D Γ t).card ≤ scanwidthOf D Γ :=
  Finset.le_sup (f := fun v => (gwSet D Γ v).card) ht

/-- `scanwidthOf D Γ ≤ k` iff every `t ∈ V(Γ)` has `|GW^D_t(Γ)| ≤ k`. -/
theorem scanwidthOf_le_iff {D Γ : FinDigraph V} {k : ℕ} :
    scanwidthOf D Γ ≤ k ↔ ∀ t ∈ Γ.verts, (gwSet D Γ t).card ≤ k :=
  Finset.sup_le_iff

variable [DecidableEq V]

/-- A tree extension `Γ` of a DAG `D` is an out-tree on `V(Γ) = V(D)` with `A(D) ⊆ >_Γ`. -/
structure IsTreeExtension (D Γ : FinDigraph V) : Prop where
  /-- `Γ` is an out-tree. -/
  isOutTree : Γ.IsOutTree
  /-- `V(Γ) = V(D)`. -/
  verts_eq : Γ.verts = D.verts
  /-- Every arc of `D` respects strict reachability in `Γ`. -/
  arc_strictReaches : ∀ e ∈ D.arcs, Γ.StrictReaches e.1 e.2

/-- The scanwidth `sw(D)` of a DAG `D`: minimum `sw_D(Γ)` over all tree extensions `Γ` of `D`. -/
noncomputable def scanwidth (D : FinDigraph V) : ℕ :=
  sInf {k : ℕ | ∃ Γ : FinDigraph V, IsTreeExtension D Γ ∧ scanwidthOf D Γ = k}

/-- A canonical tree extension `Γ` of a rooted DAG `D`: `D[{v ∈ V(D) | t ≥_Γ v}]` is weakly
connected for every `t ∈ V(Γ)`. -/
structure IsCanonicalTreeExtension (D Γ : FinDigraph V) : Prop where
  /-- `Γ` is a tree extension of `D`. -/
  isTreeExtension : IsTreeExtension D Γ
  /-- Every subtree vertex set `V(Γ_t)` induces a weakly connected subdigraph of `D`. -/
  subtree_weaklyConnected : ∀ t ∈ Γ.verts,
    (D.induce (@Finset.filter _ (fun w => Γ.Reaches t w) (Classical.decPred _)
      Γ.verts)).IsWeaklyConnected

/-- Every tree extension gives an upper bound on `scanwidth D`. -/
theorem scanwidth_le_scanwidthOf {D Γ : FinDigraph V} (hΓ : IsTreeExtension D Γ) :
    scanwidth D ≤ scanwidthOf D Γ :=
  Nat.sInf_le ⟨Γ, hΓ, rfl⟩

/-- If `D` admits a tree extension, then some tree extension achieves `scanwidth D`. -/
theorem exists_treeExtension_scanwidth {D : FinDigraph V}
    (hex : ∃ Γ : FinDigraph V, IsTreeExtension D Γ) :
    ∃ Γ : FinDigraph V, IsTreeExtension D Γ ∧ scanwidthOf D Γ = scanwidth D := by
  obtain ⟨Γ₀, hΓ₀⟩ := hex
  have hne : {k : ℕ | ∃ Γ : FinDigraph V, IsTreeExtension D Γ ∧ scanwidthOf D Γ = k}.Nonempty :=
    ⟨scanwidthOf D Γ₀, Γ₀, hΓ₀, rfl⟩
  exact Nat.sInf_mem hne

end Scanwidth

/-! ### Subdivision, Splitting, Binary Resolutions, and Display -/

section Display

variable {V : Type*} [DecidableEq V]

/-- Single arc subdivision step: subdivide `(u, v) ∈ A(D)` with a fresh vertex `w ∉ V(D)`. -/
@[expose] def IsSubdivStep (D D' : FinDigraph V) : Prop :=
  ∃ u v w : V,
    (u, v) ∈ D.arcs ∧ w ∉ D.verts ∧
    D'.verts = insert w D.verts ∧
    D'.arcs = insert (u, w) (insert (w, v) (D.arcs.erase (u, v)))

/-- `D'` is a subdivision of `D` if `D'` is obtained from `D` by finitely many arc subdivisions. -/
@[expose] def IsSubdivisionOf (D' D : FinDigraph V) : Prop :=
  Relation.ReflTransGen IsSubdivStep D D'

/-- Single out-splitting step (Definition 1, `main.tex:481-490`): split two distinct children
`u, w ∈ V⁺_N(v)` from a vertex `v` of out-degree at least `3` via a fresh vertex `x ∉ V(N)`. -/
@[expose] def IsOutSplitStep (N N' : FinDigraph V) : Prop :=
  ∃ v u w x : V,
    v ∈ N.verts ∧ 3 ≤ N.outDeg v ∧
    (v, u) ∈ N.arcs ∧ (v, w) ∈ N.arcs ∧ u ≠ w ∧ x ∉ N.verts ∧
    N'.verts = insert x N.verts ∧
    N'.arcs = insert (v, x) (insert (x, u) (insert (x, w)
      ((N.arcs.erase (v, u)).erase (v, w))))

/-- Single in-splitting step (Definition 2, `main.tex:496-505`): split two distinct parents
`u, w ∈ V⁻_N(v)` from a vertex `v` of in-degree at least `3` via a fresh vertex `x ∉ V(N)`. -/
@[expose] def IsInSplitStep (N N' : FinDigraph V) : Prop :=
  ∃ v u w x : V,
    v ∈ N.verts ∧ 3 ≤ N.inDeg v ∧
    (u, v) ∈ N.arcs ∧ (w, v) ∈ N.arcs ∧ u ≠ w ∧ x ∉ N.verts ∧
    N'.verts = insert x N.verts ∧
    N'.arcs = insert (u, x) (insert (w, x) (insert (x, v)
      ((N.arcs.erase (u, v)).erase (w, v))))

/-- A binary out-resolution of `N` is obtained through exhaustive out-splitting (Definition 3). -/
structure IsBinaryOutResolution (N' N : FinDigraph V) : Prop where
  /-- Sequence of out-splitting steps from `N` to `N'`. -/
  steps : Relation.ReflTransGen IsOutSplitStep N N'
  /-- Exhaustiveness: every vertex has out-degree at most `2`. -/
  maxOutDeg_le : N'.maxOutDeg ≤ 2

/-- A binary in-resolution of `N` is obtained through exhaustive in-splitting (Definition 3). -/
structure IsBinaryInResolution (N' N : FinDigraph V) : Prop where
  /-- Sequence of in-splitting steps from `N` to `N'`. -/
  steps : Relation.ReflTransGen IsInSplitStep N N'
  /-- Exhaustiveness: every vertex has in-degree at most `2`. -/
  maxInDeg_le : N'.maxInDeg ≤ 2

/-- A binary resolution of `N` is a binary out-resolution of a binary in-resolution of `N`
(Definition 3, `main.tex:511-518`). -/
@[expose] def IsBinaryResolution (N' N : FinDigraph V) : Prop :=
  ∃ M : FinDigraph V, IsBinaryInResolution M N ∧ IsBinaryOutResolution N' M

/-- A leaf-respecting isomorphism `ι : V(D) → V(D')` between `D` and `D'` with `L(D) = L(D')`
and `ι|_{L(D)} = id_{L(D)}` (Definition 4, `main.tex:525-532`). -/
structure IsLeafRespectingIso (D D' : FinDigraph V) (ι : V → V) : Prop where
  /-- The two digraphs have the same leaf set. -/
  leaves_eq : D.leaves = D'.leaves
  /-- `ι` maps `V(D)` into `V(D')`. -/
  mapsTo : ∀ v ∈ D.verts, ι v ∈ D'.verts
  /-- `ι` is injective on `V(D)`. -/
  injOn : Set.InjOn ι (D.verts : Set V)
  /-- `ι` is surjective from `V(D)` onto `V(D')`. -/
  surjOn : Set.SurjOn ι (D.verts : Set V) (D'.verts : Set V)
  /-- `ι` preserves and reflects arcs. -/
  map_arc_iff : ∀ u ∈ D.verts, ∀ v ∈ D.verts, (ι u, ι v) ∈ D'.arcs ↔ (u, v) ∈ D.arcs
  /-- `ι` fixes every leaf of `D`. -/
  leaf_id : ∀ ℓ ∈ D.leaves, ι ℓ = ℓ

/-- `N` firmly displays `T` if there is a leaf-respecting isomorphism between a subdivision of `T`
and a leaf-monotone subdigraph of `N` (Definition 5, `def:fdsd`, `main.tex:537-543`). -/
@[expose] def FirmlyDisplays (N T : FinDigraph V) : Prop :=
  ∃ (T' N' : FinDigraph V) (ι : V → V),
    IsSubdivisionOf T' T ∧ N'.IsLeafMonotoneSubdigraph N ∧ IsLeafRespectingIso T' N' ι

/-- `N` softly displays `T` if some binary resolution of `N` firmly displays some binary
resolution of `T` (Definition 5, `def:fdsd`, `main.tex:544-548`). -/
@[expose] def SoftlyDisplays (N T : FinDigraph V) : Prop :=
  ∃ (N' T' : FinDigraph V),
    IsBinaryResolution N' N ∧ IsBinaryResolution T' T ∧ FirmlyDisplays N' T'

end Display

/-! ### Section 3.1: Binary Network Setup, Downward-Closed Subforests, Paths, and Signatures -/

section BinNet

/-- Standing setup for Section 3.1 (Assumption 1, `as:NTGamma`, `main.tex:590-599`): a binary
phylogenetic network `N*`, a phylogenetic tree `T*` with `L(T*) = L(N*)`, attached new roots
`ρ_N ∉ V(N*)` and `ρ_T ∉ V(T*)`, and a canonical tree extension `Γ` of `N`. -/
structure BinNetSetup (V : Type*) [DecidableEq V] where
  /-- The binary phylogenetic network `N*`. -/
  NStar : FinDigraph V
  /-- The phylogenetic tree `T*`. -/
  TStar : FinDigraph V
  /-- `N*` is a phylogenetic network. -/
  NStar_net : NStar.IsNetwork
  /-- `N*` is binary. -/
  NStar_bin : NStar.IsBinary
  /-- `T*` is a phylogenetic tree. -/
  TStar_tree : TStar.IsTree
  /-- `T*` and `N*` share the same leaf set. -/
  leaves_eq : TStar.leaves = NStar.leaves
  /-- The new root `ρ_N ∉ V(N*)`. -/
  rhoN : V
  /-- `ρ_N` is fresh for `N*`. -/
  rhoN_notMem : rhoN ∉ NStar.verts
  /-- The new root `ρ_T ∉ V(T*)`. -/
  rhoT : V
  /-- `ρ_T` is fresh for `T*`. -/
  rhoT_notMem : rhoT ∉ TStar.verts
  /-- A canonical tree extension `Γ` of `N`. -/
  Gamma : FinDigraph V
  /-- `Γ` is a canonical tree extension of `N`. -/
  Gamma_canon :
    IsCanonicalTreeExtension (NStar.addRoot rhoN rhoN_notMem NStar_net.isRooted) Gamma

variable {V : Type*} [DecidableEq V]

/-- The rooted DAG `N` obtained from `N*` by attaching `ρ_N`. -/
@[expose] noncomputable def BinNetSetup.N (setup : BinNetSetup V) : FinDigraph V :=
  setup.NStar.addRoot setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted

/-- `setup.N` is `setup.NStar` with fresh root `setup.rhoN` attached. -/
theorem BinNetSetup.N_eq_addRoot (setup : BinNetSetup V) :
    setup.N = setup.NStar.addRoot setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted :=
  rfl

/-- The out-tree `T` obtained from `T*` by attaching `ρ_T`. -/
@[expose] noncomputable def BinNetSetup.T (setup : BinNetSetup V) : FinDigraph V :=
  setup.TStar.addRoot setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted

/-- `setup.T` is `setup.TStar` with fresh root `setup.rhoT` attached. -/
theorem BinNetSetup.T_eq_addRoot (setup : BinNetSetup V) :
    setup.T = setup.TStar.addRoot setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted
      :=
  rfl

/-- Extended strict reachability `>_D` on `V(D) ⊎ A(D)` (Definition 6, `main.tex:605-616`). -/
@[expose] def ExtStrictReaches (D : FinDigraph V) : V ⊕ (V × V) → V ⊕ (V × V) → Prop
  | .inl u, .inl v => D.StrictReaches u v
  | .inr a, .inr b => a ∈ D.arcs ∧ b ∈ D.arcs ∧ D.Reaches a.2 b.1
  | .inl u, .inr b => b ∈ D.arcs ∧ D.Reaches u b.1
  | .inr a, .inl v => a ∈ D.arcs ∧ D.Reaches a.2 v

/-- A downward-closed subforest `F` of `T` has no isolated vertices and is closed under `>_T` on
arcs (Definition 7, `main.tex:624-628`). -/
structure IsDownwardClosedSubforest (T F : FinDigraph V) : Prop where
  /-- `F` is a subdigraph of `T`. -/
  isSubdigraph : F.IsSubdigraph T
  /-- `F` contains no isolated vertices. -/
  no_isolated : ∀ v ∈ F.verts, F.deg v ≠ 0
  /-- Downward closure under `>_T` on arcs. -/
  downward_closed : ∀ a ∈ F.arcs, ∀ b ∈ T.arcs, T.Reaches a.2 b.1 → b ∈ F.arcs

/-- The set of top arcs `{(x, y) ∈ A(F) | deg⁻_F(x) = 0}` of `F` (Definition 7). -/
@[expose] def topArcs (F : FinDigraph V) : Finset (V × V) :=
  F.arcs.filter fun e => F.inDeg e.1 = 0

/-- Membership in `topArcs F`. -/
theorem mem_topArcs {F : FinDigraph V} {e : V × V} :
    e ∈ topArcs F ↔ e ∈ F.arcs ∧ F.inDeg e.1 = 0 :=
  Finset.mem_filter

/-- The forest below an arc set `S ⊆ A(T)` in `T`. -/
noncomputable def forestBelow (T : FinDigraph V) (S : Finset (V × V)) : FinDigraph V := by
  classical
  let A := T.arcs.filter fun b => b ∈ S ∨ ∃ a ∈ S, T.Reaches a.2 b.1
  exact
    { verts := A.image Prod.fst ∪ A.image Prod.snd
      arcs := A
      fst_mem_verts := fun h => Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst h)
      snd_mem_verts := fun h => Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd h)
      loopless := fun h => T.loopless (Finset.mem_filter.mp h).1 }

/-- Membership in `(forestBelow T S).arcs`. -/
theorem mem_forestBelow_arcs {T : FinDigraph V} {S : Finset (V × V)} {b : V × V} :
    b ∈ (forestBelow T S).arcs ↔ b ∈ T.arcs ∧ (b ∈ S ∨ ∃ a ∈ S, T.Reaches a.2 b.1) := by
  classical
  simp [forestBelow]

/-- Membership in `(forestBelow T S).verts`. -/
theorem mem_forestBelow_verts {T : FinDigraph V} {S : Finset (V × V)} {v : V} :
    v ∈ (forestBelow T S).verts ↔
      ∃ e ∈ (forestBelow T S).arcs, e.1 = v ∨ e.2 = v := by
  classical
  simp only [forestBelow, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  · rintro ⟨e, he, rfl | rfl⟩
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩

/-- `S` is a top-arc set for leaf set `L₀` in `T` (Definition 7, `main.tex:629-633`). -/
@[expose] def IsTopArcSetFor (T : FinDigraph V) (S : Finset (V × V)) (L₀ : Finset V) : Prop :=
  ∃ F : FinDigraph V, IsDownwardClosedSubforest T F ∧ S = topArcs F ∧ F.leaves = L₀

/-- A directed path of length at least `1` in `D`, represented by its vertex list. -/
@[ext]
structure DirPath (D : FinDigraph V) where
  /-- The ordered sequence of vertices along the path. -/
  verts : List V
  /-- Length at least `1` (at least `2` vertices). -/
  two_le_length : 2 ≤ verts.length
  /-- Every consecutive pair of vertices is an arc of `D`. -/
  chain_arcs : verts.IsChain fun u v => (u, v) ∈ D.arcs

namespace DirPath

variable {D : FinDigraph V}

/-- The starting vertex of a directed path `P`. -/
@[expose] def first (P : DirPath D) : V :=
  P.verts[0]'(by have := P.two_le_length; omega)

omit [DecidableEq V] in
/-- The starting vertex of `P` is `P.verts[0]`. -/
theorem first_eq_getElem (P : DirPath D) :
    P.first = P.verts[0]'(by have := P.two_le_length; omega) :=
  rfl

/-- The ending vertex of a directed path `P`. -/
@[expose] def last (P : DirPath D) : V :=
  P.verts[P.verts.length - 1]'(by have := P.two_le_length; omega)

omit [DecidableEq V] in
/-- The ending vertex of `P` is `P.verts[P.verts.length - 1]`. -/
theorem last_eq_getElem (P : DirPath D) :
    P.last = P.verts[P.verts.length - 1]'(by have := P.two_le_length; omega) :=
  rfl

/-- The first arc of a directed path `P`. -/
@[expose] def firstArc (P : DirPath D) : V × V :=
  (P.verts[0]'(by have := P.two_le_length; omega),
   P.verts[1]'(by have := P.two_le_length; omega))

omit [DecidableEq V] in
/-- The first arc of `P` is `(P.verts[0], P.verts[1])`. -/
theorem firstArc_eq_pair (P : DirPath D) :
    P.firstArc =
      (P.verts[0]'(by have := P.two_le_length; omega),
       P.verts[1]'(by have := P.two_le_length; omega)) :=
  rfl

/-- The list of arcs traversed by `P`. -/
@[expose] def arcList (P : DirPath D) : List (V × V) :=
  P.verts.zip P.verts.tail

omit [DecidableEq V] in
/-- The arc list of `P` equals `P.verts.zip P.verts.tail`. -/
theorem arcList_eq_zip_tail (P : DirPath D) : P.arcList = P.verts.zip P.verts.tail :=
  rfl

/-- The finite set of arcs traversed by `P`. -/
@[expose] def arcSet (P : DirPath D) : Finset (V × V) :=
  P.arcList.toFinset

/-- The arc set of `P` is `P.arcList.toFinset`. -/
theorem arcSet_eq_toFinset (P : DirPath D) : P.arcSet = P.arcList.toFinset :=
  rfl

/-- Membership in `P.arcSet` is membership in `P.arcList`. -/
theorem mem_arcSet_iff {P : DirPath D} {e : V × V} : e ∈ P.arcSet ↔ e ∈ P.arcList :=
  List.mem_toFinset

/-- The number of arcs in `P`. -/
@[expose] def length (P : DirPath D) : ℕ :=
  P.verts.length - 1

/-- Construct a length-`1` path from a single arc `(u, v) ∈ A(D)`. -/
@[expose] def single {u v : V} (h : (u, v) ∈ D.arcs) : DirPath D where
  verts := [u, v]
  two_le_length := by simp
  chain_arcs := by simp [h]

omit [DecidableEq V] in
/-- The vertex list of `DirPath.single h` is `[u, v]`. -/
theorem single_verts {u v : V} (h : (u, v) ∈ D.arcs) : (DirPath.single h).verts = [u, v] :=
  rfl

/-- Prepend a vertex `u` with arc `(u, P.first) ∈ A(D)` to `P`. -/
@[expose] def cons (u : V) (P : DirPath D) (hu : (u, P.first) ∈ D.arcs) : DirPath D where
  verts := u :: P.verts
  two_le_length := by have := P.two_le_length; simp; omega
  chain_arcs := by
    cases hv : P.verts with
    | nil => have := P.two_le_length; simp [hv] at this
    | cons x xs =>
      have hch := P.chain_arcs
      rw [hv] at hch
      have hfirst : P.first = x := by simp [first, hv]
      rw [hfirst] at hu
      exact List.IsChain.cons_cons hu hch

omit [DecidableEq V] in
/-- The vertex list of `DirPath.cons u P hu` is `u :: P.verts`. -/
theorem cons_verts (u : V) (P : DirPath D) (hu : (u, P.first) ∈ D.arcs) :
    (DirPath.cons u P hu).verts = u :: P.verts :=
  rfl

/-- Remove the first vertex of `P` when `P` has length at least `2` (`3 ≤ P.verts.length`). -/
@[expose] def tailPath (P : DirPath D) (h : 3 ≤ P.verts.length) : DirPath D where
  verts := P.verts.tail
  two_le_length := by simp; omega
  chain_arcs := by
    cases hv : P.verts with
    | nil => simp [hv] at h
    | cons x xs =>
      have hch := P.chain_arcs
      rw [hv] at hch
      exact hch.tail

omit [DecidableEq V] in
/-- The vertex list of `P.tailPath h` is `P.verts.tail`. -/
theorem tailPath_verts (P : DirPath D) (h : 3 ≤ P.verts.length) :
    (P.tailPath h).verts = P.verts.tail :=
  rfl

omit [DecidableEq V] in
private theorem mem_of_isChain_zip_tail {R : V → V → Prop} :
    ∀ {l : List V}, l.IsChain R → ∀ {u v : V}, (u, v) ∈ l.zip l.tail → R u v
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: t, hc, u, v, h => by
    rw [List.isChain_cons_cons] at hc
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h'
    · exact hc.1
    · exact mem_of_isChain_zip_tail hc.2 h'

/-- Convert a directed path into a subdigraph of `D`. -/
@[expose] def toFinDigraph (P : DirPath D) : FinDigraph V where
  verts := P.verts.toFinset
  arcs := P.arcSet
  fst_mem_verts := by
    intro u v huv
    rw [arcSet, List.mem_toFinset, arcList] at huv
    exact List.mem_toFinset.mpr (List.of_mem_zip huv).1
  snd_mem_verts := by
    intro u v huv
    rw [arcSet, List.mem_toFinset, arcList] at huv
    exact List.mem_toFinset.mpr (List.mem_of_mem_tail (List.of_mem_zip huv).2)
  loopless := by
    intro u v huv
    rw [arcSet, List.mem_toFinset, arcList] at huv
    exact D.loopless (mem_of_isChain_zip_tail P.chain_arcs huv)

end DirPath

/-- Two directed paths are arc-disjoint if their arc sets are disjoint. -/
@[expose] def ArcDisjoint {D : FinDigraph V} (P Q : DirPath D) : Prop :=
  Disjoint P.arcSet Q.arcSet

/-- Characterization of `ArcDisjoint` via `Disjoint` on arc sets. -/
theorem arcDisjoint_iff_disjoint {D : FinDigraph V} {P Q : DirPath D} :
    ArcDisjoint P Q ↔ Disjoint P.arcSet Q.arcSet :=
  Iff.rfl

/-- Inductive core of eventual arc-disjointness on vertex lists (Definition 8, `main.tex:640-645`):
either the two distinct paths of length `≥ 1` are arc-disjoint, or they share a starting vertex `v`
and removing `v` leaves eventually arc-disjoint paths. -/
inductive EventuallyArcDisjointList : List V → List V → Prop
  | disjoint {p q : List V} (hp : 2 ≤ p.length) (hq : 2 ≤ q.length) (hne : p ≠ q)
      (hdisj : Disjoint (p.zip p.tail).toFinset (q.zip q.tail).toFinset) :
      EventuallyArcDisjointList p q
  | cons {v : V} {p q : List V} (h : EventuallyArcDisjointList p q) :
      EventuallyArcDisjointList (v :: p) (v :: q)

/-- Two directed paths `P, Q` in `D` are eventually arc-disjoint (Definition 8). -/
@[expose] def EventuallyArcDisjoint {D : FinDigraph V} (P Q : DirPath D) : Prop :=
  EventuallyArcDisjointList P.verts Q.verts

/-- Characterization of `EventuallyArcDisjoint` via `EventuallyArcDisjointList` on vertex lists. -/
theorem eventuallyArcDisjoint_iff_list {D : FinDigraph V} {P Q : DirPath D} :
    EventuallyArcDisjoint P Q ↔ EventuallyArcDisjointList P.verts Q.verts :=
  Iff.rfl

/-- A soft pseudo-embedding `φ` of a downward-closed subforest `F` of `T` into `N`
(Definition 9, `main.tex:656-672`), satisfying (SPE1)–(SPE4). -/
structure IsSoftPseudoEmbedding (N T F : FinDigraph V) (φ : F.arcs → DirPath N) : Prop where
  /-- (SPE1) For `(x, y), (y, z) ∈ A(F)`, last vertex of `φ(x, y)` = first vertex of `φ(y, z)`. -/
  last_eq_first : ∀ (a b : F.arcs), a.1.2 = b.1.1 → (φ a).last = (φ b).first
  /-- (SPE2) For `(x, y), (x', y') ∈ A(F)` with `x ≠ x'`, `φ(x, y)` and `φ(x', y')` are
  arc-disjoint. -/
  arcDisjoint : ∀ (a b : F.arcs), a.1.1 ≠ b.1.1 → ArcDisjoint (φ a) (φ b)
  /-- (SPE3) For `(x, y), (x, y') ∈ A(F)` with `y ≠ y'`, `φ(x, y)` and `φ(x, y')` are
  eventually arc-disjoint. -/
  eventuallyArcDisjoint : ∀ (a b : F.arcs), a.1.1 = b.1.1 → a.1.2 ≠ b.1.2 →
    EventuallyArcDisjoint (φ a) (φ b)
  /-- (SPE4) For `(x, ℓ) ∈ A(F)` with `ℓ ∈ L(T)`, last vertex of `φ(x, ℓ)` is `ℓ`. -/
  leaf_last : ∀ (a : F.arcs), a.1.2 ∈ T.leaves → (φ a).last = a.1.2

/-- The set of leaves of `N` reachable from an arc set `B ⊆ A(N)` in `N`. -/
noncomputable def leavesReachableFrom (N : FinDigraph V) (B : Finset (V × V)) : Finset V := by
  classical
  exact N.leaves.filter fun ℓ => ∃ a ∈ B, N.Reaches a.2 ℓ

/-- Membership characterization for `leavesReachableFrom`. -/
theorem mem_leavesReachableFrom {N : FinDigraph V} {B : Finset (V × V)} {ℓ : V} :
    ℓ ∈ leavesReachableFrom N B ↔ ℓ ∈ N.leaves ∧ ∃ a ∈ B, N.Reaches a.2 ℓ := by
  classical
  simp [leavesReachableFrom]

/-- `[B, S, ψ]` is a signature if `B ⊆ A(N)` and `S` is a top-arc set in `T` for the leaves of `N`
reachable from `B` (Definition 10, `main.tex:757-761`). -/
structure IsSignature (N T : FinDigraph V) (B S : Finset (V × V)) (_ψ : S → B) : Prop where
  /-- `B ⊆ A(N)`. -/
  bag_subset : B ⊆ N.arcs
  /-- `S` is a top-arc set in `T` for the leaves of `N` reachable from `B`. -/
  topArcSet : IsTopArcSetFor T S (leavesReachableFrom N B)

/-- A signature `[B, S, ψ]` is valid if there is a soft pseudo-embedding `φ` of the forest below `S`
into `N` whose first arc on each `a ∈ S` is `ψ(a)` (Definition 10, `main.tex:762-766`). -/
structure IsValidSignature (N T : FinDigraph V) (B S : Finset (V × V)) (ψ : S → B) : Prop where
  /-- `[B, S, ψ]` is a signature. -/
  isSignature : IsSignature N T B S ψ
  /-- There exists a soft pseudo-embedding witnessing `[B, S, ψ]`. -/
  exists_witness : ∃ (φ : (forestBelow T S).arcs → DirPath N),
    IsSoftPseudoEmbedding N T (forestBelow T S) φ ∧
    ∀ (a : S) (ha : a.1 ∈ (forestBelow T S).arcs), (φ ⟨a.1, ha⟩).firstArc = (ψ a).1

end BinNet

end Papers.arxiv_2511_20771
