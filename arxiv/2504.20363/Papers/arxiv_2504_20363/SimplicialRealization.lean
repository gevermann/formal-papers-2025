module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Langmead, "Discrete differential
   geometry in homotopy type theory", arXiv:2504.20363, https://arxiv.org/abs/2504.20363.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
public import PaperLib.Topology.Homotopy.HomotopyLimit
public import PaperLib.Topology.Homotopy.HomotopyPushoutSquare

import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Finite.Prod

/-!
# Simplicial Complexes, Higher Inductive Realizations, Orientations, and Pointed Faces

This module formalizes abstract simplicial complexes (reusing canonical `AbstractSimplicialComplex`,
`AbstractSimplicialComplex.skeleton`, `PreAbstractSimplicialComplex.SimplicialMap`, and
`PreAbstractSimplicialComplex.link`), complete simplices, higher inductive realizations as iterated
homotopy pushouts, cellular towers, orientations of 2-dimensional complexes, complexes without
boundary, and oriented sets of pointed faces, using standard Lean axioms.

## Source correspondence (`arXiv:2504.20363`)
- Section 3.1 (Definitions 3.1–3.3): `SimplexFaces`, `HasDimLe`, `completeSimplex`,
  `simplexBoundary`, `vertexLink` (together with canonical upstream
  `AbstractSimplicialComplex.skeleton` and `PreAbstractSimplicialComplex.SimplicialMap`).
- Section 3.2 (Definitions 3.5–3.11): `DiscreteTag`, `Realization0`, `SimplicialSphere0`,
  `edgeAttach0`, `Realization1`, `dirEdgePath`, `SimplicialSphere1`, `faceAttach1`,
  `Realization2`, `CellularStep`, `CellularTower`, `realization2ToCellularTower`.
- Section 3.4 (Definition 3.19): `FaceTriple`, `CyclicEquiv`, `FaceOrientation`,
  `ComplexOrientation`, `InducedEdgeOrder`.
- Section 6.2 (Definitions 6.3–6.4): `WithoutBoundary`,
  `withoutBoundary_iff_existsUnique_induced`, `PointedOrientedFaces`,
  `WithoutBoundary.dirEdgeEquivFaceEdge`.
-/

namespace Papers.arxiv_2504_20363

public section

universe u v

/-! ### Abstract Simplicial Complexes, Skeleta, Complete Simplices, and Links -/

section SimplicialComplex

variable {ι : Type u} {κ : Type v}

/-- The type of `k`-faces of `K`: faces of cardinality `k + 1`. -/
abbrev SimplexFaces (K : AbstractSimplicialComplex ι) (k : ℕ) : Type u :=
  {σ : Finset ι // σ ∈ K ∧ σ.card = k + 1}

section Faces
variable {K : AbstractSimplicialComplex ι} {k : ℕ}
/-- The underlying finite set of a `k`-face belongs to `K`. -/
theorem SimplexFaces.mem (σ : SimplexFaces K k) : σ.1 ∈ K := σ.2.1
/-- The underlying finite set of a `k`-face has cardinality `k + 1`. -/
theorem SimplexFaces.card (σ : SimplexFaces K k) : σ.1.card = k + 1 := σ.2.2
/-- Every `k`-face is nonempty. -/
theorem SimplexFaces.nonempty (σ : SimplexFaces K k) : σ.1.Nonempty :=
  Finset.card_pos.mp (by omega)
/-- Any two vertices in a 2-face of `K` span an edge face of `K`. -/
theorem SimplexFaces.pair_mem_of_face2 (F : SimplexFaces K 2) {a b : ι}
    (ha : a ∈ F.1) (hb : b ∈ F.1) : ∃ σ ∈ K, ∀ x : ι, x ∈ σ ↔ x = a ∨ x = b := by
  classical
  refine ⟨{a, b}, (K.isRelLowerSet_faces F.2.1).2 ?_ ⟨a, by simp⟩, fun _ ↦ by simp⟩
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption
end Faces

/-- A simplicial complex has dimension at most `n` when every face has cardinality `≤ n + 1`. -/
def HasDimLe (K : AbstractSimplicialComplex ι) (n : ℕ) : Prop := ∀ σ ∈ K, σ.card ≤ n + 1
/-- Definitional characterization of `HasDimLe`. -/
theorem hasDimLe_def (K : AbstractSimplicialComplex ι) (n : ℕ) :
    HasDimLe K n ↔ ∀ σ ∈ K, σ.card ≤ n + 1 := by rfl
/-- Every face of a complex with `HasDimLe K n` has cardinality at most `n + 1`. -/
theorem HasDimLe.card_le {K : AbstractSimplicialComplex ι} {n : ℕ} (h : HasDimLe K n)
    {σ : Finset ι} (hσ : σ ∈ K) : σ.card ≤ n + 1 := h σ hσ
/-- Monotonicity of `HasDimLe` in the dimension bound. -/
theorem HasDimLe.mono {K : AbstractSimplicialComplex ι} {m n : ℕ} (h : HasDimLe K m)
    (hmn : m ≤ n) : HasDimLe K n := fun σ hσ ↦ (h σ hσ).trans (Nat.add_le_add_right hmn 1)

/-- The complete `n`-simplex on `Fin (n + 1)`. -/
def completeSimplex (n : ℕ) : AbstractSimplicialComplex (Fin (n + 1)) := ⊤
/-- Definitional characterization of `completeSimplex`. -/
theorem completeSimplex_def (n : ℕ) :
    completeSimplex n = (⊤ : AbstractSimplicialComplex (Fin (n + 1))) := by rfl
/-- Membership in `completeSimplex n`. -/
@[simp] theorem mem_completeSimplex {n : ℕ} {σ : Finset (Fin (n + 1))} :
    σ ∈ completeSimplex n ↔ σ.Nonempty := TauCeti.AbstractSimplicialComplex.mem_top_iff

/-- The boundary `∂Δ(n)` of the complete `n`-simplex, as its canonical `(n - 1)`-skeleton. -/
def simplexBoundary (n : ℕ) : AbstractSimplicialComplex (Fin (n + 1)) :=
  (completeSimplex n).skeleton (n - 1)
/-- Definitional characterization of `simplexBoundary`. -/
theorem simplexBoundary_def (n : ℕ) :
    simplexBoundary n = (completeSimplex n).skeleton (n - 1) := by rfl
/-- Membership in `simplexBoundary n` for `n ≥ 1`. -/
theorem mem_simplexBoundary {n : ℕ} (hn : 1 ≤ n) {σ : Finset (Fin (n + 1))} :
    σ ∈ simplexBoundary n ↔ σ.Nonempty ∧ σ.card ≤ n := by
  rw [simplexBoundary_def, AbstractSimplicialComplex.mem_skeleton, mem_completeSimplex,
    Nat.sub_add_cancel hn]
/-- Membership in `simplexBoundary (n + 1)`. -/
@[simp] theorem mem_simplexBoundary_succ {n : ℕ} {σ : Finset (Fin (n + 2))} :
    σ ∈ simplexBoundary (n + 1) ↔ σ.Nonempty ∧ σ.card ≤ n + 1 :=
  mem_simplexBoundary (Nat.succ_le_succ (Nat.zero_le n))

/-- The link of a vertex `v` in `K`. -/
def vertexLink [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    PreAbstractSimplicialComplex ι :=
  PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v}
/-- Definitional characterization of `vertexLink`. -/
theorem vertexLink_def [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    vertexLink K v = PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} := by
  rfl
/-- Membership in `vertexLink K v`. -/
@[simp] theorem mem_vertexLink [DecidableEq ι] {K : AbstractSimplicialComplex ι} {v : ι}
    {ρ : Finset ι} : ρ ∈ vertexLink K v ↔ ρ ∈ K ∧ v ∉ ρ ∧ insert v ρ ∈ K := by
  rw [vertexLink_def, PreAbstractSimplicialComplex.mem_link,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    Finset.disjoint_singleton_right]
  have hunion : ρ ∪ {v} = insert v ρ := by ext x; simp
  rw [hunion]

end SimplicialComplex

/-! ### Directed Edges and Discrete Carriers -/

section DirEdgeAndDiscrete

variable {ι : Type u}

/-- A directed edge of `K`: an ordered pair of distinct vertices spanning a 1-face of `K`. -/
@[ext]
structure DirEdge (K : AbstractSimplicialComplex ι) : Type u where
  /-- Source vertex of the directed edge. -/
  src : ι
  /-- Target vertex of the directed edge. -/
  dst : ι
  /-- Source and target vertices are distinct. -/
  ne : src ≠ dst
  /-- The unordered pair `{src, dst}` belongs to `K`. -/
  edge_mem : ∃ σ ∈ K, ∀ x : ι, x ∈ σ ↔ x = src ∨ x = dst

section DirEdgeAPI
variable {K : AbstractSimplicialComplex ι}

/-- Construct a directed edge from an unordered pair face `{u, v} ∈ K`. -/
def DirEdge.ofPair [DecidableEq ι] {u v : ι} (hne : u ≠ v) (hmem : ({u, v} : Finset ι) ∈ K) :
    DirEdge K := ⟨u, v, hne, ⟨{u, v}, hmem, fun _ ↦ by simp⟩⟩
/-- The unordered pair `{e.src, e.dst}` of a directed edge belongs to `K`. -/
theorem DirEdge.pair_mem [DecidableEq ι] (e : DirEdge K) : ({e.src, e.dst} : Finset ι) ∈ K := by
  obtain ⟨σ, hσ, hmem⟩ := e.edge_mem
  have hEq : ({e.src, e.dst} : Finset ι) = σ := by ext x; simp [hmem]
  exact hEq ▸ hσ
/-- Reversal of a directed edge. -/
@[expose] def DirEdge.symm (e : DirEdge K) : DirEdge K :=
  ⟨e.dst, e.src, e.ne.symm,
    let ⟨σ, hσ, hmem⟩ := e.edge_mem; ⟨σ, hσ, fun x ↦ (hmem x).trans or_comm⟩⟩
/-- Source vertex of a reversed directed edge. -/
@[simp] theorem DirEdge.symm_src (e : DirEdge K) : e.symm.src = e.dst := by rfl
/-- Target vertex of a reversed directed edge. -/
@[simp] theorem DirEdge.symm_dst (e : DirEdge K) : e.symm.dst = e.src := by rfl
/-- Reversal of a directed edge is an involution. -/
@[simp] theorem DirEdge.symm_symm (e : DirEdge K) : e.symm.symm = e := by rfl
/-- Reversal of a directed edge has no fixed points. -/
theorem DirEdge.symm_ne (e : DirEdge K) : e.symm ≠ e :=
  fun h ↦ e.ne (congrArg DirEdge.src h).symm
/-- Reversal as an equivalence on directed edges. -/
def DirEdge.symmEquiv (K : AbstractSimplicialComplex ι) : DirEdge K ≃ DirEdge K :=
  ⟨DirEdge.symm, DirEdge.symm, DirEdge.symm_symm, DirEdge.symm_symm⟩
/-- The underlying undirected 1-face of a directed edge. -/
noncomputable def DirEdge.toUndirEdge (e : DirEdge K) : SimplexFaces K 1 := by
  classical exact ⟨{e.src, e.dst}, e.pair_mem, Finset.card_pair e.ne⟩
/-- Membership characterization of `e.toUndirEdge`. -/
@[simp] theorem DirEdge.mem_toUndirEdge (e : DirEdge K) (x : ι) :
    x ∈ e.toUndirEdge.1 ↔ x = e.src ∨ x = e.dst := by
  classical change x ∈ ({e.src, e.dst} : Finset ι) ↔ _; simp
/-- Explicit finite-set value of `e.toUndirEdge` when `[DecidableEq ι]` is available. -/
@[simp] theorem DirEdge.toUndirEdge_val [DecidableEq ι] (e : DirEdge K) :
    e.toUndirEdge.1 = ({e.src, e.dst} : Finset ι) := by ext x; simp
/-- The source vertex belongs to `e.toUndirEdge`. -/
theorem DirEdge.src_mem_toUndirEdge (e : DirEdge K) : e.src ∈ e.toUndirEdge.1 :=
  (e.mem_toUndirEdge e.src).mpr (Or.inl rfl)
/-- The target vertex belongs to `e.toUndirEdge`. -/
theorem DirEdge.dst_mem_toUndirEdge (e : DirEdge K) : e.dst ∈ e.toUndirEdge.1 :=
  (e.mem_toUndirEdge e.dst).mpr (Or.inr rfl)
/-- Reversing a directed edge preserves its underlying undirected 1-face. -/
@[simp] theorem DirEdge.toUndirEdge_symm (e : DirEdge K) : e.symm.toUndirEdge = e.toUndirEdge := by
  apply Subtype.ext; ext x; simp [or_comm]
/-- Two directed edges with the same underlying undirected 1-face are equal or reversals. -/
theorem DirEdge.eq_or_eq_symm_of_toUndirEdge_eq {e₁ e₂ : DirEdge K}
    (h : e₁.toUndirEdge = e₂.toUndirEdge) : e₁ = e₂ ∨ e₁ = e₂.symm := by
  have hs := (e₂.mem_toUndirEdge e₁.src).mp (h ▸ e₁.src_mem_toUndirEdge)
  have hd := (e₂.mem_toUndirEdge e₁.dst).mp (h ▸ e₁.dst_mem_toUndirEdge)
  rcases hs with hs | hs <;> rcases hd with hd | hd
  · exact absurd (hs.trans hd.symm) e₁.ne
  · exact Or.inl (DirEdge.ext hs hd)
  · exact Or.inr (DirEdge.ext hs hd)
  · exact absurd (hs.trans hd.symm) e₁.ne

instance [Finite ι] : Finite (DirEdge K) :=
  Finite.of_injective (fun e : DirEdge K ↦ (e.src, e.dst)) fun _ _ h ↦
    DirEdge.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
instance [DecidableEq ι] : DecidableEq (DirEdge K) := fun e₁ e₂ ↦
  decidable_of_iff (e₁.src = e₂.src ∧ e₁.dst = e₂.dst)
    ⟨fun ⟨h₁, h₂⟩ ↦ DirEdge.ext h₁ h₂, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

end DirEdgeAPI

/-- Wrapper equipping any type `α` with the discrete topology without orphan instances. -/
@[ext]
structure DiscreteTag (α : Type u) : Type u where
  /-- The underlying value in `α`. -/
  of : α

instance {α : Type u} : TopologicalSpace (DiscreteTag α) := ⊥
instance {α : Type u} : DiscreteTopology (DiscreteTag α) := ⟨rfl⟩
instance {α : Type u} [DecidableEq α] : DecidableEq (DiscreteTag α) := fun x y ↦
  decidable_of_iff (x.of = y.of) ⟨DiscreteTag.ext, fun h ↦ h ▸ rfl⟩
instance {α : Type u} [Finite α] : Finite (DiscreteTag α) :=
  Finite.of_equiv α ⟨DiscreteTag.mk, DiscreteTag.of, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical equivalence between `DiscreteTag α` and `α`. -/
def DiscreteTag.equiv (α : Type u) : DiscreteTag α ≃ α :=
  ⟨DiscreteTag.of, DiscreteTag.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Any function out of `DiscreteTag α` is continuous. -/
def DiscreteTag.continuousMap {α : Type u} {X : Type v} [TopologicalSpace X] (f : α → X) :
    C(DiscreteTag α, X) := ⟨fun x ↦ f x.of, continuous_of_discreteTopology⟩
/-- Evaluation of `DiscreteTag.continuousMap`. -/
@[simp] theorem DiscreteTag.continuousMap_apply {α : Type u} {X : Type v} [TopologicalSpace X]
    (f : α → X) (a : α) : DiscreteTag.continuousMap f ⟨a⟩ = f a := by rfl

private theorem continuous_prod_of_discrete_left {D : Type u} {Y : Type v} {Z : Type*}
    [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace Y] [TopologicalSpace Z]
    {g : D × Y → Z} (hg : ∀ d : D, Continuous (fun y ↦ g (d, y))) : Continuous g := by
  rw [continuous_def]
  intro U hU
  have hpre : g ⁻¹' U = ⋃ d : D, ({d} : Set D) ×ˢ ((fun y ↦ g (d, y)) ⁻¹' U) := by
    ext ⟨d, y⟩; simp
  rw [hpre]
  exact isOpen_iUnion fun d ↦ (isOpen_discrete _).prod ((hg d).isOpen_preimage U hU)

end DirEdgeAndDiscrete

/-! ### Higher Inductive Realizations -/

section Realizations

variable {ι : Type u} {κ : Type v}

/-- The 0-dimensional realization of `K` as the discrete space of vertices. -/
abbrev Realization0 (_K : AbstractSimplicialComplex ι) : Type u := DiscreteTag ι
/-- The simplicial 0-sphere `∂ΔΔ(1)` as the discrete two-point space. -/
abbrev SimplicialSphere0 : Type := DiscreteTag (Fin 2)

private theorem exists_endpoints_of_face1 {K : AbstractSimplicialComplex ι}
    (e : SimplexFaces K 1) :
    ∃ p : ι × ι, p.1 ≠ p.2 ∧ ∀ x : ι, x ∈ e.1 ↔ x = p.1 ∨ x = p.2 := by
  classical
  have hcard : e.1.card = 2 := e.2.2; rw [Finset.card_eq_two] at hcard
  obtain ⟨a, b, hab, heq⟩ := hcard
  exact ⟨(a, b), hab, fun x ↦ by simp [heq]⟩

/-- Canonical choice of the two distinct endpoints of a 1-face `e`. -/
noncomputable def edgeEndpoint {K : AbstractSimplicialComplex ι} (e : SimplexFaces K 1) :
    Fin 2 → ι :=
  Fin.cases (Classical.choose (exists_endpoints_of_face1 e)).1
    (fun _ ↦ (Classical.choose (exists_endpoints_of_face1 e)).2)
/-- The two canonical endpoints of a 1-face are distinct. -/
theorem edgeEndpoint_ne {K : AbstractSimplicialComplex ι} (e : SimplexFaces K 1) :
    edgeEndpoint e 0 ≠ edgeEndpoint e 1 := (Classical.choose_spec (exists_endpoints_of_face1 e)).1
/-- The endpoint map `edgeEndpoint e : Fin 2 → ι` is injective. -/
theorem edgeEndpoint_injective {K : AbstractSimplicialComplex ι} (e : SimplexFaces K 1) :
    Function.Injective (edgeEndpoint e) := by
  intro i j hij; fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij (edgeEndpoint_ne e)
  · exact absurd hij.symm (edgeEndpoint_ne e)
  · rfl
/-- Membership in a 1-face characterized by its two canonical endpoints. -/
theorem mem_face1_iff_edgeEndpoint {K : AbstractSimplicialComplex ι} (e : SimplexFaces K 1)
    (x : ι) : x ∈ e.1 ↔ x = edgeEndpoint e 0 ∨ x = edgeEndpoint e 1 :=
  (Classical.choose_spec (exists_endpoints_of_face1 e)).2 x
/-- Each canonical endpoint of a 1-face belongs to that 1-face. -/
theorem edgeEndpoint_mem {K : AbstractSimplicialComplex ι} (e : SimplexFaces K 1) (i : Fin 2) :
    edgeEndpoint e i ∈ e.1 := by
  fin_cases i
  · exact (mem_face1_iff_edgeEndpoint e _).mpr (Or.inl rfl)
  · exact (mem_face1_iff_edgeEndpoint e _).mpr (Or.inr rfl)
/-- Every vertex of a 1-face is one of its two canonical endpoints. -/
theorem exists_edgeEndpoint_eq {K : AbstractSimplicialComplex ι} (e : SimplexFaces K 1) {v : ι}
    (hv : v ∈ e.1) : ∃ i : Fin 2, edgeEndpoint e i = v := by
  rcases (mem_face1_iff_edgeEndpoint e v).mp hv with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- The canonical 0-dimensional attaching map sending each 1-face and boundary point to its
endpoint vertex in `Realization0 K`. -/
noncomputable def edgeAttach0 (K : AbstractSimplicialComplex ι) :
    C(DiscreteTag (SimplexFaces K 1) × SimplicialSphere0, Realization0 K) :=
  ⟨fun p ↦ ⟨edgeEndpoint p.1.of p.2.of⟩, continuous_of_discreteTopology⟩
/-- Evaluation of `edgeAttach0`. -/
@[simp] theorem edgeAttach0_apply (K : AbstractSimplicialComplex ι) (e : SimplexFaces K 1)
    (i : Fin 2) : edgeAttach0 K (⟨e⟩, ⟨i⟩) = ⟨edgeEndpoint e i⟩ := by rfl
/-- The two attached endpoints of each 1-face under `edgeAttach0` are distinct. -/
theorem edgeAttach0_ne (K : AbstractSimplicialComplex ι) (e : SimplexFaces K 1) :
    edgeAttach0 K (⟨e⟩, ⟨0⟩) ≠ edgeAttach0 K (⟨e⟩, ⟨1⟩) :=
  fun h ↦ edgeEndpoint_ne e (congrArg DiscreteTag.of h)
/-- The two attached endpoints of `e` recover the 1-face `e.1`. -/
theorem edgeAttach0_pair_eq [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (e : SimplexFaces K 1) :
    ({(edgeAttach0 K (⟨e⟩, ⟨0⟩)).of, (edgeAttach0 K (⟨e⟩, ⟨1⟩)).of} : Finset ι) = e.1 := by
  ext x; simp [mem_face1_iff_edgeEndpoint]

/-- The 1-dimensional higher inductive realization of `K`, formed as the homotopy pushout of
`edgeAttach0 K` and `ContinuousMap.fst`. -/
noncomputable abbrev Realization1 (K : AbstractSimplicialComplex ι) : Type u :=
  HomotopyPushout (edgeAttach0 K)
    (ContinuousMap.fst :
      C(DiscreteTag (SimplexFaces K 1) × SimplicialSphere0, DiscreteTag (SimplexFaces K 1)))

/-- Inclusion of a vertex `v` into `Realization1 K`. -/
noncomputable def realization1Vertex (K : AbstractSimplicialComplex ι) (v : ι) :
    Realization1 K := HomotopyPushout.inl _ _ ⟨v⟩
/-- Inclusion of the hub point of a 1-face `e` into `Realization1 K`. -/
noncomputable def realization1Hub (K : AbstractSimplicialComplex ι) (e : SimplexFaces K 1) :
    Realization1 K := HomotopyPushout.inr _ _ ⟨e⟩
/-- Definitional characterization of `realization1Vertex`. -/
theorem realization1Vertex_def (K : AbstractSimplicialComplex ι) (v : ι) :
    realization1Vertex K v = HomotopyPushout.inl _ _ ⟨v⟩ := by rfl
/-- Definitional characterization of `realization1Hub`. -/
theorem realization1Hub_def (K : AbstractSimplicialComplex ι) (e : SimplexFaces K 1) :
    realization1Hub K e = HomotopyPushout.inr _ _ ⟨e⟩ := by rfl
/-- The spoke path in `Realization1 K` from `edgeEndpoint e i` to the hub of `e`. -/
noncomputable def realization1Spoke (K : AbstractSimplicialComplex ι) (e : SimplexFaces K 1)
    (i : Fin 2) : Path (realization1Vertex K (edgeEndpoint e i)) (realization1Hub K e) :=
  HomotopyPushout.glue (edgeAttach0 K) ContinuousMap.fst (⟨e⟩, ⟨i⟩)
/-- The spoke path in `Realization1 K` from any vertex `v ∈ e.1` to the hub of `e`. -/
noncomputable def realization1VertexSpoke (K : AbstractSimplicialComplex ι)
    (e : SimplexFaces K 1) {v : ι} (hv : v ∈ e.1) :
    Path (realization1Vertex K v) (realization1Hub K e) :=
  (realization1Spoke K e (Classical.choose (exists_edgeEndpoint_eq e hv))).cast
    (congrArg (realization1Vertex K) (Classical.choose_spec (exists_edgeEndpoint_eq e hv)).symm)
    rfl
/-- For a canonical endpoint `edgeEndpoint e i`, `realization1VertexSpoke` agrees with
`realization1Spoke`. -/
theorem realization1VertexSpoke_eq_spoke (K : AbstractSimplicialComplex ι)
    (e : SimplexFaces K 1) (i : Fin 2) :
    realization1VertexSpoke K e (edgeEndpoint_mem e i) = realization1Spoke K e i := by
  have hcast : ∀ (j : Fin 2) (h : edgeEndpoint e j = edgeEndpoint e i),
      (realization1Spoke K e j).cast (congrArg (realization1Vertex K) h.symm) rfl =
        realization1Spoke K e i := fun j h ↦ by cases edgeEndpoint_injective e h; rfl
  exact hcast _ (Classical.choose_spec (exists_edgeEndpoint_eq e (edgeEndpoint_mem e i)))

/-- The path in `Realization1 K` traversing a directed edge `e` via its hub. -/
noncomputable def dirEdgePath (K : AbstractSimplicialComplex ι) (e : DirEdge K) :
    Path (realization1Vertex K e.src) (realization1Vertex K e.dst) :=
  (realization1VertexSpoke K e.toUndirEdge e.src_mem_toUndirEdge).trans
    (realization1VertexSpoke K e.toUndirEdge e.dst_mem_toUndirEdge).symm
/-- Reversing a directed edge reverses its path in `Realization1 K`. -/
theorem dirEdgePath_symm (K : AbstractSimplicialComplex ι) (e : DirEdge K) :
    dirEdgePath K e.symm = (dirEdgePath K e).symm := by
  have hsym : ∀ (u₁ u₂ : SimplexFaces K 1) (_ : u₁ = u₂)
      (h1 : e.dst ∈ u₁.1) (h2 : e.src ∈ u₁.1) (h1' : e.dst ∈ u₂.1) (h2' : e.src ∈ u₂.1),
      (realization1VertexSpoke K u₁ h1).trans (realization1VertexSpoke K u₁ h2).symm =
        ((realization1VertexSpoke K u₂ h2').trans
          (realization1VertexSpoke K u₂ h1').symm).symm := by
    rintro u _ rfl _ _ _ _; rw [Path.trans_symm, Path.symm_symm]
  exact hsym e.symm.toUndirEdge e.toUndirEdge e.toUndirEdge_symm
    e.symm.src_mem_toUndirEdge e.symm.dst_mem_toUndirEdge
    e.dst_mem_toUndirEdge e.src_mem_toUndirEdge

/-- Continuous map on 1-realizations induced by an injective vertex embedding sending every
1-face of `K` into `L`. -/
noncomputable def realization1Map (K : AbstractSimplicialComplex ι)
    (L : AbstractSimplicialComplex κ) (f : ι ↪ κ)
    (hf : ∀ e : SimplexFaces K 1, ∃ e' : SimplexFaces L 1,
      ∀ y : κ, y ∈ e'.1 ↔ ∃ x ∈ e.1, f x = y) : C(Realization1 K, Realization1 L) :=
  let mapEdge : SimplexFaces K 1 → SimplexFaces L 1 := fun e ↦ Classical.choose (hf e)
  let hmapEdge : ∀ (e : SimplexFaces K 1) (y : κ),
      y ∈ (mapEdge e).1 ↔ ∃ x ∈ e.1, f x = y := fun e ↦ Classical.choose_spec (hf e)
  let u : C(Realization0 K, Realization1 L) :=
    DiscreteTag.continuousMap (fun v ↦ realization1Vertex L (f v))
  let v : C(DiscreteTag (SimplexFaces K 1), Realization1 L) :=
    DiscreteTag.continuousMap (fun e ↦ realization1Hub L (mapEdge e))
  let H : (u.comp (edgeAttach0 K)).Homotopy (v.comp ContinuousMap.fst) :=
    { toFun := fun p ↦
        realization1VertexSpoke L (mapEdge p.2.1.of)
          ((hmapEdge p.2.1.of (f (edgeEndpoint p.2.1.of p.2.2.of))).mpr
            ⟨edgeEndpoint p.2.1.of p.2.2.of, edgeEndpoint_mem p.2.1.of p.2.2.of, rfl⟩) p.1
      continuous_toFun := by
        have hswap : Continuous
            (fun q : (DiscreteTag (SimplexFaces K 1) × SimplicialSphere0) × unitInterval ↦
            realization1VertexSpoke L (mapEdge q.1.1.of)
              ((hmapEdge q.1.1.of (f (edgeEndpoint q.1.1.of q.1.2.of))).mpr
                ⟨edgeEndpoint q.1.1.of q.1.2.of, edgeEndpoint_mem q.1.1.of q.1.2.of, rfl⟩) q.2) :=
          continuous_prod_of_discrete_left fun q ↦
            (realization1VertexSpoke L (mapEdge q.1.of)
              ((hmapEdge q.1.of (f (edgeEndpoint q.1.of q.2.of))).mpr
                ⟨edgeEndpoint q.1.of q.2.of, edgeEndpoint_mem q.1.of q.2.of, rfl⟩)).continuous
        exact hswap.comp continuous_swap
      map_zero_left := fun _ ↦ Path.source _
      map_one_left := fun _ ↦ Path.target _ }
  HomotopyPushout.desc u v H

/-- Action of `realization1Map` on vertices. -/
@[simp] theorem realization1Map_vertex (K : AbstractSimplicialComplex ι)
    (L : AbstractSimplicialComplex κ) (f : ι ↪ κ)
    (hf : ∀ e : SimplexFaces K 1, ∃ e' : SimplexFaces L 1,
      ∀ y : κ, y ∈ e'.1 ↔ ∃ x ∈ e.1, f x = y) (v : ι) :
    realization1Map K L f hf (realization1Vertex K v) = realization1Vertex L (f v) := by rfl
/-- Action of `realization1Map` on 1-face hubs. -/
theorem realization1Map_hub (K : AbstractSimplicialComplex ι) (L : AbstractSimplicialComplex κ)
    (f : ι ↪ κ) (hf : ∀ e : SimplexFaces K 1, ∃ e' : SimplexFaces L 1,
      ∀ y : κ, y ∈ e'.1 ↔ ∃ x ∈ e.1, f x = y) (e : SimplexFaces K 1) (e' : SimplexFaces L 1)
    (he' : ∀ y : κ, y ∈ e'.1 ↔ ∃ x ∈ e.1, f x = y) :
    realization1Map K L f hf (realization1Hub K e) = realization1Hub L e' := by
  have heq : Classical.choose (hf e) = e' :=
    Subtype.ext (Finset.ext fun y ↦ (Classical.choose_spec (hf e) y).trans (he' y).symm)
  change realization1Hub L (Classical.choose (hf e)) = realization1Hub L e'
  rw [heq]

/-- The simplicial 1-sphere `∂ΔΔ(2)` as the 1-realization of `simplexBoundary 2`. -/
noncomputable abbrev SimplicialSphere1 : Type := Realization1 (simplexBoundary 2)

private theorem exists_vertices_of_face2 {K : AbstractSimplicialComplex ι} (F : SimplexFaces K 2) :
    ∃ v : Fin 3 → ι, Function.Injective v ∧ ∀ x : ι, x ∈ F.1 ↔ ∃ i : Fin 3, v i = x := by
  classical
  have hcard : F.1.card = 3 := F.2.2; rw [Finset.card_eq_three] at hcard
  obtain ⟨a, b, c, hab, hac, hbc, hF⟩ := hcard
  refine ⟨![a, b, c], fun i j hij ↦ ?_, fun x ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij.symm hab
    · rfl
    · exact absurd hij hbc
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
    · rfl
  · rw [hF]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- Canonical vertex embedding `Fin 3 ↪ ι` enumerating the three vertices of a 2-face `F`. -/
noncomputable def faceVertex {K : AbstractSimplicialComplex ι} (F : SimplexFaces K 2) :
    Fin 3 ↪ ι :=
  ⟨Classical.choose (exists_vertices_of_face2 F),
    (Classical.choose_spec (exists_vertices_of_face2 F)).1⟩
/-- Membership in a 2-face characterized by its canonical vertex embedding `faceVertex F`. -/
theorem mem_face2_iff_faceVertex {K : AbstractSimplicialComplex ι} (F : SimplexFaces K 2)
    (x : ι) : x ∈ F.1 ↔ ∃ i : Fin 3, faceVertex F i = x :=
  (Classical.choose_spec (exists_vertices_of_face2 F)).2 x
/-- Each vertex in the image of `faceVertex F` belongs to `F`. -/
theorem faceVertex_mem {K : AbstractSimplicialComplex ι} (F : SimplexFaces K 2) (i : Fin 3) :
    faceVertex F i ∈ F.1 := (mem_face2_iff_faceVertex F _).mpr ⟨i, rfl⟩
/-- The image of a boundary 1-face of `∂Δ(2)` under `faceVertex F` is a 1-face of `K`. -/
noncomputable def faceEdgeMap {K : AbstractSimplicialComplex ι} (F : SimplexFaces K 2)
    (e : SimplexFaces (simplexBoundary 2) 1) : SimplexFaces K 1 := by
  classical
  refine ⟨e.1.image (faceVertex F), ?_, ?_⟩
  · refine (K.isRelLowerSet_faces F.2.1).2 ?_ (e.nonempty.image _)
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact faceVertex_mem F i
  · rw [Finset.card_image_of_injective _ (faceVertex F).injective]; exact e.2.2
/-- Membership characterization of `faceEdgeMap F e`. -/
theorem mem_faceEdgeMap {K : AbstractSimplicialComplex ι} (F : SimplexFaces K 2)
    (e : SimplexFaces (simplexBoundary 2) 1) (y : ι) :
    y ∈ (faceEdgeMap F e).1 ↔ ∃ i ∈ e.1, faceVertex F i = y := by
  classical change y ∈ e.1.image (faceVertex F) ↔ _; simp

/-- Continuous map attaching `SimplicialSphere1` along the boundary of a 2-face `F`. -/
noncomputable def faceBoundaryMap (K : AbstractSimplicialComplex ι) (F : SimplexFaces K 2) :
    C(SimplicialSphere1, Realization1 K) :=
  realization1Map (simplexBoundary 2) K (faceVertex F)
    (fun e ↦ ⟨faceEdgeMap F e, mem_faceEdgeMap F e⟩)
/-- The canonical 1-dimensional attaching map from `M_2 × ∂ΔΔ(2)` to `Realization1 K`. -/
noncomputable def faceAttach1 (K : AbstractSimplicialComplex ι) :
    C(DiscreteTag (SimplexFaces K 2) × SimplicialSphere1, Realization1 K) :=
  ⟨fun p ↦ faceBoundaryMap K p.1.of p.2,
    continuous_prod_of_discrete_left fun d ↦ (faceBoundaryMap K d.of).continuous⟩
/-- Evaluation of `faceAttach1` on a vertex of `SimplicialSphere1`. -/
@[simp] theorem faceAttach1_vertex (K : AbstractSimplicialComplex ι) (F : SimplexFaces K 2)
    (j : Fin 3) :
    faceAttach1 K (⟨F⟩, realization1Vertex (simplexBoundary 2) j) =
      realization1Vertex K (faceVertex F j) := by rfl
/-- Evaluation of `faceAttach1` on an edge hub of `SimplicialSphere1`. -/
@[simp] theorem faceAttach1_hub (K : AbstractSimplicialComplex ι) (F : SimplexFaces K 2)
    (e : SimplexFaces (simplexBoundary 2) 1) :
    faceAttach1 K (⟨F⟩, realization1Hub (simplexBoundary 2) e) =
      realization1Hub K (faceEdgeMap F e) :=
  realization1Map_hub (simplexBoundary 2) K (faceVertex F)
    (fun e' ↦ ⟨faceEdgeMap F e', mem_faceEdgeMap F e'⟩) e (faceEdgeMap F e) (mem_faceEdgeMap F e)
/-- Pointwise evaluation of `faceAttach1` in terms of `faceBoundaryMap`. -/
theorem faceAttach1_apply (K : AbstractSimplicialComplex ι) (F : SimplexFaces K 2)
    (p : SimplicialSphere1) :
    faceAttach1 K (⟨F⟩, p) = faceBoundaryMap K F p := by rfl
/-- Evaluation of `faceBoundaryMap` on a vertex of `SimplicialSphere1`. -/
@[simp] theorem faceBoundaryMap_vertex (K : AbstractSimplicialComplex ι) (F : SimplexFaces K 2)
    (j : Fin 3) :
    faceBoundaryMap K F (realization1Vertex (simplexBoundary 2) j) =
      realization1Vertex K (faceVertex F j) := by rfl
/-- Evaluation of `faceBoundaryMap` on an edge hub of `SimplicialSphere1`. -/
@[simp] theorem faceBoundaryMap_hub (K : AbstractSimplicialComplex ι) (F : SimplexFaces K 2)
    (e : SimplexFaces (simplexBoundary 2) 1) :
    faceBoundaryMap K F (realization1Hub (simplexBoundary 2) e) =
      realization1Hub K (faceEdgeMap F e) :=
  faceAttach1_hub K F e
/-- Action of `faceBoundaryMap` along each cylinder spoke of `SimplicialSphere1`. -/
theorem faceBoundaryMap_mkCyl (K : AbstractSimplicialComplex ι) (F : SimplexFaces K 2)
    (e : SimplexFaces (simplexBoundary 2) 1) (i : Fin 2) :
    ∃ k : Fin 2, edgeEndpoint (faceEdgeMap F e) k = faceVertex F (edgeEndpoint e i) ∧
      ∀ t : unitInterval,
        faceBoundaryMap K F
          (HomotopyPushout.mkCyl (edgeAttach0 (simplexBoundary 2)) ContinuousMap.fst
            (t, (⟨e⟩, ⟨i⟩))) =
        HomotopyPushout.mkCyl (edgeAttach0 K) ContinuousMap.fst
          (t, (⟨faceEdgeMap F e⟩, ⟨k⟩)) := by
  let hf : ∀ e' : SimplexFaces (simplexBoundary 2) 1, ∃ e'' : SimplexFaces K 1,
      ∀ y : ι, y ∈ e''.1 ↔ ∃ x ∈ e'.1, faceVertex F x = y :=
    fun e' ↦ ⟨faceEdgeMap F e', mem_faceEdgeMap F e'⟩
  have hmap : Classical.choose (hf e) = faceEdgeMap F e :=
    Subtype.ext (Finset.ext fun y ↦
      (Classical.choose_spec (hf e) y).trans (mem_faceEdgeMap F e y).symm)
  have hmem : faceVertex F (edgeEndpoint e i) ∈ (Classical.choose (hf e)).1 :=
    (Classical.choose_spec (hf e) _).mpr ⟨edgeEndpoint e i, edgeEndpoint_mem e i, rfl⟩
  let k₀ : Fin 2 := Classical.choose (exists_edgeEndpoint_eq (Classical.choose (hf e)) hmem)
  have hk₀ : edgeEndpoint (Classical.choose (hf e)) k₀ = faceVertex F (edgeEndpoint e i) :=
    Classical.choose_spec (exists_edgeEndpoint_eq (Classical.choose (hf e)) hmem)
  refine ⟨k₀, hmap ▸ hk₀, fun t ↦ ?_⟩
  change HomotopyPushout.desc _ _ _
    (HomotopyPushout.mkCyl (edgeAttach0 (simplexBoundary 2)) ContinuousMap.fst
      (t, (⟨e⟩, ⟨i⟩))) = _
  rw [HomotopyPushout.desc_mkCyl]
  change realization1Spoke K (Classical.choose (hf e)) k₀ t = _
  rw [hmap]
  exact HomotopyPushout.glue_apply (edgeAttach0 K) ContinuousMap.fst (⟨faceEdgeMap F e⟩, ⟨k₀⟩) t
/-- Commutativity of `faceAttach1` with the simplicial attaching map on 0-faces and 1-faces of
`∂Δ(2)`. -/
theorem faceAttach1_comm_simplex (K : AbstractSimplicialComplex ι) (F : SimplexFaces K 2)
    (σ : Fin 3 ⊕ SimplexFaces (simplexBoundary 2) 1) :
    faceAttach1 K (⟨F⟩, Sum.elim (realization1Vertex (simplexBoundary 2))
        (realization1Hub (simplexBoundary 2)) σ) =
      Sum.elim (realization1Vertex K) (realization1Hub K)
        (Sum.map (faceVertex F) (faceEdgeMap F) σ) := by
  cases σ with
  | inl j => exact faceAttach1_vertex K F j
  | inr e => exact faceAttach1_hub K F e

/-- The 2-dimensional higher inductive realization of `K`, formed as the homotopy pushout of
`faceAttach1 K` and `ContinuousMap.fst`. -/
noncomputable abbrev Realization2 (K : AbstractSimplicialComplex ι) : Type u :=
  HomotopyPushout (faceAttach1 K)
    (ContinuousMap.fst :
      C(DiscreteTag (SimplexFaces K 2) × SimplicialSphere1, DiscreteTag (SimplexFaces K 2)))
/-- Canonical inclusion of `Realization1 K` into `Realization2 K`. -/
noncomputable def realization2Incl (K : AbstractSimplicialComplex ι) :
    C(Realization1 K, Realization2 K) := HomotopyPushout.inl _ _
/-- Inclusion of the hub point of a 2-face `F` into `Realization2 K`. -/
noncomputable def realization2Hub (K : AbstractSimplicialComplex ι) (F : SimplexFaces K 2) :
    Realization2 K := HomotopyPushout.inr _ _ ⟨F⟩
/-- Inclusion of a vertex `v` into `Realization2 K`. -/
noncomputable def realization2Vertex (K : AbstractSimplicialComplex ι) (v : ι) : Realization2 K :=
  realization2Incl K (realization1Vertex K v)

/-- Compactness of `Realization1 K` for a finite vertex set. -/
theorem realization1_compactSpace [Finite ι] (K : AbstractSimplicialComplex ι) :
    CompactSpace (Realization1 K) := HomotopyPushout.compactSpace (edgeAttach0 K) ContinuousMap.fst
/-- Compactness of `SimplicialSphere1`. -/
theorem simplicialSphere1_compactSpace : CompactSpace SimplicialSphere1 :=
  realization1_compactSpace (simplexBoundary 2)
/-- Compactness of `Realization2 K` for a finite vertex set. -/
theorem realization2_compactSpace [Finite ι] (K : AbstractSimplicialComplex ι) :
    CompactSpace (Realization2 K) := by
  have : CompactSpace (Realization1 K) := realization1_compactSpace K
  have : CompactSpace SimplicialSphere1 := simplicialSphere1_compactSpace
  exact HomotopyPushout.compactSpace (faceAttach1 K) ContinuousMap.fst

end Realizations

/-! ### Cellular Steps and Higher Realization Towers -/

section CellularTowers

/-- A single cellular attachment step adjoining a discrete set of cells indexed by `Cells` with
boundary `Bdry` to a space `X` via a homotopy pushout. -/
structure CellularStep (X : Type u) [TopologicalSpace X] : Type (max (u + 1) (v + 1)) where
  /-- Index space of cells attached at this stage. -/
  Cells : Type u
  /-- Topology on the cell index space. -/
  [instTopCells : TopologicalSpace Cells]
  /-- Discreteness of the cell index space. -/
  [instDiscCells : DiscreteTopology Cells]
  /-- Boundary space of each attached cell. -/
  Bdry : Type v
  /-- Topology on the cell boundary space. -/
  [instTopBdry : TopologicalSpace Bdry]
  /-- Attaching map from cell boundaries into `X`. -/
  attach : C(Cells × Bdry, X)

attribute [scoped instance] CellularStep.instTopCells CellularStep.instDiscCells
attribute [scoped instance] CellularStep.instTopBdry

/-- The space obtained after performing a cellular attachment step. -/
abbrev CellularStep.next {X : Type u} [TopologicalSpace X] (s : CellularStep.{u, v} X) :
    Type (max u v) :=
  HomotopyPushout s.attach (ContinuousMap.fst : C(s.Cells × s.Bdry, s.Cells))
/-- The canonical inclusion from `X` into `s.next`. -/
noncomputable def CellularStep.incl {X : Type u} [TopologicalSpace X]
    (s : CellularStep.{u, v} X) : C(X, s.next) := HomotopyPushout.inl s.attach ContinuousMap.fst
/-- The canonical hub inclusion from `s.Cells` into `s.next`. -/
noncomputable def CellularStep.hub {X : Type u} [TopologicalSpace X]
    (s : CellularStep.{u, v} X) : C(s.Cells, s.next) :=
  HomotopyPushout.inr s.attach ContinuousMap.fst
/-- The canonical commuting homotopy witnessing the pushout square of a `CellularStep`. -/
noncomputable def CellularStep.commHomotopy {X : Type u} [TopologicalSpace X]
    (s : CellularStep.{u, v} X) :
    (s.incl.comp s.attach).Homotopy (s.hub.comp ContinuousMap.fst) :=
  HomotopyPushout.commHomotopy s.attach ContinuousMap.fst

/-- An `n`-step cellular tower of `n + 1` spaces connected by cellular attachment steps. -/
structure CellularTower (n : ℕ) : Type (u + 1) where
  /-- The `i`-th skeleton space in the tower. -/
  space : Fin (n + 1) → Type u
  /-- Topology on each skeleton space. -/
  [instTop : ∀ i : Fin (n + 1), TopologicalSpace (space i)]
  /-- The cellular step attaching `(i + 1)`-cells to `space i`. -/
  step : ∀ i : Fin n, CellularStep.{u, 0} (space i.castSucc)
  /-- Homeomorphism identifying the pushout of `step i` with `space (i + 1)`. -/
  stepHomeo : ∀ i : Fin n, (step i).next ≃ₜ space i.succ
  /-- The inclusion map from `space i` into `space (i + 1)`. -/
  incl : ∀ i : Fin n, C(space i.castSucc, space i.succ)
  /-- Compatibility of `incl i` with the pushout left inclusion. -/
  incl_eq : ∀ i : Fin n, incl i = (stepHomeo i : C((step i).next, space i.succ)).comp (step i).incl

attribute [scoped instance] CellularTower.instTop

private noncomputable abbrev realization2Space {ι : Type u} (K : AbstractSimplicialComplex ι) :
    Fin 3 → Type u
  | ⟨0, _⟩ => Realization0 K
  | ⟨1, _⟩ => Realization1 K
  | ⟨2, _⟩ => Realization2 K

private noncomputable abbrev realization2Top {ι : Type u} (K : AbstractSimplicialComplex ι) :
    ∀ i : Fin 3, TopologicalSpace (realization2Space K i)
  | ⟨0, _⟩ => inferInstanceAs (TopologicalSpace (Realization0 K))
  | ⟨1, _⟩ => inferInstanceAs (TopologicalSpace (Realization1 K))
  | ⟨2, _⟩ => inferInstanceAs (TopologicalSpace (Realization2 K))

/-- The 2-step cellular tower `Realization0 K → Realization1 K → Realization2 K` of `K`. -/
noncomputable def realization2ToCellularTower {ι : Type u}
    (K : AbstractSimplicialComplex ι) : CellularTower.{u} 2 where
  space := realization2Space K
  instTop := realization2Top K
  step
    | ⟨0, _⟩ => @CellularStep.mk (Realization0 K) _
        (DiscreteTag (SimplexFaces K 1)) _ _ SimplicialSphere0 _ (edgeAttach0 K)
    | ⟨1, _⟩ => @CellularStep.mk (Realization1 K) _
        (DiscreteTag (SimplexFaces K 2)) _ _ SimplicialSphere1 _ (faceAttach1 K)
  stepHomeo
    | ⟨0, _⟩ => Homeomorph.refl (Realization1 K)
    | ⟨1, _⟩ => Homeomorph.refl (Realization2 K)
  incl
    | ⟨0, _⟩ => HomotopyPushout.inl (edgeAttach0 K) ContinuousMap.fst
    | ⟨1, _⟩ => realization2Incl K
  incl_eq
    | ⟨0, _⟩ => by rfl
    | ⟨1, _⟩ => by rfl

/-- Stage 0 of `realization2ToCellularTower K` is `Realization0 K`. -/
@[simp] theorem realization2ToCellularTower_space_zero {ι : Type u}
    (K : AbstractSimplicialComplex ι) :
    (realization2ToCellularTower K).space 0 = Realization0 K := by rfl
/-- Stage 1 of `realization2ToCellularTower K` is `Realization1 K`. -/
@[simp] theorem realization2ToCellularTower_space_one {ι : Type u}
    (K : AbstractSimplicialComplex ι) :
    (realization2ToCellularTower K).space 1 = Realization1 K := by rfl
/-- Stage 2 of `realization2ToCellularTower K` is `Realization2 K`. -/
@[simp] theorem realization2ToCellularTower_space_two {ι : Type u}
    (K : AbstractSimplicialComplex ι) :
    (realization2ToCellularTower K).space 2 = Realization2 K := by rfl
/-- Step 0 of `realization2ToCellularTower K` attaches the 1-faces of `K`. -/
@[simp] theorem realization2ToCellularTower_step_zero_cells {ι : Type u}
    (K : AbstractSimplicialComplex ι) :
    ((realization2ToCellularTower K).step 0).Cells = DiscreteTag (SimplexFaces K 1) := by rfl
/-- Step 1 of `realization2ToCellularTower K` attaches the 2-faces of `K`. -/
@[simp] theorem realization2ToCellularTower_step_one_cells {ι : Type u}
    (K : AbstractSimplicialComplex ι) :
    ((realization2ToCellularTower K).step 1).Cells = DiscreteTag (SimplexFaces K 2) := by rfl

end CellularTowers

/-! ### Orientations, Complexes Without Boundary, and Pointed Faces -/

section Orientations

variable {ι : Type u}

/-- An ordered triple of the three distinct vertices of a 2-face `σ`. -/
@[ext]
structure FaceTriple (σ : Finset ι) : Type u where
  /-- First vertex in the cyclic order. -/
  v₁ : ι
  /-- Second vertex in the cyclic order. -/
  v₂ : ι
  /-- Third vertex in the cyclic order. -/
  v₃ : ι
  /-- First and second vertices are distinct. -/
  ne₁₂ : v₁ ≠ v₂
  /-- Second and third vertices are distinct. -/
  ne₂₃ : v₂ ≠ v₃
  /-- Third and first vertices are distinct. -/
  ne₃₁ : v₃ ≠ v₁
  /-- The three vertices are precisely the elements of `σ`. -/
  mem_iff : ∀ x : ι, x ∈ σ ↔ x = v₁ ∨ x = v₂ ∨ x = v₃

section FaceTripleAPI
variable {σ : Finset ι}
/-- The first vertex of a `FaceTriple σ` lies in `σ`. -/
theorem FaceTriple.v₁_mem (t : FaceTriple σ) : t.v₁ ∈ σ := (t.mem_iff t.v₁).mpr (Or.inl rfl)
/-- The second vertex of a `FaceTriple σ` lies in `σ`. -/
theorem FaceTriple.v₂_mem (t : FaceTriple σ) : t.v₂ ∈ σ :=
  (t.mem_iff t.v₂).mpr (Or.inr (Or.inl rfl))
/-- The third vertex of a `FaceTriple σ` lies in `σ`. -/
theorem FaceTriple.v₃_mem (t : FaceTriple σ) : t.v₃ ∈ σ :=
  (t.mem_iff t.v₃).mpr (Or.inr (Or.inr rfl))
/-- Construct a `FaceTriple σ` from `{v₁, v₂, v₃} = σ`. -/
def FaceTriple.ofFinset [DecidableEq ι] (v₁ v₂ v₃ : ι) (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃)
    (h₃₁ : v₃ ≠ v₁) (h : ({v₁, v₂, v₃} : Finset ι) = σ) : FaceTriple σ :=
  ⟨v₁, v₂, v₃, h₁₂, h₂₃, h₃₁, fun x ↦ by simp [← h]⟩
/-- The three vertices of `t : FaceTriple σ` recover `σ` as a finite set. -/
theorem FaceTriple.eq_finset [DecidableEq ι] (t : FaceTriple σ) :
    ({t.v₁, t.v₂, t.v₃} : Finset ι) = σ := by ext x; simp [t.mem_iff]
/-- Cyclic rotation `(v₁, v₂, v₃) ↦ (v₂, v₃, v₁)` of a `FaceTriple`. -/
def FaceTriple.rotate (t : FaceTriple σ) : FaceTriple σ :=
  ⟨t.v₂, t.v₃, t.v₁, t.ne₂₃, t.ne₃₁, t.ne₁₂, fun x ↦ by rw [t.mem_iff]; tauto⟩
/-- First vertex of `t.rotate`. -/
@[simp] theorem FaceTriple.rotate_v₁ (t : FaceTriple σ) : t.rotate.v₁ = t.v₂ := by rfl
/-- Second vertex of `t.rotate`. -/
@[simp] theorem FaceTriple.rotate_v₂ (t : FaceTriple σ) : t.rotate.v₂ = t.v₃ := by rfl
/-- Third vertex of `t.rotate`. -/
@[simp] theorem FaceTriple.rotate_v₃ (t : FaceTriple σ) : t.rotate.v₃ = t.v₁ := by rfl
/-- Rotating a `FaceTriple` three times returns the original triple. -/
@[simp] theorem FaceTriple.rotate_rotate_rotate (t : FaceTriple σ) :
    t.rotate.rotate.rotate = t := by ext <;> rfl
/-- Cyclic equivalence of vertex triples on a 2-face. -/
def CyclicEquiv (t₁ t₂ : FaceTriple σ) : Prop :=
  t₂ = t₁ ∨ t₂ = t₁.rotate ∨ t₂ = t₁.rotate.rotate
/-- Definitional characterization of `CyclicEquiv`. -/
theorem cyclicEquiv_def (t₁ t₂ : FaceTriple σ) :
    CyclicEquiv t₁ t₂ ↔ t₂ = t₁ ∨ t₂ = t₁.rotate ∨ t₂ = t₁.rotate.rotate := by rfl
/-- `CyclicEquiv` is an equivalence relation on `FaceTriple σ`. -/
theorem cyclicEquiv_equivalence (σ : Finset ι) : Equivalence (@CyclicEquiv ι σ) where
  refl _ := Or.inl rfl
  symm := by
    rintro _ _ (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inr (Or.inl (by simp))
  trans := by
    rintro _ _ _ (rfl | rfl | rfl) (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
/-- Setoid of cyclic equivalence on `FaceTriple σ`. -/
def FaceTriple.cyclicSetoid (σ : Finset ι) : Setoid (FaceTriple σ) :=
  ⟨CyclicEquiv, cyclicEquiv_equivalence σ⟩
/-- The setoid relation of `FaceTriple.cyclicSetoid` is `CyclicEquiv`. -/
@[simp] theorem FaceTriple.cyclicSetoid_r (t₁ t₂ : FaceTriple σ) :
    (FaceTriple.cyclicSetoid σ).r t₁ t₂ ↔ CyclicEquiv t₁ t₂ := by rfl
/-- Two cyclically equivalent triples with the same first vertex are equal. -/
theorem FaceTriple.eq_of_cyclicEquiv_of_v₁_eq {t₁ t₂ : FaceTriple σ} (h : CyclicEquiv t₁ t₂)
    (hv : t₁.v₁ = t₂.v₁) : t₁ = t₂ := by
  rcases h with rfl | rfl | rfl
  · rfl
  · exact absurd hv t₁.ne₁₂
  · exact absurd hv.symm t₁.ne₃₁
/-- Every vertex of `σ` is the first vertex of a triple cyclically equivalent to `t`. -/
theorem FaceTriple.exists_cyclicEquiv_v₁ (t : FaceTriple σ) {v : ι} (hv : v ∈ σ) :
    ∃ t' : FaceTriple σ, CyclicEquiv t t' ∧ t'.v₁ = v := by
  rcases (t.mem_iff v).mp hv with rfl | rfl | rfl
  · exact ⟨t, Or.inl rfl, rfl⟩
  · exact ⟨t.rotate, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨t.rotate.rotate, Or.inr (Or.inr rfl), rfl⟩
end FaceTripleAPI

/-- An orientation of a single 2-face `σ` as a cyclic equivalence class of vertex triples. -/
abbrev FaceOrientation (σ : Finset ι) : Type u := Quotient (FaceTriple.cyclicSetoid σ)
/-- An orientation of a 2-dimensional complex assigns a `FaceOrientation` to each 2-face. -/
abbrev ComplexOrientation (K : AbstractSimplicialComplex ι) : Type u :=
  ∀ F : SimplexFaces K 2, FaceOrientation F.1

section InducedAndBoundary
variable {K : AbstractSimplicialComplex ι}

/-- Predicate that a directed edge `e` occurs positively along the ordered triple `t`. -/
def FaceTriple.HasInducedEdge {F : SimplexFaces K 2} (t : FaceTriple F.1) (e : DirEdge K) :
    Prop :=
  (e.src = t.v₁ ∧ e.dst = t.v₂) ∨ (e.src = t.v₂ ∧ e.dst = t.v₃) ∨ (e.src = t.v₃ ∧ e.dst = t.v₁)
/-- Definitional characterization of `FaceTriple.HasInducedEdge`. -/
theorem FaceTriple.hasInducedEdge_def {F : SimplexFaces K 2} (t : FaceTriple F.1) (e : DirEdge K) :
    t.HasInducedEdge e ↔ (e.src = t.v₁ ∧ e.dst = t.v₂) ∨ (e.src = t.v₂ ∧ e.dst = t.v₃) ∨
      (e.src = t.v₃ ∧ e.dst = t.v₁) := by rfl

private theorem FaceTriple.hasInducedEdge_rotate {F : SimplexFaces K 2} (t : FaceTriple F.1)
    (e : DirEdge K) : t.rotate.HasInducedEdge e ↔ t.HasInducedEdge e := by
  simp only [FaceTriple.hasInducedEdge_def, FaceTriple.rotate_v₁, FaceTriple.rotate_v₂,
    FaceTriple.rotate_v₃]; tauto

/-- A directed edge `e` agrees with the orientation `O` on the 2-face `F`. -/
def InducedEdgeOrder (O : ComplexOrientation K) (F : SimplexFaces K 2) (e : DirEdge K) : Prop :=
  Quotient.lift (fun t : FaceTriple F.1 ↦ t.HasInducedEdge e)
    (fun t₁ t₂ h ↦ propext (by
      rcases h with rfl | rfl | rfl
      · rfl
      · exact (t₁.hasInducedEdge_rotate e).symm
      · exact ((t₁.rotate.hasInducedEdge_rotate e).trans (t₁.hasInducedEdge_rotate e)).symm))
    (O F)

/-- Evaluation of `InducedEdgeOrder` on a chosen representative triple `t` of `O F`. -/
theorem inducedEdgeOrder_iff_of_mk {O : ComplexOrientation K} {F : SimplexFaces K 2}
    {t : FaceTriple F.1} (hO : Quotient.mk (FaceTriple.cyclicSetoid F.1) t = O F) (e : DirEdge K) :
    InducedEdgeOrder O F e ↔ t.HasInducedEdge e := by unfold InducedEdgeOrder; rw [← hO]; rfl

/-- An oriented 2-face cannot induce both a directed edge and its reversal. -/
theorem inducedEdgeOrder_not_symm (O : ComplexOrientation K) (F : SimplexFaces K 2)
    (e : DirEdge K) : InducedEdgeOrder O F e → ¬ InducedEdgeOrder O F e.symm := by
  obtain ⟨t, ht⟩ := Quotient.exists_rep (O F)
  rw [inducedEdgeOrder_iff_of_mk ht, inducedEdgeOrder_iff_of_mk ht]
  simp only [FaceTriple.hasInducedEdge_def, DirEdge.symm_src, DirEdge.symm_dst]
  generalize e.src = a; generalize e.dst = b
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩)
  · exact t.ne₁₂ k1.symm
  · exact t.ne₃₁ k2.symm
  · exact t.ne₂₃ k1
  · exact t.ne₃₁ k1
  · exact t.ne₂₃ k1.symm
  · exact t.ne₁₂ k2.symm
  · exact t.ne₂₃ k2.symm
  · exact t.ne₁₂ k1
  · exact t.ne₃₁ k1.symm

/-- If `O` induces `e` on `F`, then the undirected edge `e.toUndirEdge` is a subset of `F`. -/
theorem subset_of_inducedEdgeOrder (O : ComplexOrientation K) (F : SimplexFaces K 2)
    (e : DirEdge K) : InducedEdgeOrder O F e → e.toUndirEdge.1 ⊆ F.1 := by
  obtain ⟨t, ht⟩ := Quotient.exists_rep (O F)
  rw [inducedEdgeOrder_iff_of_mk ht, FaceTriple.hasInducedEdge_def]
  intro h x hx
  rcases (e.mem_toUndirEdge x).mp hx with rfl | rfl <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1 ▸ t.v₁_mem
  · exact h1 ▸ t.v₂_mem
  · exact h1 ▸ t.v₃_mem
  · exact h2 ▸ t.v₂_mem
  · exact h2 ▸ t.v₃_mem
  · exact h2 ▸ t.v₁_mem

/-- Every edge contained in an oriented 2-face `F` is induced in one of its two directions. -/
theorem inducedEdgeOrder_or_symm_of_subset (O : ComplexOrientation K) (F : SimplexFaces K 2)
    (e : DirEdge K) (hsub : e.toUndirEdge.1 ⊆ F.1) :
    InducedEdgeOrder O F e ∨ InducedEdgeOrder O F e.symm := by
  obtain ⟨t, ht⟩ := Quotient.exists_rep (O F)
  rw [inducedEdgeOrder_iff_of_mk ht, inducedEdgeOrder_iff_of_mk ht]
  simp only [FaceTriple.hasInducedEdge_def, DirEdge.symm_src, DirEdge.symm_dst]
  have hsrc := (t.mem_iff e.src).mp (hsub e.src_mem_toUndirEdge)
  have hdst := (t.mem_iff e.dst).mp (hsub e.dst_mem_toUndirEdge)
  rcases hsrc with hs | hs | hs <;> rcases hdst with hd | hd | hd
  · exact absurd (hs.trans hd.symm) e.ne
  · exact Or.inl (Or.inl ⟨hs, hd⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hd, hs⟩))
  · exact Or.inr (Or.inl ⟨hd, hs⟩)
  · exact absurd (hs.trans hd.symm) e.ne
  · exact Or.inl (Or.inr (Or.inl ⟨hs, hd⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨hs, hd⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hd, hs⟩))
  · exact absurd (hs.trans hd.symm) e.ne

/-- An oriented 2-dimensional simplicial complex is without boundary when every 1-face belongs to
exactly two 2-faces inducing opposite edge orientations. -/
def WithoutBoundary (K : AbstractSimplicialComplex ι) (O : ComplexOrientation K) : Prop :=
  ∀ u : SimplexFaces K 1, ∃ F₁ F₂ : SimplexFaces K 2,
    F₁ ≠ F₂ ∧ (∀ F : SimplexFaces K 2, u.1 ⊆ F.1 ↔ F = F₁ ∨ F = F₂) ∧
    (∀ e : DirEdge K, e.toUndirEdge = u →
      (InducedEdgeOrder O F₁ e ∧ InducedEdgeOrder O F₂ e.symm) ∨
      (InducedEdgeOrder O F₂ e ∧ InducedEdgeOrder O F₁ e.symm))

/-- Definitional characterization of `WithoutBoundary`. -/
theorem withoutBoundary_def (K : AbstractSimplicialComplex ι) (O : ComplexOrientation K) :
    WithoutBoundary K O ↔
      ∀ u : SimplexFaces K 1, ∃ F₁ F₂ : SimplexFaces K 2,
        F₁ ≠ F₂ ∧ (∀ F : SimplexFaces K 2, u.1 ⊆ F.1 ↔ F = F₁ ∨ F = F₂) ∧
        (∀ e : DirEdge K, e.toUndirEdge = u →
          (InducedEdgeOrder O F₁ e ∧ InducedEdgeOrder O F₂ e.symm) ∨
          (InducedEdgeOrder O F₂ e ∧ InducedEdgeOrder O F₁ e.symm)) := by rfl

/-- An oriented simplicial complex is without boundary if and only if every directed edge is
positively induced by a unique 2-face. -/
theorem withoutBoundary_iff_existsUnique_induced (K : AbstractSimplicialComplex ι)
    (O : ComplexOrientation K) :
    WithoutBoundary K O ↔ ∀ e : DirEdge K, ∃! F : SimplexFaces K 2, InducedEdgeOrder O F e := by
  constructor
  · intro hwb e
    obtain ⟨F₁, F₂, _, hinc, hord⟩ := hwb e.toUndirEdge
    rcases hord e rfl with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · refine ⟨F₁, h1, fun F hF ↦ ?_⟩
      rcases (hinc F).mp (subset_of_inducedEdgeOrder O F e hF) with rfl | rfl
      · rfl
      · exact absurd h2 (inducedEdgeOrder_not_symm O F e hF)
    · refine ⟨F₂, h2, fun F hF ↦ ?_⟩
      rcases (hinc F).mp (subset_of_inducedEdgeOrder O F e hF) with rfl | rfl
      · exact absurd h1 (inducedEdgeOrder_not_symm O F e hF)
      · rfl
  · intro huniq u
    let e₀ : DirEdge K :=
      ⟨edgeEndpoint u 0, edgeEndpoint u 1, edgeEndpoint_ne u,
        ⟨u.1, u.2.1, mem_face1_iff_edgeEndpoint u⟩⟩
    have he₀ : e₀.toUndirEdge = u := Subtype.ext (Finset.ext fun x ↦
      (e₀.mem_toUndirEdge x).trans (mem_face1_iff_edgeEndpoint u x).symm)
    obtain ⟨F₁, hF₁, hF₁u⟩ := huniq e₀
    obtain ⟨F₂, hF₂, hF₂u⟩ := huniq e₀.symm
    refine ⟨F₁, F₂, fun hEq ↦ inducedEdgeOrder_not_symm O F₁ e₀ hF₁ (hEq ▸ hF₂), ?_, ?_⟩
    · intro F; constructor
      · intro hsub
        rcases inducedEdgeOrder_or_symm_of_subset O F e₀ (he₀.symm ▸ hsub) with hpos | hneg
        · exact Or.inl (hF₁u F hpos)
        · exact Or.inr (hF₂u F hneg)
      · rintro (hEq | hEq)
        · rw [hEq]; exact he₀ ▸ subset_of_inducedEdgeOrder O F₁ e₀ hF₁
        · rw [hEq]; have hsub := subset_of_inducedEdgeOrder O F₂ e₀.symm hF₂
          rw [DirEdge.toUndirEdge_symm, he₀] at hsub; exact hsub
    · intro e he
      rcases DirEdge.eq_or_eq_symm_of_toUndirEdge_eq (he.trans he₀.symm) with rfl | rfl
      · exact Or.inl ⟨hF₁, hF₂⟩
      · exact Or.inr ⟨hF₂, by simpa using hF₁⟩

end InducedAndBoundary

/-- An oriented set of pointed faces chooses a representative vertex triple for every 2-face
consistent with the orientation `O`. -/
structure PointedOrientedFaces (K : AbstractSimplicialComplex ι) (O : ComplexOrientation K) :
    Type u where
  /-- Chosen ordered triple for each 2-face, starting at the chosen base vertex. -/
  triple : ∀ F : SimplexFaces K 2, FaceTriple F.1
  /-- Each chosen triple represents the orientation `O F`. -/
  mk_triple : ∀ F : SimplexFaces K 2, Quotient.mk (FaceTriple.cyclicSetoid F.1) (triple F) = O F

section PointedFacesAPI
variable {K : AbstractSimplicialComplex ι} {O : ComplexOrientation K}

/-- Construct `PointedOrientedFaces K O` from a choice of base vertex in each 2-face. -/
noncomputable def PointedOrientedFaces.ofBaseVertex
    (v : ∀ F : SimplexFaces K 2, {x : ι // x ∈ F.1}) : PointedOrientedFaces K O where
  triple F :=
    Classical.choose ((Classical.choose (Quotient.exists_rep (O F))).exists_cyclicEquiv_v₁ (v F).2)
  mk_triple F := by
    let t₀ := Classical.choose (Quotient.exists_rep (O F))
    have ht₀ : Quotient.mk (FaceTriple.cyclicSetoid F.1) t₀ = O F :=
      Classical.choose_spec (Quotient.exists_rep (O F))
    have hcyc : CyclicEquiv t₀ (Classical.choose (t₀.exists_cyclicEquiv_v₁ (v F).2)) :=
      (Classical.choose_spec (t₀.exists_cyclicEquiv_v₁ (v F).2)).1
    exact (Quotient.sound ((cyclicEquiv_equivalence F.1).symm hcyc)).trans ht₀

/-- Every oriented simplicial complex admits an oriented set of pointed faces. -/
theorem nonempty_pointedOrientedFaces (K : AbstractSimplicialComplex ι)
    (O : ComplexOrientation K) : Nonempty (PointedOrientedFaces K O) :=
  ⟨⟨fun F ↦ Classical.choose (Quotient.exists_rep (O F)),
    fun F ↦ Classical.choose_spec (Quotient.exists_rep (O F))⟩⟩

/-- The base vertex chosen on a 2-face `F`. -/
@[expose] def PointedOrientedFaces.baseVertex (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : ι := (P.triple F).v₁
/-- The chosen base vertex lies in `F`. -/
theorem PointedOrientedFaces.baseVertex_mem (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : P.baseVertex F ∈ F.1 := (P.triple F).v₁_mem

/-- The first oriented boundary edge `(v₁, v₂)` of a pointed face `F`. -/
@[expose] def PointedOrientedFaces.edge12 (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : DirEdge K :=
  ⟨(P.triple F).v₁, (P.triple F).v₂, (P.triple F).ne₁₂,
    SimplexFaces.pair_mem_of_face2 F (P.triple F).v₁_mem (P.triple F).v₂_mem⟩
/-- The second oriented boundary edge `(v₂, v₃)` of a pointed face `F`. -/
@[expose] def PointedOrientedFaces.edge23 (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : DirEdge K :=
  ⟨(P.triple F).v₂, (P.triple F).v₃, (P.triple F).ne₂₃,
    SimplexFaces.pair_mem_of_face2 F (P.triple F).v₂_mem (P.triple F).v₃_mem⟩
/-- The third oriented boundary edge `(v₃, v₁)` of a pointed face `F`. -/
@[expose] def PointedOrientedFaces.edge31 (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : DirEdge K :=
  ⟨(P.triple F).v₃, (P.triple F).v₁, (P.triple F).ne₃₁,
    SimplexFaces.pair_mem_of_face2 F (P.triple F).v₃_mem (P.triple F).v₁_mem⟩

/-- Source of `P.edge12 F`. -/
@[simp] theorem PointedOrientedFaces.edge12_src (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : (P.edge12 F).src = (P.triple F).v₁ := by rfl
/-- Target of `P.edge12 F`. -/
@[simp] theorem PointedOrientedFaces.edge12_dst (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : (P.edge12 F).dst = (P.triple F).v₂ := by rfl
/-- Source of `P.edge23 F`. -/
@[simp] theorem PointedOrientedFaces.edge23_src (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : (P.edge23 F).src = (P.triple F).v₂ := by rfl
/-- Target of `P.edge23 F`. -/
@[simp] theorem PointedOrientedFaces.edge23_dst (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : (P.edge23 F).dst = (P.triple F).v₃ := by rfl
/-- Source of `P.edge31 F`. -/
@[simp] theorem PointedOrientedFaces.edge31_src (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : (P.edge31 F).src = (P.triple F).v₃ := by rfl
/-- Target of `P.edge31 F`. -/
@[simp] theorem PointedOrientedFaces.edge31_dst (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : (P.edge31 F).dst = (P.triple F).v₁ := by rfl

/-- Enumeration of the three positively oriented boundary edges of a pointed face `F`. -/
def PointedOrientedFaces.faceEdges (P : PointedOrientedFaces K O) (F : SimplexFaces K 2) :
    Fin 3 → DirEdge K
  | ⟨0, _⟩ => P.edge12 F
  | ⟨1, _⟩ => P.edge23 F
  | ⟨2, _⟩ => P.edge31 F
/-- Index `0` of `P.faceEdges F` is `P.edge12 F`. -/
@[simp] theorem PointedOrientedFaces.faceEdges_zero (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : P.faceEdges F 0 = P.edge12 F := by rfl
/-- Index `1` of `P.faceEdges F` is `P.edge23 F`. -/
@[simp] theorem PointedOrientedFaces.faceEdges_one (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : P.faceEdges F 1 = P.edge23 F := by rfl
/-- Index `2` of `P.faceEdges F` is `P.edge31 F`. -/
@[simp] theorem PointedOrientedFaces.faceEdges_two (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : P.faceEdges F 2 = P.edge31 F := by rfl

/-- The three boundary edges of a pointed face are pairwise distinct. -/
theorem PointedOrientedFaces.faceEdges_injective (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) : Function.Injective (P.faceEdges F) := by
  intro i j hij; have hsrc := congrArg DirEdge.src hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hsrc (P.triple F).ne₁₂
  · exact absurd hsrc.symm (P.triple F).ne₃₁
  · exact absurd hsrc.symm (P.triple F).ne₁₂
  · rfl
  · exact absurd hsrc (P.triple F).ne₂₃
  · exact absurd hsrc (P.triple F).ne₃₁
  · exact absurd hsrc.symm (P.triple F).ne₂₃
  · rfl

/-- Each of the three boundary edges of a pointed face agrees with the face orientation `O`. -/
theorem PointedOrientedFaces.inducedEdgeOrder_faceEdges (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (i : Fin 3) : InducedEdgeOrder O F (P.faceEdges F i) := by
  rw [inducedEdgeOrder_iff_of_mk (P.mk_triple F), FaceTriple.hasInducedEdge_def]
  fin_cases i
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- A directed edge agrees with `O` on `F` iff it is one of `P.faceEdges F`. -/
theorem PointedOrientedFaces.inducedEdgeOrder_iff_exists_faceEdges (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) (e : DirEdge K) :
    InducedEdgeOrder O F e ↔ ∃ i : Fin 3, P.faceEdges F i = e := by
  constructor
  · rw [inducedEdgeOrder_iff_of_mk (P.mk_triple F), FaceTriple.hasInducedEdge_def]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, DirEdge.ext h1.symm h2.symm⟩
    · exact ⟨1, DirEdge.ext h1.symm h2.symm⟩
    · exact ⟨2, DirEdge.ext h1.symm h2.symm⟩
  · rintro ⟨i, rfl⟩; exact P.inducedEdgeOrder_faceEdges F i

/-- The oriented boundary loop of a pointed face `F` in `Realization1 K`, concatenating the
three directed boundary edge paths starting and ending at `P.baseVertex F`. -/
noncomputable def PointedOrientedFaces.boundaryLoop (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) :
    Path (realization1Vertex K (P.baseVertex F)) (realization1Vertex K (P.baseVertex F)) :=
  ((dirEdgePath K (P.edge12 F)).trans (dirEdgePath K (P.edge23 F))).trans
    (dirEdgePath K (P.edge31 F))
/-- Definitional characterization of `PointedOrientedFaces.boundaryLoop`. -/
theorem PointedOrientedFaces.boundaryLoop_def (P : PointedOrientedFaces K O)
    (F : SimplexFaces K 2) :
    P.boundaryLoop F = ((dirEdgePath K (P.edge12 F)).trans (dirEdgePath K (P.edge23 F))).trans
      (dirEdgePath K (P.edge31 F)) := by rfl

/-- For an oriented complex without boundary equipped with pointed faces `P`, every directed edge
corresponds bijectively to a pair `(F, i)` of a 2-face and an edge index `i : Fin 3`. -/
noncomputable def WithoutBoundary.dirEdgeEquivFaceEdge (hwb : WithoutBoundary K O)
    (P : PointedOrientedFaces K O) : DirEdge K ≃ SimplexFaces K 2 × Fin 3 :=
  let huniq := (withoutBoundary_iff_existsUnique_induced K O).mp hwb
  let faceOf : DirEdge K → SimplexFaces K 2 := fun e ↦ Classical.choose (huniq e)
  let hfaceOf : ∀ e, InducedEdgeOrder O (faceOf e) e := fun e ↦ (Classical.choose_spec (huniq e)).1
  let idxOf : DirEdge K → Fin 3 :=
    fun e ↦ Classical.choose ((P.inducedEdgeOrder_iff_exists_faceEdges (faceOf e) e).mp (hfaceOf e))
  { toFun := fun e ↦ (faceOf e, idxOf e)
    invFun := fun p ↦ P.faceEdges p.1 p.2
    left_inv := fun e ↦ Classical.choose_spec
      ((P.inducedEdgeOrder_iff_exists_faceEdges (faceOf e) e).mp (hfaceOf e))
    right_inv := fun ⟨F, i⟩ ↦ by
      have hF : faceOf (P.faceEdges F i) = F :=
        ((Classical.choose_spec (huniq (P.faceEdges F i))).2 F
          (P.inducedEdgeOrder_faceEdges F i)).symm
      have hi : idxOf (P.faceEdges F i) = i := by
        have hspec : P.faceEdges (faceOf (P.faceEdges F i)) (idxOf (P.faceEdges F i)) =
            P.faceEdges F i :=
          Classical.choose_spec ((P.inducedEdgeOrder_iff_exists_faceEdges
            (faceOf (P.faceEdges F i)) (P.faceEdges F i)).mp (hfaceOf (P.faceEdges F i)))
        rw [hF] at hspec; exact P.faceEdges_injective F hspec
      exact Prod.ext hF hi }

/-- Evaluation of the inverse of `WithoutBoundary.dirEdgeEquivFaceEdge`. -/
@[simp] theorem WithoutBoundary.dirEdgeEquivFaceEdge_symm_apply (hwb : WithoutBoundary K O)
    (P : PointedOrientedFaces K O) (p : SimplexFaces K 2 × Fin 3) :
    (hwb.dirEdgeEquivFaceEdge P).symm p = P.faceEdges p.1 p.2 := by rfl
/-- Evaluation of `WithoutBoundary.dirEdgeEquivFaceEdge` on a face boundary edge. -/
@[simp] theorem WithoutBoundary.dirEdgeEquivFaceEdge_faceEdges (hwb : WithoutBoundary K O)
    (P : PointedOrientedFaces K O) (F : SimplexFaces K 2) (i : Fin 3) :
    hwb.dirEdgeEquivFaceEdge P (P.faceEdges F i) = (F, i) := by
  simpa using (hwb.dirEdgeEquivFaceEdge P).apply_symm_apply (F, i)
/-- The first component of `hwb.dirEdgeEquivFaceEdge P e` is the unique 2-face inducing `e`. -/
theorem WithoutBoundary.inducedEdgeOrder_dirEdgeEquivFaceEdge_fst (hwb : WithoutBoundary K O)
    (P : PointedOrientedFaces K O) (e : DirEdge K) :
    InducedEdgeOrder O (hwb.dirEdgeEquivFaceEdge P e).1 e := by
  have h : P.faceEdges (hwb.dirEdgeEquivFaceEdge P e).1 (hwb.dirEdgeEquivFaceEdge P e).2 = e := by
    rw [← dirEdgeEquivFaceEdge_symm_apply hwb P (hwb.dirEdgeEquivFaceEdge P e)]
    exact (hwb.dirEdgeEquivFaceEdge P).symm_apply_apply e
  generalize hp : hwb.dirEdgeEquivFaceEdge P e = p at h ⊢
  rw [← h]; exact P.inducedEdgeOrder_faceEdges p.1 p.2

end PointedFacesAPI

end Orientations

end

end Papers.arxiv_2504_20363
