module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Miguel Martínez-Antón,
   "Optimal Mediated Graphs: The role of Combinatorics in Conic Optimization", arXiv:2502.03288,
   https://arxiv.org/abs/2502.03288. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian

/-!
# Core Definitions for Optimal Mediated Graphs (`arXiv:2502.03288`)

This module defines finite $\mathbb{M}$-geometric digraphs, $\mathcal{A}$-mediated graphs
(Definition 1.1), reduced (outdegree-$2$) mediated graphs (Remark 1.1), even-children mediated
graphs, the cardinality partial order $\preceq$, minimal and maximal mediated graphs and sets,
binary support $\Omega(n)$, and open-simplex / rational convex combination predicates.
-/

public section

namespace Papers.arxiv_2502_03288

open Finset

/-! ### Lattices in $\mathbb{R}^d$ -/

/-- The integer lattice $\mathbb{Z}^d \subseteq \mathbb{R}^d$. -/
def intLattice (d : ℕ) : Set (Fin d → ℝ) :=
  {v | ∀ i : Fin d, ∃ z : ℤ, v i = (z : ℝ)}

/-- The even integer lattice $(2\mathbb{Z})^d \subseteq \mathbb{R}^d$. -/
def evenIntLattice (d : ℕ) : Set (Fin d → ℝ) :=
  {v | ∀ i : Fin d, ∃ z : ℤ, v i = 2 * (z : ℝ)}

@[simp]
theorem mem_intLattice_iff {d : ℕ} {v : Fin d → ℝ} :
    v ∈ intLattice d ↔ ∀ i : Fin d, ∃ z : ℤ, v i = (z : ℝ) := by rfl

@[simp]
theorem mem_evenIntLattice_iff {d : ℕ} {v : Fin d → ℝ} :
    v ∈ evenIntLattice d ↔ ∀ i : Fin d, ∃ z : ℤ, v i = 2 * (z : ℝ) := by rfl

theorem evenIntLattice_subset_intLattice (d : ℕ) :
    evenIntLattice d ⊆ intLattice d := by
  intro v hv i
  rcases hv i with ⟨z, hz⟩
  exact ⟨2 * z, by push_cast; linarith⟩

/-- Canonical embedding of $\mathbb{Z}^d$ into $\mathbb{R}^d$. -/
def intToReal {d : ℕ} (z : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (z i : ℝ)

@[simp]
theorem intToReal_apply {d : ℕ} (z : Fin d → ℤ) (i : Fin d) :
    intToReal z i = (z i : ℝ) := by rfl

theorem intToReal_mem_intLattice {d : ℕ} (z : Fin d → ℤ) :
    intToReal z ∈ intLattice d :=
  fun i => ⟨z i, by rfl⟩

theorem intToReal_injective (d : ℕ) : Function.Injective (@intToReal d) := by
  intro z₁ z₂ h
  ext i
  exact Int.cast_injective (congrFun h i)

/-! ### Finite Geometric Digraphs -/

/-- A finite loopless geometric directed graph embedded in $\mathbb{R}^d$.
The underlying relation is a `Digraph (Fin d → ℝ)` whose arcs have both endpoints in the finite
vertex set `vertices` and which has no self-loops. -/
@[ext]
structure GeoDigraph (d : ℕ) where
  /-- The finite set of embedded vertices $V \subset \mathbb{R}^d$. -/
  vertices : Finset (Fin d → ℝ)
  /-- The directed adjacency relation on $\mathbb{R}^d$, supported on `vertices`. -/
  digraph : Digraph (Fin d → ℝ)
  /-- Every arc has both endpoints in `vertices`. -/
  adj_mem : ∀ u v, digraph.Adj u v → u ∈ vertices ∧ v ∈ vertices
  /-- The digraph is loopless (no self-loops $(v, v)$). -/
  loopless : digraph.IsLoopless

namespace GeoDigraph

variable {d : ℕ} (G : GeoDigraph d)

/-- The empty geometric digraph $(\emptyset, \emptyset)$. -/
def empty (d : ℕ) : GeoDigraph d where
  vertices := ∅
  digraph := ⊥
  adj_mem := by intro _ _ h; exact False.elim h
  loopless := Digraph.isLoopless_bot

@[simp]
theorem empty_vertices (d : ℕ) : (empty d).vertices = ∅ := by rfl

@[simp]
theorem empty_digraph (d : ℕ) : (empty d).digraph = ⊥ := by rfl

/-- The induced `Digraph` on the finite subtype `G.vertices`. -/
def inducedDigraph : Digraph G.vertices :=
  G.digraph.induce (G.vertices : Set (Fin d → ℝ))

@[simp]
theorem inducedDigraph_adj (u v : G.vertices) :
    G.inducedDigraph.Adj u v ↔ G.digraph.Adj u.1 v.1 := by
  simp [inducedDigraph]

theorem inducedDigraph_isLoopless : G.inducedDigraph.IsLoopless :=
  G.loopless.induce (G.vertices : Set (Fin d → ℝ))

/-- Outgoing neighbors $\delta^+(v) = \{w \in V : (v, w) \in A\}$. -/
noncomputable def outNeighbors (v : Fin d → ℝ) : Finset (Fin d → ℝ) :=
  @Finset.filter _ (fun w => G.digraph.Adj v w) (Classical.decPred _) G.vertices

/-- Incoming neighbors $\delta^-(v) = \{w \in V : (w, v) \in A\}$. -/
noncomputable def inNeighbors (v : Fin d → ℝ) : Finset (Fin d → ℝ) :=
  @Finset.filter _ (fun w => G.digraph.Adj w v) (Classical.decPred _) G.vertices

@[simp]
theorem mem_outNeighbors_iff {v w : Fin d → ℝ} :
    w ∈ G.outNeighbors v ↔ G.digraph.Adj v w := by
  classical
  simp only [outNeighbors, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨(G.adj_mem v w h).2, h⟩⟩

@[simp]
theorem mem_inNeighbors_iff {v w : Fin d → ℝ} :
    w ∈ G.inNeighbors v ↔ G.digraph.Adj w v := by
  classical
  simp only [inNeighbors, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨(G.adj_mem w v h).1, h⟩⟩

theorem outNeighbors_subset_vertices (v : Fin d → ℝ) :
    G.outNeighbors v ⊆ G.vertices := by
  intro w hw
  exact (G.adj_mem v w (G.mem_outNeighbors_iff.mp hw)).2

theorem inNeighbors_subset_vertices (v : Fin d → ℝ) :
    G.inNeighbors v ⊆ G.vertices := by
  intro w hw
  exact (G.adj_mem w v (G.mem_inNeighbors_iff.mp hw)).1

theorem not_mem_outNeighbors_self (v : Fin d → ℝ) :
    v ∉ G.outNeighbors v := by
  intro hv
  exact G.loopless.not_adj_self v (G.mem_outNeighbors_iff.mp hv)

/-- Outdegree $\deg^+(v) = |\delta^+(v)|$. -/
noncomputable def outDeg (v : Fin d → ℝ) : ℕ :=
  (G.outNeighbors v).card

/-- Indegree $\deg^-(v) = |\delta^-(v)|$. -/
noncomputable def inDeg (v : Fin d → ℝ) : ℕ :=
  (G.inNeighbors v).card

theorem outDeg_def (v : Fin d → ℝ) : G.outDeg v = (G.outNeighbors v).card := by rfl

theorem inDeg_def (v : Fin d → ℝ) : G.inDeg v = (G.inNeighbors v).card := by rfl

theorem outDeg_eq_induced_outDegree (v : G.vertices) :
    G.outDeg v.1 = G.inducedDigraph.outDegree v := by
  classical
  rw [outDeg_def, Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun w hw => ⟨w, G.outNeighbors_subset_vertices v.1 hw⟩) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, inducedDigraph_adj]
    exact G.mem_outNeighbors_iff.mp hw
  · intro w₁ _ w₂ _ h
    exact congrArg Subtype.val h
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, inducedDigraph_adj] at hw
    exact ⟨w.1, G.mem_outNeighbors_iff.mpr hw, Subtype.ext rfl⟩

theorem inDeg_eq_induced_inDegree (v : G.vertices) :
    G.inDeg v.1 = G.inducedDigraph.inDegree v := by
  classical
  rw [inDeg_def, Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun w hw => ⟨w, G.inNeighbors_subset_vertices v.1 hw⟩) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, inducedDigraph_adj]
    exact G.mem_inNeighbors_iff.mp hw
  · intro w₁ _ w₂ _ h
    exact congrArg Subtype.val h
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, inducedDigraph_adj] at hw
    exact ⟨w.1, G.mem_inNeighbors_iff.mpr hw, Subtype.ext rfl⟩

/-- The adjacency matrix $\mathrm{Adj}(G)$ on $V \times V$. -/
noncomputable def adjMatrix : Matrix G.vertices G.vertices ℝ :=
  G.inducedDigraph.adjMatrix ℝ

/-- The out-Laplacian matrix $L^+(G) = D^+(G) - \mathrm{Adj}(G)$ on $V \times V$. -/
noncomputable def laplacianMatrix : Matrix G.vertices G.vertices ℝ :=
  G.adjMatrix.outLaplacian

/-- The principal submatrix $L^+(G)_{V \setminus A}$ indexed by $V \setminus A$. -/
noncomputable def laplacianSubmatrix (A : Finset (Fin d → ℝ)) :
    Matrix ↑(G.vertices \ A) ↑(G.vertices \ A) ℝ :=
  G.laplacianMatrix.submatrix
    (fun v => ⟨v.1, (mem_sdiff.mp v.2).1⟩)
    (fun v => ⟨v.1, (mem_sdiff.mp v.2).1⟩)

theorem adjMatrix_apply (u v : G.vertices) :
    G.adjMatrix u v = by
      classical
      exact if G.digraph.Adj u.1 v.1 then 1 else 0 := by
  classical
  simp [adjMatrix, Digraph.adjMatrix_apply, inducedDigraph_adj]

theorem laplacianMatrix_apply (u v : G.vertices) :
    G.laplacianMatrix u v =
      (if u = v then (G.outDeg u.1 : ℝ) else 0) - G.adjMatrix u v := by
  classical
  rw [laplacianMatrix, Matrix.outLaplacian_apply]
  congr 1
  split_ifs with h
  · rw [Matrix.outWeight_def]
    simp only [adjMatrix, Digraph.adjMatrix_apply, sum_boole]
    rw [outDeg_eq_induced_outDegree, Digraph.outDegree_eq_card_filter]
  · rfl

theorem laplacianSubmatrix_apply (A : Finset (Fin d → ℝ))
    (u v : ↑(G.vertices \ A)) :
    G.laplacianSubmatrix A u v =
      (if u = v then (G.outDeg u.1 : ℝ) else 0) -
        G.adjMatrix ⟨u.1, (mem_sdiff.mp u.2).1⟩ ⟨v.1, (mem_sdiff.mp v.2).1⟩ := by
  rw [laplacianSubmatrix, Matrix.submatrix_apply, laplacianMatrix_apply]
  have hiff : (⟨u.1, (mem_sdiff.mp u.2).1⟩ : G.vertices) = ⟨v.1, (mem_sdiff.mp v.2).1⟩ ↔
      u = v := by
    constructor
    · intro h
      have hval : u.1 = v.1 := congrArg (fun x : G.vertices => x.1) h
      exact Subtype.ext hval
    · intro h; subst h; rfl
  simp [hiff]

/-- The weak connected components of $G$, defined via the underlying undirected simple graph. -/
abbrev WeakComponent := G.inducedDigraph.toSimpleGraphInclusive.ConnectedComponent

/-- The number of weak connected components of $G$. -/
noncomputable def weakComponentCount : ℕ :=
  Nat.card G.WeakComponent

theorem weakComponentCount_def : G.weakComponentCount = Nat.card G.WeakComponent := by rfl

/-- Union of two geometric digraphs $(V \cup V', A \cup A')$. -/
noncomputable def union (G₁ G₂ : GeoDigraph d) : GeoDigraph d where
  vertices := G₁.vertices ∪ G₂.vertices
  digraph := G₁.digraph ⊔ G₂.digraph
  adj_mem := by
    intro u v h
    rcases h with h₁ | h₂
    · exact ⟨mem_union_left _ (G₁.adj_mem u v h₁).1, mem_union_left _ (G₁.adj_mem u v h₁).2⟩
    · exact ⟨mem_union_right _ (G₂.adj_mem u v h₂).1, mem_union_right _ (G₂.adj_mem u v h₂).2⟩
  loopless := by
    rw [Digraph.isLoopless_iff]
    intro v h
    rcases h with h₁ | h₂
    · exact G₁.loopless.not_adj_self v h₁
    · exact G₂.loopless.not_adj_self v h₂

@[simp]
theorem union_vertices (G₁ G₂ : GeoDigraph d) :
    (G₁.union G₂).vertices = G₁.vertices ∪ G₂.vertices := by rfl

@[simp]
theorem union_digraph_adj (G₁ G₂ : GeoDigraph d) (u v : Fin d → ℝ) :
    (G₁.union G₂).digraph.Adj u v ↔ G₁.digraph.Adj u v ∨ G₂.digraph.Adj u v := by rfl

/-- Induced sub-digraph on a subset of vertices $U \subseteq V$. -/
def induceSub (U : Finset (Fin d → ℝ)) : GeoDigraph d where
  vertices := U
  digraph := ⟨fun u v => u ∈ U ∧ v ∈ U ∧ G.digraph.Adj u v⟩
  adj_mem := fun _ _ h => ⟨h.1, h.2.1⟩
  loopless := by
    rw [Digraph.isLoopless_iff]
    intro v h
    exact G.loopless.not_adj_self v h.2.2

@[simp]
theorem induceSub_vertices (U : Finset (Fin d → ℝ)) :
    (G.induceSub U).vertices = U := by rfl

@[simp]
theorem induceSub_adj (U : Finset (Fin d → ℝ)) (u v : Fin d → ℝ) :
    (G.induceSub U).digraph.Adj u v ↔ u ∈ U ∧ v ∈ U ∧ G.digraph.Adj u v := by rfl

end GeoDigraph

/-! ### Mediated Graphs (Definition 1.1 and Remark 1.1) -/

/-- Definition 1.1 (`def:mg`): $G = (V, A)$ is an $\mathcal{A}$-mediated graph on domain
$\mathbb{M} \subseteq \mathbb{R}^d$ if $V \subseteq \mathbb{M}$, $\mathcal{A} \subseteq V$, and
for every $v \in V \setminus \mathcal{A}$, $\delta^+(v) \neq \emptyset$ and
$w \in \delta^+(v) \implies 2v - w \in \delta^+(v)$. -/
def IsMediatedGraph {d : ℕ} (M : Set (Fin d → ℝ)) (A : Finset (Fin d → ℝ))
    (G : GeoDigraph d) : Prop :=
  (G.vertices : Set (Fin d → ℝ)) ⊆ M ∧
  A ⊆ G.vertices ∧
  ∀ v ∈ G.vertices \ A,
    (G.outNeighbors v).Nonempty ∧
    ∀ w ∈ G.outNeighbors v, 2 • v - w ∈ G.outNeighbors v

theorem isMediatedGraph_iff {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} :
    IsMediatedGraph M A G ↔
      ((G.vertices : Set (Fin d → ℝ)) ⊆ M ∧
       A ⊆ G.vertices ∧
       ∀ v ∈ G.vertices \ A,
         (G.outNeighbors v).Nonempty ∧
         ∀ w ∈ G.outNeighbors v, 2 • v - w ∈ G.outNeighbors v) := by rfl

/-- Remark 1.1 standing convention: a reduced $\mathcal{A}$-mediated graph has
$\deg^+(v) = 2$ for all $v \in V \setminus \mathcal{A}$ and $\deg^+(a) = 0$ for all
$a \in \mathcal{A}$. -/
def IsReducedMediatedGraph {d : ℕ} (M : Set (Fin d → ℝ)) (A : Finset (Fin d → ℝ))
    (G : GeoDigraph d) : Prop :=
  IsMediatedGraph M A G ∧
  (∀ v ∈ G.vertices \ A, G.outDeg v = 2) ∧
  (∀ a ∈ A, G.outDeg a = 0)

theorem isReducedMediatedGraph_iff {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} :
    IsReducedMediatedGraph M A G ↔
      (IsMediatedGraph M A G ∧
       (∀ v ∈ G.vertices \ A, G.outDeg v = 2) ∧
       (∀ a ∈ A, G.outDeg a = 0)) := by rfl

/-- The family $\mathcal{M}_{\mathcal{A}}^{\mathbb{M}}(\mathcal{B})$ of $\mathcal{A}$-mediated
graphs on $\mathbb{M}$ whose vertex set contains $\mathcal{B}$. -/
def InMediatedFamily {d : ℕ} (M : Set (Fin d → ℝ)) (A B : Finset (Fin d → ℝ))
    (G : GeoDigraph d) : Prop :=
  IsMediatedGraph M A G ∧ B ⊆ G.vertices

theorem inMediatedFamily_iff {d : ℕ} {M : Set (Fin d → ℝ)} {A B : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} :
    InMediatedFamily M A B G ↔ IsMediatedGraph M A G ∧ B ⊆ G.vertices := by rfl

/-- The reduced family of $\mathcal{A}$-mediated graphs on $\mathbb{M}$ containing $\mathcal{B}$. -/
def InReducedMediatedFamily {d : ℕ} (M : Set (Fin d → ℝ)) (A B : Finset (Fin d → ℝ))
    (G : GeoDigraph d) : Prop :=
  IsReducedMediatedGraph M A G ∧ B ⊆ G.vertices

theorem inReducedMediatedFamily_iff {d : ℕ} {M : Set (Fin d → ℝ)} {A B : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} :
    InReducedMediatedFamily M A B G ↔ IsReducedMediatedGraph M A G ∧ B ⊆ G.vertices := by rfl

/-- An even-children $\mathcal{A}$-mediated graph on $\mathbb{Z}^d$: every outgoing arc from
$V \setminus \mathcal{A}$ lands in $(2\mathbb{Z})^d$ (as in Reznick 1989, Powers–Reznick 2021,
Theorem 6, and Hartzer et al. 2022). -/
def IsEvenMediatedGraph {d : ℕ} (A : Finset (Fin d → ℝ)) (G : GeoDigraph d) : Prop :=
  IsMediatedGraph (intLattice d) A G ∧
  ∀ v ∈ G.vertices \ A, ∀ w ∈ G.outNeighbors v, w ∈ evenIntLattice d

theorem isEvenMediatedGraph_iff {d : ℕ} {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} :
    IsEvenMediatedGraph A G ↔
      IsMediatedGraph (intLattice d) A G ∧
      ∀ v ∈ G.vertices \ A, ∀ w ∈ G.outNeighbors v, w ∈ evenIntLattice d := by rfl

/-- A reduced even-children $\mathcal{A}$-mediated graph on $\mathbb{Z}^d$. -/
def IsReducedEvenMediatedGraph {d : ℕ} (A : Finset (Fin d → ℝ)) (G : GeoDigraph d) : Prop :=
  IsReducedMediatedGraph (intLattice d) A G ∧
  ∀ v ∈ G.vertices \ A, ∀ w ∈ G.outNeighbors v, w ∈ evenIntLattice d

theorem isReducedEvenMediatedGraph_iff {d : ℕ} {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} :
    IsReducedEvenMediatedGraph A G ↔
      IsReducedMediatedGraph (intLattice d) A G ∧
      ∀ v ∈ G.vertices \ A, ∀ w ∈ G.outNeighbors v, w ∈ evenIntLattice d := by rfl

/-! ### Partial Order, Minimal & Maximal Mediated Graphs and Sets -/

/-- The cardinality partial order $G \preceq G'$ on geometric digraphs: $|V| < |V'|$ or
$G = G'$ (Section 2, eq. (3)). -/
def mediatedLe {d : ℕ} (G₁ G₂ : GeoDigraph d) : Prop :=
  G₁.vertices.card < G₂.vertices.card ∨ G₁ = G₂

theorem mediatedLe_iff {d : ℕ} {G₁ G₂ : GeoDigraph d} :
    mediatedLe G₁ G₂ ↔ G₁.vertices.card < G₂.vertices.card ∨ G₁ = G₂ := by rfl

/-- Definition 2.1: $G \in \mathrm{MinMG}_{\mathcal{A}}^{\mathbb{M}}(\mathcal{B})$ is a minimal
$\mathcal{A}$-mediated graph for $\mathcal{B}$ if no graph in
$\mathcal{M}_{\mathcal{A}}^{\mathbb{M}}(\mathcal{B})$ has strictly fewer vertices. -/
def IsMinMediatedGraph {d : ℕ} (M : Set (Fin d → ℝ)) (A B : Finset (Fin d → ℝ))
    (G : GeoDigraph d) : Prop :=
  InMediatedFamily M A B G ∧
  ∀ G' : GeoDigraph d, InMediatedFamily M A B G' → G.vertices.card ≤ G'.vertices.card

theorem isMinMediatedGraph_iff {d : ℕ} {M : Set (Fin d → ℝ)} {A B : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} :
    IsMinMediatedGraph M A B G ↔
      InMediatedFamily M A B G ∧
      ∀ G' : GeoDigraph d, InMediatedFamily M A B G' → G.vertices.card ≤ G'.vertices.card := by rfl

/-- Minimal reduced $\mathcal{A}$-mediated graph for $\mathcal{B}$. -/
def IsMinReducedMediatedGraph {d : ℕ} (M : Set (Fin d → ℝ)) (A B : Finset (Fin d → ℝ))
    (G : GeoDigraph d) : Prop :=
  InReducedMediatedFamily M A B G ∧
  ∀ G' : GeoDigraph d, InReducedMediatedFamily M A B G' → G.vertices.card ≤ G'.vertices.card

theorem isMinReducedMediatedGraph_iff {d : ℕ} {M : Set (Fin d → ℝ)} {A B : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} :
    IsMinReducedMediatedGraph M A B G ↔
      InReducedMediatedFamily M A B G ∧
      ∀ G' : GeoDigraph d, InReducedMediatedFamily M A B G' →
        G.vertices.card ≤ G'.vertices.card := by rfl

/-- Definition 2.2: $G \in \mathrm{MaxMG}_{\mathcal{A}}^{\mathbb{M}}$ is a maximal
$\mathcal{A}$-mediated graph if no graph in $\mathcal{M}_{\mathcal{A}}^{\mathbb{M}}$ has
strictly more vertices. -/
def IsMaxMediatedGraph {d : ℕ} (M : Set (Fin d → ℝ)) (A : Finset (Fin d → ℝ))
    (G : GeoDigraph d) : Prop :=
  IsMediatedGraph M A G ∧
  ∀ G' : GeoDigraph d, IsMediatedGraph M A G' → G'.vertices.card ≤ G.vertices.card

theorem isMaxMediatedGraph_iff {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} :
    IsMaxMediatedGraph M A G ↔
      IsMediatedGraph M A G ∧
      ∀ G' : GeoDigraph d, IsMediatedGraph M A G' → G'.vertices.card ≤ G.vertices.card := by rfl

/-- Maximal even-children $\mathcal{A}$-mediated graph on $\mathbb{Z}^d$. -/
def IsMaxEvenMediatedGraph {d : ℕ} (A : Finset (Fin d → ℝ)) (G : GeoDigraph d) : Prop :=
  IsEvenMediatedGraph A G ∧
  ∀ G' : GeoDigraph d, IsEvenMediatedGraph A G' → G'.vertices.card ≤ G.vertices.card

theorem isMaxEvenMediatedGraph_iff {d : ℕ} {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} :
    IsMaxEvenMediatedGraph A G ↔
      IsEvenMediatedGraph A G ∧
      ∀ G' : GeoDigraph d, IsEvenMediatedGraph A G' → G'.vertices.card ≤ G.vertices.card := by rfl

/-- A finite set $V \subset \mathbb{M}$ is an $\mathcal{A}$-mediated set if it is the vertex set
of some $\mathcal{A}$-mediated graph on $\mathbb{M}$. -/
def IsMediatedSet {d : ℕ} (M : Set (Fin d → ℝ)) (A V : Finset (Fin d → ℝ)) : Prop :=
  ∃ G : GeoDigraph d, IsMediatedGraph M A G ∧ G.vertices = V

theorem isMediatedSet_iff {d : ℕ} {M : Set (Fin d → ℝ)} {A V : Finset (Fin d → ℝ)} :
    IsMediatedSet M A V ↔ ∃ G : GeoDigraph d, IsMediatedGraph M A G ∧ G.vertices = V := by rfl

/-- The maximal $\mathcal{A}$-mediated set in the inclusion order (Hartzer et al. 2022). -/
def IsMaxMediatedSet {d : ℕ} (M : Set (Fin d → ℝ)) (A V : Finset (Fin d → ℝ)) : Prop :=
  IsMediatedSet M A V ∧ ∀ V', IsMediatedSet M A V' → V' ⊆ V

theorem isMaxMediatedSet_iff {d : ℕ} {M : Set (Fin d → ℝ)} {A V : Finset (Fin d → ℝ)} :
    IsMaxMediatedSet M A V ↔ IsMediatedSet M A V ∧ ∀ V', IsMediatedSet M A V' → V' ⊆ V := by rfl

/-- An even-children $\mathcal{A}$-mediated set (Reznick 1989 / Hartzer et al. 2022). -/
def IsEvenMediatedSet {d : ℕ} (A V : Finset (Fin d → ℝ)) : Prop :=
  ∃ G : GeoDigraph d, IsEvenMediatedGraph A G ∧ G.vertices = V

theorem isEvenMediatedSet_iff {d : ℕ} {A V : Finset (Fin d → ℝ)} :
    IsEvenMediatedSet A V ↔ ∃ G : GeoDigraph d, IsEvenMediatedGraph A G ∧ G.vertices = V := by rfl

/-- The inclusion-maximal even-children $\mathcal{A}$-mediated set $\overline{\mathcal{A}}$. -/
def IsMaxEvenMediatedSet {d : ℕ} (A V : Finset (Fin d → ℝ)) : Prop :=
  IsEvenMediatedSet A V ∧ ∀ V', IsEvenMediatedSet A V' → V' ⊆ V

theorem isMaxEvenMediatedSet_iff {d : ℕ} {A V : Finset (Fin d → ℝ)} :
    IsMaxEvenMediatedSet A V ↔
      IsEvenMediatedSet A V ∧ ∀ V', IsEvenMediatedSet A V' → V' ⊆ V := by rfl

/-! ### Binary Support, Open Simplex & Rational Convex Combinations -/

/-- Definition 1.2 (Binary Support): $\Omega(n)$ is the set of bit positions $i$ where the
binary decomposition of $n$ has coefficient $1$. -/
def binarySupport (n : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)

theorem mem_binarySupport_iff {n i : ℕ} :
    i ∈ binarySupport n ↔ n.testBit i = true := by
  simp only [binarySupport, mem_filter, mem_range, and_iff_right_iff_imp]
  intro h
  have hne : n ≠ 0 := by
    intro h0; subst h0; simp at h
  have hlt : 2 ^ i ≤ n := Nat.ge_two_pow_of_testBit h
  exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hlt)

@[simp]
theorem binarySupport_zero : binarySupport 0 = ∅ := by
  ext i
  simp [mem_binarySupport_iff]

/-- The open simplex (relative interior of $\mathrm{Conv}(\mathcal{A})$): points expressible as
strictly positive convex combinations of $\mathcal{A}$. -/
def inOpenSimplex {d : ℕ} (A : Finset (Fin d → ℝ)) (b : Fin d → ℝ) : Prop :=
  ∃ w : (Fin d → ℝ) → ℝ,
    (∀ a ∈ A, 0 < w a) ∧ (∑ a ∈ A, w a = 1) ∧ (∑ a ∈ A, w a • a = b)

theorem inOpenSimplex_iff {d : ℕ} {A : Finset (Fin d → ℝ)} {b : Fin d → ℝ} :
    inOpenSimplex A b ↔
      ∃ w : (Fin d → ℝ) → ℝ,
        (∀ a ∈ A, 0 < w a) ∧ (∑ a ∈ A, w a = 1) ∧ (∑ a ∈ A, w a • a = b) := by rfl

/-- A point $b \in \mathbb{R}^d$ is a rational convex combination of $\mathcal{A}$ if there exist
nonnegative integer weights $s_a$ with positive sum such that
$(\sum s_a) b = \sum s_a a$. -/
def IsRationalConvexComb {d : ℕ} (A : Finset (Fin d → ℝ)) (b : Fin d → ℝ) : Prop :=
  ∃ s : (Fin d → ℝ) → ℕ,
    (∑ a ∈ A, s a) ≠ 0 ∧ (∑ a ∈ A, (s a : ℝ)) • b = ∑ a ∈ A, (s a : ℝ) • a

theorem isRationalConvexComb_iff {d : ℕ} {A : Finset (Fin d → ℝ)} {b : Fin d → ℝ} :
    IsRationalConvexComb A b ↔
      ∃ s : (Fin d → ℝ) → ℕ,
        (∑ a ∈ A, s a) ≠ 0 ∧ (∑ a ∈ A, (s a : ℝ)) • b = ∑ a ∈ A, (s a : ℝ) • a := by rfl

/-- Coprime positive integer weights $s \in (\mathbb{Z}_+^*)^{|\mathcal{A}|}$ giving the
barycentric coordinates of $b$ with respect to $\mathcal{A}$. -/
def IsBarycentricIntWeights {d : ℕ} (A : Finset (Fin d → ℝ)) (b : Fin d → ℝ)
    (s : (Fin d → ℝ) → ℕ) : Prop :=
  (∀ a ∈ A, 0 < s a) ∧
  A.gcd s = 1 ∧
  (∑ a ∈ A, (s a : ℝ)) • b = ∑ a ∈ A, (s a : ℝ) • a

theorem isBarycentricIntWeights_iff {d : ℕ} {A : Finset (Fin d → ℝ)} {b : Fin d → ℝ}
    {s : (Fin d → ℝ) → ℕ} :
    IsBarycentricIntWeights A b s ↔
      (∀ a ∈ A, 0 < s a) ∧
      A.gcd s = 1 ∧
      (∑ a ∈ A, (s a : ℝ)) • b = ∑ a ∈ A, (s a : ℝ) • a := by rfl

end Papers.arxiv_2502_03288
