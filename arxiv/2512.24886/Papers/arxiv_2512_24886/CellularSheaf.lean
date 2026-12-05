module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Hanks, Cristian F. Nino, Joana Bou
   Barcelo, Austin Copeland, Warren Dixon, James Fairbanks, "Heterogeneous Multi-Agent
   Multi-Target Tracking using Cellular Sheaves", arXiv:2512.24886 (v1),
   https://arxiv.org/abs/2512.24886. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Cellular Sheaves, Sheaf Laplacians, Relative Cohomology, and Harmonic Extension

This module formalizes Section II (*Preliminaries*) and the harmonic-extension foundations of
Section III.C of *Heterogeneous Multi-Agent Multi-Target Tracking using Cellular Sheaves*
(`arXiv:2512.24886v1`):

1. **Definition 1 (`CellularSheaf`)**: A (weighted) cellular sheaf $\mathcal{F}$ over a graph
   $G = (V, E)$ assigning inner product spaces $\mathcal{F}(i)$ to vertices $i \in V$, inner
   product spaces $\mathcal{F}(ij)$ to edges $ij \in E$, and linear restriction maps
   $\mathcal{F}_{i \trianglelefteqslant ij} : \mathcal{F}(i) \to \mathcal{F}(ij)$, together with
   0-cochain spaces $C^0(G; \mathcal{F}) = \bigoplus_{i \in V} \mathcal{F}(i)$ (`C0`) and
   1-cochain spaces $C^1(G; \mathcal{F}) = \bigoplus_{ij \in E} \mathcal{F}(ij)$ (`C1`).
2. **Example 1 (`constantSheaf`)**: The constant sheaf $\underline{\mathbb{R}}^k$ with stalk
   $\mathbb{R}^k$ and identity restriction maps $I_k$.
3. **Definition 2 (`IsLocalSection`, `IsGlobalSection`, `localSectionSubmodule`,
   `globalSectionSubmodule`)** and **Example 2 (`isGlobalSection_constantSheaf_iff_consensus`)**:
   Local and global sections $\Gamma(G'; \mathcal{F}) \subseteq C^0(G'; \mathcal{F})$ and their
   identification with consensus vectors on connected graphs for $\underline{\mathbb{R}}^k$.
4. **Definition 3 (`coboundary`, `sheafLaplacian`, `H0`, `H1`, `relativeC0`, `relativeH0`)** and
   **Example 3 (`sheafLaplacian_constantSheaf_apply`, `relativeH0_constantSheaf_eq_bot`)**:
   The coboundary operator $\delta_{\mathcal{F}} : C^0(G; \mathcal{F}) \to C^1(G; \mathcal{F})$,
   sheaf Laplacian $L_{\mathcal{F}} = \delta_{\mathcal{F}}^\top \delta_{\mathcal{F}}$, its
   block structure and vertexwise formula
   $(L_{\mathcal{F}} \mathbf{x})_i = \sum_{j \in N_i} \mathcal{F}_{i \trianglelefteqslant ij}^\top
   (\mathcal{F}_{i \trianglelefteqslant ij} x_i - \mathcal{F}_{j \trianglelefteqslant ij} x_j)$,
   degree-0 and degree-1 sheaf cohomology $H^0(G; \mathcal{F}) = \ker \delta_{\mathcal{F}} =
   \Gamma(G; \mathcal{F}) = \ker L_{\mathcal{F}}$ and
   $H^1(G; \mathcal{F}) = C^1(G; \mathcal{F}) / \mathrm{im} \delta_{\mathcal{F}}$, and
   degree-0 relative cohomology $H^0(G, G'; \mathcal{F}) = \ker \delta|_{C^0(G, G'; \mathcal{F})}$.
5. **Definition 4 (`IsHarmonicExtension`), Remark 3 (`dirichletEnergy`), and Example 7
   (`path3Graph`, `isHarmonicExtension_path3_iff_midpoint`)**: Harmonic extension of boundary data
   $\mathbf{y} \in C^0(G|_U; \mathcal{F})$ to $G$, unconditional existence via Dirichlet energy
   minimization, uniqueness iff $H^0(G, G|_U; \mathcal{F}) = 0$, and the 3-vertex path graph
   midpoint formula $b = (a + c) / 2$.

## Main declarations

- `Papers.«arxiv-2512.24886».CellularSheaf`, `Papers.«arxiv-2512.24886».C0`,
  `Papers.«arxiv-2512.24886».C1`, `Papers.«arxiv-2512.24886».constantSheaf`
- `Papers.«arxiv-2512.24886».IsLocalSection`, `Papers.«arxiv-2512.24886».IsGlobalSection`,
  `Papers.«arxiv-2512.24886».globalSectionSubmodule`,
  `Papers.«arxiv-2512.24886».isGlobalSection_constantSheaf_iff_consensus`
- `Papers.«arxiv-2512.24886».coboundary`, `Papers.«arxiv-2512.24886».sheafLaplacian`,
  `Papers.«arxiv-2512.24886».sheafLaplacian_apply`,
  `Papers.«arxiv-2512.24886».H0`, `Papers.«arxiv-2512.24886».H1`,
  `Papers.«arxiv-2512.24886».H0_eq_globalSectionSubmodule`,
  `Papers.«arxiv-2512.24886».ker_coboundary_eq_ker_sheafLaplacian`
- `Papers.«arxiv-2512.24886».relativeC0`, `Papers.«arxiv-2512.24886».relativeH0`,
  `Papers.«arxiv-2512.24886».sheafLaplacian_constantSheaf_apply`,
  `Papers.«arxiv-2512.24886».relativeH0_constantSheaf_eq_bot`
- `Papers.«arxiv-2512.24886».IsHarmonicExtension`,
  `Papers.«arxiv-2512.24886».exists_isHarmonicExtension`,
  `Papers.«arxiv-2512.24886».isHarmonicExtension_iff_dirichletEnergy_le`,
  `Papers.«arxiv-2512.24886».existsUnique_isHarmonicExtension_iff_relativeH0_eq_bot`,
  `Papers.«arxiv-2512.24886».isHarmonicExtension_path3_iff_midpoint`
-/

@[expose] public section

namespace Papers.arxiv_2512_24886

open Finset Function SimpleGraph
open scoped BigOperators RealInnerProductSpace Sym2

private lemma sym2_mk_out {V : Type*} (e : Sym2 V) : s((Quot.out e).1, (Quot.out e).2) = e := by
  simpa only [Prod.mk.eta] using Quot.out_eq e

/-- Finite-type instance on any subset `s : Set V` of a finite vertex type `V`. -/
noncomputable local instance (priority := low) instFintypeSetSubtype
    {V : Type*} [Fintype V] (s : Set V) : Fintype s :=
  Fintype.ofFinite s

/-! ### 1. Definition 1: Cellular Sheaves and Cochain Spaces -/

/-- **Definition 1 (`\label{def:cellular-sheaf}`)**: A (weighted) cellular sheaf $\mathcal{F}$ over
a vertex type $V$ assigns to each vertex $i \in V$ a finite-dimensional real inner product space
$\mathcal{F}(i)$ (`VertexStalk i`), to each undirected edge $e \in \mathrm{Sym2}(V)$ a
finite-dimensional real inner product space $\mathcal{F}(e)$ (`EdgeStalk e`), and for each vertex
$i$ and incident edge $e$ a linear restriction map
$\mathcal{F}_{i \trianglelefteqslant e} : \mathcal{F}(i) \to \mathcal{F}(e)$ (`res i e`). -/
structure CellularSheaf (V : Type*) where
  /-- The vertex stalk $\mathcal{F}(i)$ at vertex $i \in V$. -/
  VertexStalk : V → Type*
  /-- The edge stalk $\mathcal{F}(e)$ at undirected edge $e \in \mathrm{Sym2}(V)$. -/
  EdgeStalk : Sym2 V → Type*
  [normedVertex : ∀ i, NormedAddCommGroup (VertexStalk i)]
  [innerVertex : ∀ i, InnerProductSpace ℝ (VertexStalk i)]
  [finiteVertex : ∀ i, FiniteDimensional ℝ (VertexStalk i)]
  [normedEdge : ∀ e, NormedAddCommGroup (EdgeStalk e)]
  [innerEdge : ∀ e, InnerProductSpace ℝ (EdgeStalk e)]
  [finiteEdge : ∀ e, FiniteDimensional ℝ (EdgeStalk e)]
  /-- The linear restriction map $\mathcal{F}_{i \trianglelefteqslant e} :
  \mathcal{F}(i) \to \mathcal{F}(e)$. -/
  res : ∀ (i : V) (e : Sym2 V), VertexStalk i →ₗ[ℝ] EdgeStalk e

/-- Normed additive commutative group instance on vertex stalks $\mathcal{F}(i)$. -/
instance instNormedAddCommGroupVertexStalk {V : Type*} (F : CellularSheaf V) (i : V) :
    NormedAddCommGroup (F.VertexStalk i) :=
  F.normedVertex i

/-- Real inner product space instance on vertex stalks $\mathcal{F}(i)$. -/
instance instInnerProductSpaceVertexStalk {V : Type*} (F : CellularSheaf V) (i : V) :
    InnerProductSpace ℝ (F.VertexStalk i) :=
  F.innerVertex i

/-- Finite-dimensionality instance on vertex stalks $\mathcal{F}(i)$. -/
instance instFiniteDimensionalVertexStalk {V : Type*} (F : CellularSheaf V) (i : V) :
    FiniteDimensional ℝ (F.VertexStalk i) :=
  F.finiteVertex i

/-- Normed additive commutative group instance on edge stalks $\mathcal{F}(e)$. -/
instance instNormedAddCommGroupEdgeStalk {V : Type*} (F : CellularSheaf V) (e : Sym2 V) :
    NormedAddCommGroup (F.EdgeStalk e) :=
  F.normedEdge e

/-- Real inner product space instance on edge stalks $\mathcal{F}(e)$. -/
instance instInnerProductSpaceEdgeStalk {V : Type*} (F : CellularSheaf V) (e : Sym2 V) :
    InnerProductSpace ℝ (F.EdgeStalk e) :=
  F.innerEdge e

/-- Finite-dimensionality instance on edge stalks $\mathcal{F}(e)$. -/
instance instFiniteDimensionalEdgeStalk {V : Type*} (F : CellularSheaf V) (e : Sym2 V) :
    FiniteDimensional ℝ (F.EdgeStalk e) :=
  F.finiteEdge e

/-- Pullback (restriction) of a cellular sheaf $\mathcal{F}$ along a vertex map $\varphi : W \to V$.
When $\varphi$ is a subgraph inclusion $U \hookrightarrow V$, this produces the subsheaf
$\mathcal{F}|_{G|_U}$. -/
abbrev CellularSheaf.pullback {V W : Type*} (F : CellularSheaf V) (φ : W → V) :
    CellularSheaf W where
  VertexStalk w := F.VertexStalk (φ w)
  EdgeStalk e := F.EdgeStalk (Sym2.map φ e)
  res w e := F.res (φ w) (Sym2.map φ e)

/-- Canonical cellular sheaf on $V$ with Euclidean vertex stalks $\mathcal{F}(i) = \mathbb{R}^{n_i}$
and Euclidean edge stalks $\mathcal{F}(e) = \mathbb{R}^{m_e}$. -/
noncomputable abbrev euclideanSheaf {V : Type*} (n : V → ℕ) (m : Sym2 V → ℕ)
    (res : ∀ (i : V) (e : Sym2 V),
      EuclideanSpace ℝ (Fin (n i)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m e))) :
    CellularSheaf V where
  VertexStalk i := EuclideanSpace ℝ (Fin (n i))
  EdgeStalk e := EuclideanSpace ℝ (Fin (m e))
  res := res

/-- **Example 1 (Constant Sheaf $\underline{\mathbb{R}}^k$)**: assigns $\mathbb{R}^k$ as every
vertex and edge stalk, with identity restriction maps
$\underline{\mathbb{R}}^k_{i \trianglelefteqslant ij} = I_k$. -/
noncomputable abbrev constantSheaf (V : Type*) (k : ℕ) : CellularSheaf V where
  VertexStalk _ := EuclideanSpace ℝ (Fin k)
  EdgeStalk _ := EuclideanSpace ℝ (Fin k)
  res _ _ := LinearMap.id

@[simp]
theorem constantSheaf_res (V : Type*) (k : ℕ) (i : V) (e : Sym2 V) :
    (constantSheaf V k).res i e = LinearMap.id := rfl

/-- The space of **0-cochains** $C^0(G; \mathcal{F}) \triangleq \bigoplus_{i \in V} \mathcal{F}(i)$,
equipped with the orthogonal direct sum $\ell^2$ inner product. -/
abbrev C0 {V : Type*} (F : CellularSheaf V) : Type _ :=
  PiLp 2 F.VertexStalk

/-- The space of **local 0-cochains** $C^0(G|_U; \mathcal{F}) \triangleq
\bigoplus_{i \in U} \mathcal{F}(i)$ over a vertex subset $U \subseteq V$. -/
abbrev C0Sub {V : Type*} (F : CellularSheaf V) (U : Set V) : Type _ :=
  PiLp 2 (fun i : U ↦ F.VertexStalk i.1)

/-- The space of **1-cochains**
$C^1(G; \mathcal{F}) \triangleq \bigoplus_{ij \in E} \mathcal{F}(ij)$ over the edge set of a graph
$G$, equipped with the orthogonal direct sum $\ell^2$ inner product. -/
abbrev C1 {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) : Type _ :=
  PiLp 2 (fun e : G.edgeSet ↦ F.EdgeStalk e.1)

/-! ### 2. Definition 2 & Example 2: Local and Global Sections -/

/-- **Definition 2 (Local Section)**: A local 0-cochain $\mathbf{x} \in C^0(G|_U; \mathcal{F})$ over
an induced subgraph on $U \subseteq V$ is a *local section* if
$\mathcal{F}_{i \trianglelefteqslant ij} x_i = \mathcal{F}_{j \trianglelefteqslant ij} x_j$ for all
adjacent $i, j \in U$. -/
def IsLocalSection {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) (U : Set V)
    (x : C0Sub F U) : Prop :=
  ∀ i j : U, G.Adj i.1 j.1 →
    F.res i.1 s(i.1, j.1) (WithLp.ofLp x i) = F.res j.1 s(i.1, j.1) (WithLp.ofLp x j)

theorem isLocalSection_def {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) (U : Set V)
    (x : C0Sub F U) :
    IsLocalSection G F U x =
      (∀ i j : U, G.Adj i.1 j.1 →
        F.res i.1 s(i.1, j.1) (WithLp.ofLp x i) = F.res j.1 s(i.1, j.1) (WithLp.ofLp x j)) := rfl

@[simp, grind =]
theorem isLocalSection_iff {V : Type*} {G : SimpleGraph V} {F : CellularSheaf V} {U : Set V}
    {x : C0Sub F U} :
    IsLocalSection G F U x ↔
      ∀ i j : U, G.Adj i.1 j.1 →
        F.res i.1 s(i.1, j.1) (WithLp.ofLp x i) = F.res j.1 s(i.1, j.1) (WithLp.ofLp x j) :=
  Iff.rfl

/-- The vector subspace $\Gamma(G|_U; \mathcal{F}) \subseteq C^0(G|_U; \mathcal{F})$ of local
sections over $U \subseteq V$. -/
def localSectionSubmodule {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) (U : Set V) :
    Submodule ℝ (C0Sub F U) where
  carrier := {x | IsLocalSection G F U x}
  zero_mem' i j _ := by simp
  add_mem' {x y} hx hy i j hij := by
    simp only [WithLp.ofLp_add, Pi.add_apply, map_add, hx i j hij, hy i j hij]
  smul_mem' c {x} hx i j hij := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul, hx i j hij]

@[simp]
theorem mem_localSectionSubmodule_iff {V : Type*} {G : SimpleGraph V} {F : CellularSheaf V}
    {U : Set V} {x : C0Sub F U} :
    x ∈ localSectionSubmodule G F U ↔ IsLocalSection G F U x := Iff.rfl

/-- **Definition 2 (Global Section)**: A 0-cochain $\mathbf{x} \in C^0(G; \mathcal{F})$ is a
*global section* of $\mathcal{F}$ over $G$ if
$\mathcal{F}_{i \trianglelefteqslant ij} x_i = \mathcal{F}_{j \trianglelefteqslant ij} x_j$ for all
$ij \in E$. -/
def IsGlobalSection {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) (x : C0 F) : Prop :=
  ∀ i j : V, G.Adj i j →
    F.res i s(i, j) (WithLp.ofLp x i) = F.res j s(i, j) (WithLp.ofLp x j)

theorem isGlobalSection_def {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) (x : C0 F) :
    IsGlobalSection G F x =
      (∀ i j : V, G.Adj i j →
        F.res i s(i, j) (WithLp.ofLp x i) = F.res j s(i, j) (WithLp.ofLp x j)) := rfl

@[simp, grind =]
theorem isGlobalSection_iff {V : Type*} {G : SimpleGraph V} {F : CellularSheaf V} {x : C0 F} :
    IsGlobalSection G F x ↔
      ∀ i j : V, G.Adj i j →
        F.res i s(i, j) (WithLp.ofLp x i) = F.res j s(i, j) (WithLp.ofLp x j) :=
  Iff.rfl

/-- The vector subspace $\Gamma(G; \mathcal{F}) \subseteq C^0(G; \mathcal{F})$ of global sections of
$\mathcal{F}$ over $G$. -/
def globalSectionSubmodule {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) :
    Submodule ℝ (C0 F) where
  carrier := {x | IsGlobalSection G F x}
  zero_mem' i j _ := by simp
  add_mem' {x y} hx hy i j hij := by
    simp only [WithLp.ofLp_add, Pi.add_apply, map_add, hx i j hij, hy i j hij]
  smul_mem' c {x} hx i j hij := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul, hx i j hij]

@[simp]
theorem mem_globalSectionSubmodule_iff {V : Type*} {G : SimpleGraph V} {F : CellularSheaf V}
    {x : C0 F} :
    x ∈ globalSectionSubmodule G F ↔ IsGlobalSection G F x := Iff.rfl

/-- **Example 2**: On the constant sheaf $\underline{\mathbb{R}}^k$ over a connected graph $G$,
global sections correspond to consensus vectors (assigning the same vector to every vertex). -/
theorem isGlobalSection_constantSheaf_iff_consensus {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (k : ℕ) (x : C0 (constantSheaf V k)) :
    IsGlobalSection G (constantSheaf V k) x ↔
      ∃ v : EuclideanSpace ℝ (Fin k), ∀ i : V, WithLp.ofLp x i = v := by
  constructor
  · intro hx
    obtain ⟨i₀⟩ := hG.nonempty
    refine ⟨WithLp.ofLp x i₀, fun i ↦ ?_⟩
    obtain ⟨w⟩ := hG i i₀
    induction w with
    | nil => rfl
    | @cons u v _ huv _ ih =>
      have hstep : WithLp.ofLp x u = WithLp.ofLp x v := hx u v huv
      exact hstep.trans ih
  · rintro ⟨v, hv⟩ i j _
    change WithLp.ofLp x i = WithLp.ofLp x j
    rw [hv i, hv j]

/-! ### 3. Definition 3: Coboundary Operator, Sheaf Laplacian, and Sheaf Cohomology -/

/-- **Definition 3 (Coboundary Operator)**: The linear map
$\delta_{\mathcal{F}} : C^0(G; \mathcal{F}) \to C^1(G; \mathcal{F})$ defined on each edge
$e = ij \in E$ by
$(\delta_{\mathcal{F}} \mathbf{x})_{ij} = \mathcal{F}_{i \trianglelefteqslant ij}(x_i) -
\mathcal{F}_{j \trianglelefteqslant ij}(x_j)$ (using the canonical endpoint ordering
`Quot.out e.1`). -/
noncomputable def coboundary {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) :
    C0 F →ₗ[ℝ] C1 G F where
  toFun x := WithLp.toLp 2 fun e : G.edgeSet ↦
    F.res (Quot.out e.1).1 e.1 (WithLp.ofLp x (Quot.out e.1).1) -
      F.res (Quot.out e.1).2 e.1 (WithLp.ofLp x (Quot.out e.1).2)
  map_add' x y := by
    ext e
    simp only [WithLp.ofLp_add, Pi.add_apply, map_add, sub_add_sub_comm]
  map_smul' c x := by
    ext e
    simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub]

@[simp]
theorem coboundary_apply {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) (x : C0 F)
    (e : G.edgeSet) :
    WithLp.ofLp (coboundary G F x) e =
      F.res (Quot.out e.1).1 e.1 (WithLp.ofLp x (Quot.out e.1).1) -
        F.res (Quot.out e.1).2 e.1 (WithLp.ofLp x (Quot.out e.1).2) := rfl

/-- **Definition 3 (Sheaf Laplacian)**: The linear operator
$L_{\mathcal{F}} : C^0(G; \mathcal{F}) \to C^0(G; \mathcal{F})$ defined by
$L_{\mathcal{F}} \triangleq \delta_{\mathcal{F}}^\top \delta_{\mathcal{F}}$. -/
noncomputable def sheafLaplacian {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : CellularSheaf V) : C0 F →ₗ[ℝ] C0 F :=
  (LinearMap.adjoint (coboundary G F)).comp (coboundary G F)

theorem sheafLaplacian_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : CellularSheaf V) :
    sheafLaplacian G F = (LinearMap.adjoint (coboundary G F)).comp (coboundary G F) := rfl

/-- Fundamental inner-product identity
$\langle \mathbf{y}, L_{\mathcal{F}} \mathbf{x} \rangle =
\langle \delta_{\mathcal{F}} \mathbf{y}, \delta_{\mathcal{F}} \mathbf{x} \rangle$. -/
theorem inner_sheafLaplacian_eq_inner_coboundary {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : CellularSheaf V) (y x : C0 F) :
    ⟪y, sheafLaplacian G F x⟫ = ⟪coboundary G F y, coboundary G F x⟫ := by
  rw [sheafLaplacian_def, LinearMap.comp_apply, LinearMap.adjoint_inner_right]

/-- The sheaf Laplacian $L_{\mathcal{F}}$ is self-adjoint (symmetric). -/
theorem isSymmetric_sheafLaplacian {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : CellularSheaf V) : (sheafLaplacian G F).IsSymmetric := by
  intro x y
  calc ⟪sheafLaplacian G F x, y⟫
      = ⟪y, sheafLaplacian G F x⟫ := real_inner_comm _ _
    _ = ⟪coboundary G F y, coboundary G F x⟫ := inner_sheafLaplacian_eq_inner_coboundary G F y x
    _ = ⟪coboundary G F x, coboundary G F y⟫ := real_inner_comm _ _
    _ = ⟪x, sheafLaplacian G F y⟫ := (inner_sheafLaplacian_eq_inner_coboundary G F x y).symm

@[simp]
theorem adjoint_sheafLaplacian {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : CellularSheaf V) :
    LinearMap.adjoint (sheafLaplacian G F) = sheafLaplacian G F := by
  rw [sheafLaplacian_def, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]

/-- The sheaf Laplacian $L_{\mathcal{F}}$ is positive semi-definite:
$\langle \mathbf{x}, L_{\mathcal{F}} \mathbf{x} \rangle = \|\delta_{\mathcal{F}} \mathbf{x}\|^2
\ge 0$. -/
theorem inner_sheafLaplacian_self_eq_norm_sq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : CellularSheaf V) (x : C0 F) :
    ⟪x, sheafLaplacian G F x⟫ = ‖coboundary G F x‖ ^ 2 := by
  rw [inner_sheafLaplacian_eq_inner_coboundary, real_inner_self_eq_norm_sq]

theorem inner_sheafLaplacian_self_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : CellularSheaf V) (x : C0 F) :
    0 ≤ ⟪x, sheafLaplacian G F x⟫ := by
  rw [inner_sheafLaplacian_self_eq_norm_sq]
  positivity

private lemma sum_neighborFinset_eq_sum_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → V → ℝ) :
    (∑ i : V, ∑ j ∈ G.neighborFinset i, g i j) =
      ∑ p ∈ univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), g p.1 p.2 := by
  rw [sum_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [SimpleGraph.mem_neighborFinset]

/-- Double-sum to edge-sum identity on a finite simple graph: for any function
$f : \mathrm{Sym2}(V) \to \mathbb{R}$,
$\sum_{i \in V} \sum_{j \in N_i} f(s(i, j)) = 2 \sum_{e \in E} f(e)$. -/
private lemma sum_neighborFinset_sym2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℝ) :
    (∑ i : V, ∑ j ∈ G.neighborFinset i, f s(i, j)) =
      2 * ∑ e : G.edgeSet, f e.1 := by
  classical
  let S : Finset (V × V) := univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  rw [sum_neighborFinset_eq_sum_filter G (fun i j ↦ f s(i, j))]
  have hmaps : ∀ p ∈ S, s(p.1, p.2) ∈ G.edgeFinset := by
    intro p hp
    simp only [S, mem_filter, mem_univ, true_and] at hp
    rwa [mem_edgeFinset, mem_edgeSet]
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hedge : (∑ e : G.edgeSet, f e.1) = ∑ e ∈ G.edgeFinset, f e := by
    simpa [mem_edgeFinset] using (Finset.sum_subtype G.edgeFinset (fun _ ↦ mem_edgeFinset) f).symm
  rw [hedge, mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  have he' : e ∈ G.edgeSet := mem_edgeFinset.mp he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he'
    have hne : a ≠ b := G.ne_of_adj hab
    have hfib : S.filter (fun p : V × V ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [S, mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert, mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hpair_ne : (a, b) ≠ (b, a) := fun h ↦ hne (Prod.mk.inj h).1
    rw [hfib, sum_pair hpair_ne]
    dsimp
    rw [Sym2.eq_swap, two_mul]

/-- The edgewise inner product
$\langle \mathcal{F}_{i \trianglelefteqslant e} y_i - \mathcal{F}_{j \trianglelefteqslant e} y_j,
\mathcal{F}_{i \trianglelefteqslant e} x_i - \mathcal{F}_{j \trianglelefteqslant e} x_j \rangle$
is invariant under swapping $(i, j) \leftrightarrow (j, i)$. -/
private lemma edge_inner_swap {V : Type*} (F : CellularSheaf V) (y x : C0 F) (i j : V) :
    ⟪F.res i s(i, j) (WithLp.ofLp y i) - F.res j s(i, j) (WithLp.ofLp y j),
      F.res i s(i, j) (WithLp.ofLp x i) - F.res j s(i, j) (WithLp.ofLp x j)⟫ =
    ⟪F.res j s(j, i) (WithLp.ofLp y j) - F.res i s(j, i) (WithLp.ofLp y i),
      F.res j s(j, i) (WithLp.ofLp x j) - F.res i s(j, i) (WithLp.ofLp x i)⟫ := by
  have hswap : ∀ e : Sym2 V,
      ⟪F.res i e (WithLp.ofLp y i) - F.res j e (WithLp.ofLp y j),
        F.res i e (WithLp.ofLp x i) - F.res j e (WithLp.ofLp x j)⟫ =
      ⟪F.res j e (WithLp.ofLp y j) - F.res i e (WithLp.ofLp y i),
        F.res j e (WithLp.ofLp x j) - F.res i e (WithLp.ofLp x i)⟫ := fun e ↦ by
    rw [← neg_sub (F.res i e (WithLp.ofLp y i)), ← neg_sub (F.res i e (WithLp.ofLp x i)),
      inner_neg_neg]
  rw [hswap s(i, j), Sym2.eq_swap]

/-- **Vertexwise Action of the Sheaf Laplacian** (Section II, display equation after Definition 3):
$$(L_{\mathcal{F}} \mathbf{x})_i = \sum_{j \in N_i} \mathcal{F}_{i \trianglelefteqslant ij}^\top
\bigl(\mathcal{F}_{i \trianglelefteqslant ij}(x_i) -
\mathcal{F}_{j \trianglelefteqslant ij}(x_j)\bigr).$$ -/
theorem sheafLaplacian_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : CellularSheaf V) (x : C0 F) (i : V) :
    WithLp.ofLp (sheafLaplacian G F x) i =
      ∑ j ∈ G.neighborFinset i,
        LinearMap.adjoint (F.res i s(i, j))
          (F.res i s(i, j) (WithLp.ofLp x i) - F.res j s(i, j) (WithLp.ofLp x j)) := by
  classical
  let rhs : C0 F := WithLp.toLp 2 fun i : V ↦
    ∑ j ∈ G.neighborFinset i,
      LinearMap.adjoint (F.res i s(i, j))
        (F.res i s(i, j) (WithLp.ofLp x i) - F.res j s(i, j) (WithLp.ofLp x j))
  suffices h : sheafLaplacian G F x = rhs by
    exact congrFun (congrArg WithLp.ofLp h) i
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [inner_sheafLaplacian_eq_inner_coboundary]
  let φ : Sym2 V → ℝ := fun e ↦
    ⟪F.res (Quot.out e).1 e (WithLp.ofLp y (Quot.out e).1) -
        F.res (Quot.out e).2 e (WithLp.ofLp y (Quot.out e).2),
      F.res (Quot.out e).1 e (WithLp.ofLp x (Quot.out e).1) -
        F.res (Quot.out e).2 e (WithLp.ofLp x (Quot.out e).2)⟫
  have hφ_pair : ∀ u v : V, φ s(u, v) =
      ⟪F.res u s(u, v) (WithLp.ofLp y u) - F.res v s(u, v) (WithLp.ofLp y v),
        F.res u s(u, v) (WithLp.ofLp x u) - F.res v s(u, v) (WithLp.ofLp x v)⟫ := by
    intro u v
    have hout : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := sym2_mk_out s(u, v)
    rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp [φ]; rw [h1, h2]
    · dsimp [φ]; rw [h1, h2]
      have hsw := edge_inner_swap F y x v u
      rwa [Sym2.eq_swap (a := v) (b := u)] at hsw
  have hL : 2 * ⟪coboundary G F y, coboundary G F x⟫ =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, φ s(u, v) := by
    have hinner : ⟪coboundary G F y, coboundary G F x⟫ = ∑ e : G.edgeSet, φ e.1 := by
      rw [PiLp.inner_apply]
      rfl
    rw [hinner]
    exact (sum_neighborFinset_sym2 G φ).symm
  have hR : (∑ u : V, ∑ v ∈ G.neighborFinset u, φ s(u, v)) = 2 * ⟪y, rhs⟫ := by
    have hsplit : (∑ u : V, ∑ v ∈ G.neighborFinset u, φ s(u, v)) =
        (∑ u : V, ∑ v ∈ G.neighborFinset u,
          ⟪F.res u s(u, v) (WithLp.ofLp y u),
            F.res u s(u, v) (WithLp.ofLp x u) - F.res v s(u, v) (WithLp.ofLp x v)⟫) +
        (∑ u : V, ∑ v ∈ G.neighborFinset u,
          ⟪F.res v s(u, v) (WithLp.ofLp y v),
            F.res v s(u, v) (WithLp.ofLp x v) - F.res u s(u, v) (WithLp.ofLp x u)⟫) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [hφ_pair, inner_sub_left, ← neg_sub (F.res u s(u, v) (WithLp.ofLp x u)),
        inner_neg_right, sub_eq_add_neg]
    have hswap_sum :
        (∑ u : V, ∑ v ∈ G.neighborFinset u,
          ⟪F.res v s(u, v) (WithLp.ofLp y v),
            F.res v s(u, v) (WithLp.ofLp x v) - F.res u s(u, v) (WithLp.ofLp x u)⟫) =
        (∑ u : V, ∑ v ∈ G.neighborFinset u,
          ⟪F.res u s(u, v) (WithLp.ofLp y u),
            F.res u s(u, v) (WithLp.ofLp x u) - F.res v s(u, v) (WithLp.ofLp x v)⟫) := by
      rw [sum_neighborFinset_eq_sum_filter G, sum_neighborFinset_eq_sum_filter G]
      refine sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.symm
      · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        simpa [Prod.mk.injEq, and_comm] using h
      · rintro ⟨u, v⟩ hp
        refine ⟨(v, u), ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.symm
      · rintro ⟨u, v⟩ _
        exact congrArg (fun e : Sym2 V ↦
          ⟪F.res v e (WithLp.ofLp y v),
            F.res v e (WithLp.ofLp x v) - F.res u e (WithLp.ofLp x u)⟫)
          (@Sym2.eq_swap V u v)
    rw [hsplit, hswap_sum, ← two_mul]
    congr 1
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun u _ ↦ ?_
    dsimp [rhs]
    rw [inner_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [LinearMap.adjoint_inner_right]
  linarith

/-- The $(i, j)$ block $L_{i, j} : \mathcal{F}(j) \to \mathcal{F}(i)$ of the sheaf Laplacian:
$L_{i, i} = \sum_{k \in N_i} \mathcal{F}_{i \trianglelefteqslant ik}^\top
\mathcal{F}_{i \trianglelefteqslant ik}$, and for $i \neq j$,
$L_{i, j} = -\mathcal{F}_{i \trianglelefteqslant ij}^\top \mathcal{F}_{j \trianglelefteqslant ij}$
when $ij \in E$ and $0$ otherwise. -/
noncomputable def sheafLaplacianBlock {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : CellularSheaf V) (i j : V) :
    F.VertexStalk j →ₗ[ℝ] F.VertexStalk i :=
  if h : i = j then
    h ▸ ∑ k ∈ G.neighborFinset i, (LinearMap.adjoint (F.res i s(i, k))).comp (F.res i s(i, k))
  else if G.Adj i j then
    -(LinearMap.adjoint (F.res i s(i, j))).comp (F.res j s(i, j))
  else 0

theorem sheafLaplacianBlock_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : CellularSheaf V) (i : V) :
    sheafLaplacianBlock G F i i =
      ∑ k ∈ G.neighborFinset i, (LinearMap.adjoint (F.res i s(i, k))).comp (F.res i s(i, k)) := by
  simp [sheafLaplacianBlock]

theorem sheafLaplacianBlock_offDiag_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : CellularSheaf V) {i j : V} (hij : G.Adj i j) :
    sheafLaplacianBlock G F i j =
      -(LinearMap.adjoint (F.res i s(i, j))).comp (F.res j s(i, j)) := by
  simp [sheafLaplacianBlock, G.ne_of_adj hij, hij]

theorem sheafLaplacianBlock_offDiag_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : CellularSheaf V) {i j : V}
    (hne : i ≠ j) (hij : ¬ G.Adj i j) :
    sheafLaplacianBlock G F i j = 0 := by
  simp [sheafLaplacianBlock, hne, hij]

/-- Block-matrix expansion of the sheaf Laplacian:
$(L_{\mathcal{F}} \mathbf{x})_i = \sum_{j \in V} L_{i, j} x_j$. -/
theorem sheafLaplacian_eq_sum_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : CellularSheaf V) (x : C0 F) (i : V) :
    WithLp.ofLp (sheafLaplacian G F x) i =
      ∑ j : V, sheafLaplacianBlock G F i j (WithLp.ofLp x j) := by
  rw [sheafLaplacian_apply]
  rw [← add_sum_erase _ _ (mem_univ i), sheafLaplacianBlock_diag, LinearMap.sum_apply]
  have herase :
      (∑ j ∈ univ.erase i, sheafLaplacianBlock G F i j (WithLp.ofLp x j)) =
      ∑ j ∈ G.neighborFinset i,
        -(LinearMap.adjoint (F.res i s(i, j)) (F.res j s(i, j) (WithLp.ofLp x j))) := by
    have hsub : G.neighborFinset i ⊆ univ.erase i := fun j hj ↦ by
      have hadj : G.Adj i j := by simpa only [SimpleGraph.mem_neighborFinset] using hj
      exact mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, mem_univ j⟩
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hadj : G.Adj i j := by simpa only [SimpleGraph.mem_neighborFinset] using hj
      rw [sheafLaplacianBlock_offDiag_of_adj G F hadj, LinearMap.neg_apply, LinearMap.comp_apply]
    · intro j hj hjnot
      have hne : i ≠ j := (mem_erase.mp hj).1.symm
      have hna : ¬ G.Adj i j := fun h ↦
        hjnot (by simpa only [SimpleGraph.mem_neighborFinset] using h)
      rw [sheafLaplacianBlock_offDiag_of_not_adj G F hne hna, LinearMap.zero_apply]
  rw [herase, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.comp_apply, ← sub_eq_add_neg, ← map_sub]

/-- **Degree-0 Sheaf Cohomology**:
$H^0(G; \mathcal{F}) \triangleq \ker \delta_{\mathcal{F}} \subseteq C^0(G; \mathcal{F})$. -/
noncomputable def H0 {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) :
    Submodule ℝ (C0 F) :=
  LinearMap.ker (coboundary G F)

theorem H0_def {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) :
    H0 G F = LinearMap.ker (coboundary G F) := rfl

/-- **Degree-1 Sheaf Cohomology**:
$H^1(G; \mathcal{F}) \triangleq C^1(G; \mathcal{F}) / \mathrm{im} \delta_{\mathcal{F}}$. -/
abbrev H1 {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) : Type _ :=
  C1 G F ⧸ LinearMap.range (coboundary G F)

/-- **Equivalence of degree-0 cohomology and global sections**:
$H^0(G; \mathcal{F}) = \Gamma(G; \mathcal{F})$. -/
theorem H0_eq_globalSectionSubmodule {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V) :
    H0 G F = globalSectionSubmodule G F := by
  ext x
  simp only [H0, LinearMap.mem_ker, mem_globalSectionSubmodule_iff, isGlobalSection_iff]
  constructor
  · intro hx i j hij
    let e : G.edgeSet := ⟨s(i, j), G.mem_edgeSet.mpr hij⟩
    have he0 : WithLp.ofLp (coboundary G F x) e = 0 := by
      rw [hx]; rfl
    rw [coboundary_apply, sub_eq_zero] at he0
    dsimp [e] at he0
    have hout : s((Quot.out s(i, j)).1, (Quot.out s(i, j)).2) = s(i, j) := sym2_mk_out s(i, j)
    rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at he0; exact he0
    · rw [h1, h2] at he0; exact he0.symm
  · intro hx
    ext e
    simp only [coboundary_apply, WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero]
    have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := sym2_mk_out e.1
    have hadj : G.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
      rw [← G.mem_edgeSet, hout]
      exact e.2
    have h1 : ∀ s : Sym2 V, s((Quot.out e.1).1, (Quot.out e.1).2) = s →
        F.res (Quot.out e.1).1 s (WithLp.ofLp x (Quot.out e.1).1) =
          F.res (Quot.out e.1).2 s (WithLp.ofLp x (Quot.out e.1).2) := by
      rintro _ rfl
      exact hx _ _ hadj
    exact h1 e.1 hout

/-- **Equivalence of coboundary and sheaf-Laplacian kernels**:
$\ker \delta_{\mathcal{F}} = \ker L_{\mathcal{F}}$. -/
theorem ker_coboundary_eq_ker_sheafLaplacian {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : CellularSheaf V) :
    LinearMap.ker (coboundary G F) = LinearMap.ker (sheafLaplacian G F) := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    rw [sheafLaplacian_def, LinearMap.comp_apply, hx, map_zero]
  · intro hx
    have h0 : ‖coboundary G F x‖ ^ 2 = 0 := by
      rw [← inner_sheafLaplacian_self_eq_norm_sq, hx, inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-! ### 4. Relative Cochains, Degree-0 Relative Cohomology, and Example 3 -/

/-- The space of **relative 0-cochains**
$C^0(G, G|_U; \mathcal{F}) \triangleq \bigoplus_{i \in V \setminus U} \mathcal{F}(i)$ for a vertex
subset $U \subseteq V$. -/
abbrev relativeC0 {V : Type*} (F : CellularSheaf V) (U : Set V) : Type _ :=
  C0Sub F Uᶜ

/-- Canonical isometric extension-by-zero embedding
$\iota_{V \setminus U} : C^0(G, G|_U; \mathcal{F}) \hookrightarrow C^0(G; \mathcal{F})$. -/
noncomputable def extendZeroFromCompl {V : Type*} (F : CellularSheaf V) (U : Set V) :
    relativeC0 F U →ₗ[ℝ] C0 F where
  toFun q := by
    classical
    exact WithLp.toLp 2 fun i : V ↦
      if hi : i ∈ U then 0 else WithLp.ofLp q ⟨i, hi⟩
  map_add' q₁ q₂ := by
    classical
    ext i
    change (if hi : i ∈ U then (0 : F.VertexStalk i)
        else WithLp.ofLp q₁ ⟨i, hi⟩ + WithLp.ofLp q₂ ⟨i, hi⟩) =
      (if hi : i ∈ U then 0 else WithLp.ofLp q₁ ⟨i, hi⟩) +
      (if hi : i ∈ U then 0 else WithLp.ofLp q₂ ⟨i, hi⟩)
    split_ifs <;> simp
  map_smul' c q := by
    classical
    ext i
    change (if hi : i ∈ U then (0 : F.VertexStalk i) else c • WithLp.ofLp q ⟨i, hi⟩) =
      c • (if hi : i ∈ U then 0 else WithLp.ofLp q ⟨i, hi⟩)
    split_ifs <;> simp

@[simp]
theorem extendZeroFromCompl_apply_of_mem {V : Type*} (F : CellularSheaf V) (U : Set V)
    (q : relativeC0 F U) {i : V} (hi : i ∈ U) :
    WithLp.ofLp (extendZeroFromCompl F U q) i = 0 := by
  classical
  change (if h : i ∈ U then (0 : F.VertexStalk i) else WithLp.ofLp q ⟨i, h⟩) = 0
  split_ifs
  rfl

@[simp]
theorem extendZeroFromCompl_apply_of_notMem {V : Type*} (F : CellularSheaf V) (U : Set V)
    (q : relativeC0 F U) {i : V} (hi : i ∉ U) :
    WithLp.ofLp (extendZeroFromCompl F U q) i = WithLp.ofLp q ⟨i, hi⟩ := by
  classical
  change (if h : i ∈ U then (0 : F.VertexStalk i) else WithLp.ofLp q ⟨i, h⟩) =
    WithLp.ofLp q ⟨i, hi⟩
  split_ifs
  rfl

theorem extendZeroFromCompl_injective {V : Type*} (F : CellularSheaf V) (U : Set V) :
    Function.Injective (extendZeroFromCompl F U) := by
  intro q₁ q₂ h
  refine PiLp.ext fun ⟨i, hi⟩ ↦ ?_
  have hi' := congrFun (congrArg WithLp.ofLp h) i
  rwa [extendZeroFromCompl_apply_of_notMem F U q₁ hi,
    extendZeroFromCompl_apply_of_notMem F U q₂ hi] at hi'

/-- The **restricted coboundary operator**
$\delta|_{C^0(G, G|_U; \mathcal{F})} : C^0(G, G|_U; \mathcal{F}) \to C^1(G; \mathcal{F})$. -/
noncomputable def relativeCoboundary {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V)
    (U : Set V) : relativeC0 F U →ₗ[ℝ] C1 G F :=
  (coboundary G F).comp (extendZeroFromCompl F U)

/-- **Degree-0 Relative Cohomology**:
$H^0(G, G|_U; \mathcal{F}) \triangleq \ker \delta|_{C^0(G, G|_U; \mathcal{F})}$. -/
noncomputable def relativeH0 {V : Type*} (G : SimpleGraph V) (F : CellularSheaf V)
    (U : Set V) : Submodule ℝ (relativeC0 F U) :=
  LinearMap.ker (relativeCoboundary G F U)

/-- Characterization of $H^0(G, G|_U; \mathcal{F})$: an element
$\mathbf{q} \in H^0(G, G|_U; \mathcal{F})$ is a global section of $\mathcal{F}$ that vanishes on
$U$. -/
theorem mem_relativeH0_iff_isGlobalSection_extendZero {V : Type*} (G : SimpleGraph V)
    (F : CellularSheaf V) (U : Set V) (q : relativeC0 F U) :
    q ∈ relativeH0 G F U ↔ IsGlobalSection G F (extendZeroFromCompl F U q) := by
  rw [← mem_globalSectionSubmodule_iff, ← H0_eq_globalSectionSubmodule]
  rfl

/-- **Example 3 (Part 1)**: For the constant sheaf $\underline{\mathbb{R}}^k$, the sheaf Laplacian
acts via the combinatorial graph Laplacian $L_G = G.\mathrm{lapMatrix}\ \mathbb{R}$ as
$(L_{\underline{\mathbb{R}}^k} \mathbf{x})_i = \sum_{j \in V} (L_G)_{i, j} x_j$
(realizing $L_{\underline{\mathbb{R}}^k} = L_G \otimes I_k$). -/
theorem sheafLaplacian_constantSheaf_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (x : C0 (constantSheaf V k)) (i : V) :
    WithLp.ofLp (sheafLaplacian G (constantSheaf V k) x) i =
      ∑ j : V, (G.lapMatrix ℝ i j) • WithLp.ofLp x j := by
  rw [sheafLaplacian_apply]
  simp only [LinearMap.adjoint_id, LinearMap.id_apply]
  have h1 : (∑ j ∈ G.neighborFinset i,
      (WithLp.ofLp x i - WithLp.ofLp x j)) =
      (G.degree i : ℝ) • WithLp.ofLp x i -
        ∑ j ∈ G.neighborFinset i, WithLp.ofLp x j := by
    rw [sum_sub_distrib, sum_const, card_neighborFinset_eq_degree, ← Nat.cast_smul_eq_nsmul ℝ]
  have h2 : (∑ j : V, (G.lapMatrix ℝ i j) • WithLp.ofLp x j) =
      (G.degree i : ℝ) • WithLp.ofLp x i -
        ∑ j ∈ G.neighborFinset i, WithLp.ofLp x j := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have hdiag : G.lapMatrix ℝ i i = (G.degree i : ℝ) := by
      simp [lapMatrix, degMatrix, adjMatrix]
    rw [hdiag, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    have hsub : G.neighborFinset i ⊆ univ.erase i := fun j hj ↦ by
      have hadj : G.Adj i j := by simpa only [SimpleGraph.mem_neighborFinset] using hj
      exact mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, mem_univ j⟩
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hadj : G.Adj i j := by simpa only [SimpleGraph.mem_neighborFinset] using hj
      simp [lapMatrix, degMatrix, adjMatrix, G.ne_of_adj hadj, hadj]
    · intro j hj hjnot
      have hne : i ≠ j := (mem_erase.mp hj).1.symm
      have hna : ¬ G.Adj i j := fun h ↦
        hjnot (by simpa only [SimpleGraph.mem_neighborFinset] using h)
      simp [lapMatrix, degMatrix, adjMatrix, hne, hna]
  exact h1.trans h2.symm

/-- **Example 3 (Part 2)**: On a connected graph $G$, for any nonempty vertex subset
$U \subseteq V$, the relative cohomology of the constant sheaf vanishes:
$H^0(G, G|_U; \underline{\mathbb{R}}^k) = 0$. -/
theorem relativeH0_constantSheaf_eq_bot {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (k : ℕ) {U : Set V} (hU : U.Nonempty) :
    relativeH0 G (constantSheaf V k) U = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro q hq
  rw [mem_relativeH0_iff_isGlobalSection_extendZero,
    isGlobalSection_constantSheaf_iff_consensus hG] at hq
  rcases hq with ⟨v, hv⟩
  rcases hU with ⟨u₀, hu₀⟩
  have hv0 : v = 0 := by
    have h0 := hv u₀
    rw [extendZeroFromCompl_apply_of_mem (constantSheaf V k) U q hu₀] at h0
    exact h0.symm
  refine PiLp.ext fun ⟨i, hi⟩ ↦ ?_
  have hi' := hv i
  rw [extendZeroFromCompl_apply_of_notMem (constantSheaf V k) U q hi, hv0] at hi'
  exact hi'

/-! ### 5. Definition 4, Remark 3 & Example 7: Harmonic Extension and Dirichlet Energy -/

/-- Restriction of a 0-cochain $\mathbf{x} \in C^0(G; \mathcal{F})$ to a vertex subset
$U \subseteq V$. -/
def restrictC0 {V : Type*} (F : CellularSheaf V) (U : Set V) : C0 F →ₗ[ℝ] C0Sub F U where
  toFun x := WithLp.toLp 2 fun i : U ↦ WithLp.ofLp x i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem restrictC0_apply {V : Type*} (F : CellularSheaf V) (U : Set V) (x : C0 F) (i : U) :
    WithLp.ofLp (restrictC0 F U x) i = WithLp.ofLp x i.1 := rfl

/-- Extension by zero from $U \subseteq V$ to $C^0(G; \mathcal{F})$. -/
noncomputable def extendZero {V : Type*} (F : CellularSheaf V) (U : Set V) :
    C0Sub F U →ₗ[ℝ] C0 F where
  toFun y := by
    classical
    exact WithLp.toLp 2 fun i : V ↦
      if hi : i ∈ U then WithLp.ofLp y ⟨i, hi⟩ else 0
  map_add' y₁ y₂ := by
    classical
    ext i
    change (if hi : i ∈ U then WithLp.ofLp y₁ ⟨i, hi⟩ + WithLp.ofLp y₂ ⟨i, hi⟩
        else (0 : F.VertexStalk i)) =
      (if hi : i ∈ U then WithLp.ofLp y₁ ⟨i, hi⟩ else 0) +
      (if hi : i ∈ U then WithLp.ofLp y₂ ⟨i, hi⟩ else 0)
    split_ifs <;> simp
  map_smul' c y := by
    classical
    ext i
    change (if hi : i ∈ U then c • WithLp.ofLp y ⟨i, hi⟩ else (0 : F.VertexStalk i)) =
      c • (if hi : i ∈ U then WithLp.ofLp y ⟨i, hi⟩ else 0)
    split_ifs <;> simp

@[simp]
theorem extendZero_apply_of_mem {V : Type*} (F : CellularSheaf V) (U : Set V) (y : C0Sub F U)
    {i : V} (hi : i ∈ U) :
    WithLp.ofLp (extendZero F U y) i = WithLp.ofLp y ⟨i, hi⟩ := by
  classical
  change (if h : i ∈ U then WithLp.ofLp y ⟨i, h⟩ else (0 : F.VertexStalk i)) =
    WithLp.ofLp y ⟨i, hi⟩
  split_ifs
  rfl

@[simp]
theorem extendZero_apply_of_notMem {V : Type*} (F : CellularSheaf V) (U : Set V) (y : C0Sub F U)
    {i : V} (hi : i ∉ U) :
    WithLp.ofLp (extendZero F U y) i = 0 := by
  classical
  change (if h : i ∈ U then WithLp.ofLp y ⟨i, h⟩ else (0 : F.VertexStalk i)) = 0
  split_ifs
  rfl

/-- The adjoint of `extendZeroFromCompl F U` is `restrictC0 F Uᶜ`. -/
theorem adjoint_extendZeroFromCompl {V : Type*} [Fintype V] (F : CellularSheaf V) (U : Set V) :
    LinearMap.adjoint (extendZeroFromCompl F U) = restrictC0 F Uᶜ := by
  refine LinearMap.ext fun x ↦ ext_inner_left ℝ fun q ↦ ?_
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  let emb : (Uᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let s : Finset V := (univ : Finset (Uᶜ : Set V)).map emb
  rw [← sum_subset (subset_univ s)]
  · rw [sum_map]
    refine sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
    dsimp [emb]
    rw [extendZeroFromCompl_apply_of_notMem F U q hi]
  · intro i _ his
    have hi : i ∈ U := by
      by_contra hnot
      exact his (mem_map.mpr ⟨⟨i, hnot⟩, mem_univ _, rfl⟩)
    rw [extendZeroFromCompl_apply_of_mem F U q hi, inner_zero_left]

private lemma inner_restrictC0_compl_sheafLaplacian {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : CellularSheaf V) (U : Set V)
    (x : C0 F) (w : relativeC0 F U) :
    ⟪restrictC0 F Uᶜ (sheafLaplacian G F x), w⟫ =
      ⟪coboundary G F x, relativeCoboundary G F U w⟫ := by
  rw [← adjoint_extendZeroFromCompl,
    LinearMap.adjoint_inner_left (extendZeroFromCompl F U) w (sheafLaplacian G F x),
    real_inner_comm, inner_sheafLaplacian_eq_inner_coboundary, real_inner_comm,
    relativeCoboundary, LinearMap.comp_apply]

/-- **Definition 4 (Harmonic Extension)**: Given a cellular sheaf $\mathcal{F}$ on $G = (V, E)$,
$U \subseteq V$, $W \triangleq V \setminus U$, and $\mathbf{y} \in C^0(G|_U; \mathcal{F})$, a
*harmonic extension* of $\mathbf{y}$ to $G$ is a 0-cochain $\mathbf{x} \in C^0(G; \mathcal{F})$
satisfying $(L_{\mathcal{F}} \mathbf{x})|_W = 0$ and $\mathbf{x}|_U = \mathbf{y}$. -/
def IsHarmonicExtension {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : CellularSheaf V) (U : Set V) (y : C0Sub F U) (x : C0 F) : Prop :=
  restrictC0 F Uᶜ (sheafLaplacian G F x) = 0 ∧ restrictC0 F U x = y

theorem isHarmonicExtension_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : CellularSheaf V) (U : Set V) (y : C0Sub F U) (x : C0 F) :
    IsHarmonicExtension G F U y x =
      (restrictC0 F Uᶜ (sheafLaplacian G F x) = 0 ∧ restrictC0 F U x = y) := rfl

@[simp, grind =]
theorem isHarmonicExtension_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : CellularSheaf V} {U : Set V} {y : C0Sub F U} {x : C0 F} :
    IsHarmonicExtension G F U y x ↔
      restrictC0 F Uᶜ (sheafLaplacian G F x) = 0 ∧ restrictC0 F U x = y := Iff.rfl

/-- **Remark 3 (Dirichlet Energy)**: The sheaf Dirichlet energy
$E(\mathbf{x}) \triangleq \frac{1}{2} \|\delta_{\mathcal{F}} \mathbf{x}\|^2 =
\frac{1}{2} \langle \mathbf{x}, L_{\mathcal{F}} \mathbf{x} \rangle$. -/
noncomputable def dirichletEnergy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : CellularSheaf V) (x : C0 F) : ℝ :=
  (1 / 2 : ℝ) * ‖coboundary G F x‖ ^ 2

theorem dirichletEnergy_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : CellularSheaf V) (x : C0 F) :
    dirichletEnergy G F x = (1 / 2 : ℝ) * ‖coboundary G F x‖ ^ 2 := rfl

private lemma eq_extendZeroFromCompl_of_restrictC0_eq {V : Type*} (F : CellularSheaf V)
    (U : Set V) {z x : C0 F} (h : restrictC0 F U z = restrictC0 F U x) :
    z - x = extendZeroFromCompl F U (restrictC0 F Uᶜ (z - x)) := by
  refine PiLp.ext fun i ↦ ?_
  by_cases hi : i ∈ U
  · have h1 := congrFun (congrArg WithLp.ofLp h) ⟨i, hi⟩
    simp only [restrictC0_apply] at h1
    rw [WithLp.ofLp_sub, Pi.sub_apply, h1, sub_self, extendZeroFromCompl_apply_of_mem F U _ hi]
  · rw [extendZeroFromCompl_apply_of_notMem F U _ hi, restrictC0_apply]

/-- **Remark 3 (Variational Characterization of Harmonic Extension)**: A 0-cochain
$\mathbf{x} \in C^0(G; \mathcal{F})$ is a harmonic extension of
$\mathbf{y} \in C^0(G|_U; \mathcal{F})$ if and only if $\mathbf{x}|_U = \mathbf{y}$ and
$\mathbf{x}$ minimizes the Dirichlet energy $\frac{1}{2} \|\delta_{\mathcal{F}} \mathbf{z}\|^2$
over all $\mathbf{z} \in C^0(G; \mathcal{F})$ satisfying $\mathbf{z}|_U = \mathbf{y}$. -/
theorem isHarmonicExtension_iff_dirichletEnergy_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : CellularSheaf V) (U : Set V) (y : C0Sub F U) (x : C0 F) :
    IsHarmonicExtension G F U y x ↔
      restrictC0 F U x = y ∧
        ∀ z : C0 F, restrictC0 F U z = y → dirichletEnergy G F x ≤ dirichletEnergy G F z := by
  constructor
  · rintro ⟨hW, hU⟩
    refine ⟨hU, fun z hz ↦ ?_⟩
    let w : relativeC0 F U := restrictC0 F Uᶜ (z - x)
    have hzx : z - x = extendZeroFromCompl F U w :=
      eq_extendZeroFromCompl_of_restrictC0_eq F U (hz.trans hU.symm)
    have horth : ⟪coboundary G F x, coboundary G F (z - x)⟫ = 0 := by
      have h1 : coboundary G F (z - x) = relativeCoboundary G F U w := by
        rw [hzx]; rfl
      rw [h1, ← inner_restrictC0_compl_sheafLaplacian, hW, inner_zero_left]
    have hnorm : ‖coboundary G F z‖ ^ 2 =
        ‖coboundary G F x‖ ^ 2 + ‖coboundary G F (z - x)‖ ^ 2 := by
      have hz_split : coboundary G F z = coboundary G F x + coboundary G F (z - x) := by
        rw [← map_add, add_sub_cancel]
      rw [hz_split, norm_add_sq_real, horth, mul_zero, add_zero]
    rw [dirichletEnergy_def, dirichletEnergy_def, hnorm]
    nlinarith [sq_nonneg ‖coboundary G F (z - x)‖]
  · rintro ⟨hU, hmin⟩
    refine ⟨?_, hU⟩
    refine ext_inner_right ℝ fun (q : relativeC0 F U) ↦ ?_
    rw [inner_zero_left, inner_restrictC0_compl_sheafLaplacian]
    by_contra hne
    let a : ℝ := ⟪coboundary G F x, relativeCoboundary G F U q⟫
    have ha : a ≠ 0 := hne
    let b : ℝ := ‖relativeCoboundary G F U q‖ ^ 2
    have hb_pos : 0 < b := by
      by_contra hle
      have hb0 : relativeCoboundary G F U q = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (not_lt.mp hle) (sq_nonneg _)))
      exact ha (by simp [a, hb0])
    let t : ℝ := -(a / b)
    let z : C0 F := x + t • extendZeroFromCompl F U q
    have hzU : restrictC0 F U z = y := by
      rw [← hU]
      refine PiLp.ext fun ⟨i, hi⟩ ↦ ?_
      simp [z, hi]
    have hle := hmin z hzU
    rw [dirichletEnergy_def, dirichletEnergy_def] at hle
    have hz_cob : coboundary G F z = coboundary G F x + t • relativeCoboundary G F U q := by
      simp [z, relativeCoboundary]
    have hsq : ‖coboundary G F z‖ ^ 2 = ‖coboundary G F x‖ ^ 2 - a ^ 2 / b := by
      rw [hz_cob, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      dsimp [a, b, t]
      field_simp [hb_pos.ne']
      ring
    rw [hsq] at hle
    have hpos : 0 < a ^ 2 / b := div_pos (sq_pos_of_ne_zero ha) hb_pos
    linarith

/-- **Existence of Harmonic Extensions** (`\cite[Proposition 4.1]{Hansen.Jakob2019a}`): For any
cellular sheaf $\mathcal{F}$ on $G$, any subset $U \subseteq V$, and any boundary 0-cochain
$\mathbf{y} \in C^0(G|_U; \mathcal{F})$, a harmonic extension $\mathbf{x} \in C^0(G; \mathcal{F})$
of $\mathbf{y}$ to $G$ exists. -/
theorem exists_isHarmonicExtension {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : CellularSheaf V) (U : Set V) (y : C0Sub F U) :
    ∃ x : C0 F, IsHarmonicExtension G F U y x := by
  let S : Submodule ℝ (C1 G F) := LinearMap.range (relativeCoboundary G F U)
  let c₀ : C1 G F := coboundary G F (extendZero F U y)
  let p : C1 G F := S.starProjection c₀
  have hp_mem : (p : C1 G F) ∈ S := S.starProjection_apply_mem c₀
  rcases LinearMap.mem_range.mp hp_mem with ⟨q, hq⟩
  let x : C0 F := extendZero F U y - extendZeroFromCompl F U q
  refine ⟨x, ?_, ?_⟩
  · refine ext_inner_right ℝ fun (w : relativeC0 F U) ↦ ?_
    rw [inner_zero_left, inner_restrictC0_compl_sheafLaplacian]
    have hcob : coboundary G F x = c₀ - p := by
      simp [x, c₀, ← hq, relativeCoboundary]
    rw [hcob]
    have hw_mem : relativeCoboundary G F U w ∈ S := LinearMap.mem_range_self _ w
    have horth := S.sub_starProjection_mem_orthogonal c₀
    rw [Submodule.mem_orthogonal] at horth
    rw [real_inner_comm (relativeCoboundary G F U w) (c₀ - p)]
    exact horth _ hw_mem
  · refine PiLp.ext fun ⟨i, hi⟩ ↦ ?_
    rw [restrictC0_apply, WithLp.ofLp_sub, Pi.sub_apply,
      extendZero_apply_of_mem F U y hi, extendZeroFromCompl_apply_of_mem F U q hi, sub_zero]

/-- **Uniqueness of Harmonic Extensions iff Relative Cohomology Vanishes**
(`\cite[Proposition 4.1]{Hansen.Jakob2019a}`): Every boundary 0-cochain
$\mathbf{y} \in C^0(G|_U; \mathcal{F})$ admits a unique harmonic extension to $G$ if and only if
$H^0(G, G|_U; \mathcal{F}) = 0$. -/
theorem existsUnique_isHarmonicExtension_iff_relativeH0_eq_bot {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : CellularSheaf V) (U : Set V) :
    (∀ y : C0Sub F U, ∃! x : C0 F, IsHarmonicExtension G F U y x) ↔
      relativeH0 G F U = ⊥ := by
  constructor
  · intro huniq
    rw [Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x₀, _, hx₀_uniq⟩ := huniq 0
    have h0 : IsHarmonicExtension G F U 0 0 := by simp [IsHarmonicExtension]
    have hq_harm : IsHarmonicExtension G F U 0 (extendZeroFromCompl F U q) := by
      refine ⟨?_, ?_⟩
      · have hker : extendZeroFromCompl F U q ∈ LinearMap.ker (sheafLaplacian G F) := by
          rw [← ker_coboundary_eq_ker_sheafLaplacian]
          exact hq
        rw [LinearMap.mem_ker.mp hker, map_zero]
      · refine PiLp.ext fun ⟨i, hi⟩ ↦ ?_
        rw [restrictC0_apply, extendZeroFromCompl_apply_of_mem F U q hi]
        rfl
    have heq : extendZeroFromCompl F U q = 0 :=
      (hx₀_uniq _ hq_harm).trans (hx₀_uniq 0 h0).symm
    exact extendZeroFromCompl_injective F U (by simpa using heq)
  · intro hbot y
    obtain ⟨x, hx⟩ := exists_isHarmonicExtension G F U y
    refine ⟨x, hx, fun x' hx' ↦ ?_⟩
    let w : relativeC0 F U := restrictC0 F Uᶜ (x' - x)
    have hdiff : x' - x = extendZeroFromCompl F U w :=
      eq_extendZeroFromCompl_of_restrictC0_eq F U (hx'.2.trans hx.2.symm)
    have hw_ker : w ∈ relativeH0 G F U := by
      rw [relativeH0, LinearMap.mem_ker]
      have h0 : ‖relativeCoboundary G F U w‖ ^ 2 = 0 := by
        calc ‖relativeCoboundary G F U w‖ ^ 2
            = ⟪relativeCoboundary G F U w, relativeCoboundary G F U w⟫ :=
              (real_inner_self_eq_norm_sq _).symm
          _ = ⟪coboundary G F (x' - x), relativeCoboundary G F U w⟫ := by
              congr 1; rw [hdiff]; rfl
          _ = ⟪restrictC0 F Uᶜ (sheafLaplacian G F (x' - x)), w⟫ :=
              (inner_restrictC0_compl_sheafLaplacian G F U (x' - x) w).symm
          _ = 0 := by
              rw [map_sub, map_sub, hx'.1, hx.1, sub_self, inner_zero_left]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rw [hbot, Submodule.mem_bot] at hw_ker
    rw [hw_ker, map_zero] at hdiff
    exact sub_eq_zero.mp hdiff

/-! ### 6. Example 7: Harmonic Extension on the 3-Vertex Path Graph $P_3$ -/

/-- The 3-vertex path graph $P_3$ on `Fin 3` with edges $0 \leftrightarrow 1$ and
$1 \leftrightarrow 2$ (corresponding to vertices $\{1, 2, 3\}$ in Example 7). -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj := fun i j ↦ by
  dsimp [path3Graph]
  infer_instance

private lemma degree_path3Graph_0 : path3Graph.degree 0 = 1 := by decide

private lemma degree_path3Graph_1 : path3Graph.degree 1 = 2 := by decide

private lemma degree_path3Graph_2 : path3Graph.degree 2 = 1 := by decide

@[simp]
private lemma path3Graph_adj (i j : Fin 3) :
    path3Graph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := Iff.rfl

/-- Explicit graph Laplacian matrix of $P_3$:
$$L_{P_3} = \begin{bmatrix} 1 & -1 & 0 \\ -1 & 2 & -1 \\ 0 & -1 & 1 \end{bmatrix}.$$ -/
theorem lapMatrix_path3Graph :
    path3Graph.lapMatrix ℝ = ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      degree_path3Graph_0, degree_path3Graph_1, degree_path3Graph_2]

/-- **Example 7**: On the constant sheaf $\underline{\mathbb{R}}^1$ over $P_3$ with boundary
vertices $U = \{0, 2\}$ and endpoint values $x_0 = a$ and $x_2 = c$, a 0-cochain
$\mathbf{x} = [a, b, c]^\top$ is a harmonic extension if and only if the interior vertex value is
the midpoint $b = \frac{a + c}{2}$. -/
theorem isHarmonicExtension_path3_iff_midpoint (a b c : ℝ) :
    let U : Set (Fin 3) := {0, 2}
    let x : C0 (constantSheaf (Fin 3) 1) :=
      WithLp.toLp 2 fun i : Fin 3 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ![a, b, c] i)
    let y : C0Sub (constantSheaf (Fin 3) 1) U :=
      restrictC0 (constantSheaf (Fin 3) 1) U x
    IsHarmonicExtension path3Graph (constantSheaf (Fin 3) 1) U y x ↔ b = (a + c) / 2 := by
  intro U x y
  rw [isHarmonicExtension_iff]
  simp only [y, and_true]
  constructor
  · intro h
    have h1 := congrFun (congrArg WithLp.ofLp h) ⟨1, by simp [U]⟩
    have h1' := congrFun (congrArg WithLp.ofLp h1) 0
    rw [restrictC0_apply, sheafLaplacian_constantSheaf_apply] at h1'
    change (∑ j : Fin 3, (path3Graph.lapMatrix ℝ 1 j) • WithLp.ofLp x j).ofLp 0 = 0 at h1'
    rw [lapMatrix_path3Graph, Fin.sum_univ_three] at h1'
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1'
    linarith
  · intro hb
    refine PiLp.ext fun ⟨i, hi⟩ ↦ ?_
    have hi1 : i = 1 := by
      fin_cases i
      · exact False.elim (hi (by simp [U]))
      · rfl
      · exact False.elim (hi (by simp [U]))
    subst hi1
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    rw [restrictC0_apply, sheafLaplacian_constantSheaf_apply]
    change (∑ j : Fin 3, (path3Graph.lapMatrix ℝ 1 j) • WithLp.ofLp x j).ofLp 0 = 0
    rw [lapMatrix_path3Graph, Fin.sum_univ_three]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith

end Papers.arxiv_2512_24886
