module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Carey, Marina Maciel Ansanelli, Elie
   Wolfe, Robin J. Evans, "Distinguishability of causal structures under latent confounding and
   selection", arXiv:2509.20433, https://arxiv.org/abs/2509.20433, DOI:
   https://doi.org/10.1515/jci-2025-0067. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.BayesianNetwork
import Mathlib.Data.Fintype.Pi

/-!
# Partitioned Causal Graphs, Parameterizations, and Selected-Marginal Observational Models

This module formalizes the foundational graphical and probabilistic setup for causal structures
with visible, marginalized, and selected variables on top of `Digraph` and
`ProbabilityTheory.IsCondProbTableFamily` / `ProbabilityTheory.bayesianJointDist`:

- `CausalVertex`, `CausalGraph`, `CausalDAG`, `CausalGraph.SubgraphEmbedding`, and
  `CausalGraph.NonVisIso`: directed graphs and directed acyclic graphs whose vertex set is
  partitioned into visible vertices `V`, finite marginalized vertices `M`, and finite selected
  vertices `S`.
- `CausalParam`, `IsMarkovCompatible`, `smoJointWeight`, `smoSelProb`, `smoDist`, `smoModel`,
  `ObsDominates`, and `ObsEquiv`: Markov-compatible kernel families with deterministic visible
  mechanisms, selected-marginal observational (SMO) distributions conditioned on `X_S = 0`, and
  observational dominance and equivalence.

## Main declarations

- `Papers.«arxiv-2509.20433».CausalVertex`
- `Papers.«arxiv-2509.20433».CausalGraph`
- `Papers.«arxiv-2509.20433».CausalDAG`
- `Papers.«arxiv-2509.20433».CausalParam`
- `Papers.«arxiv-2509.20433».IsMarkovCompatible`
- `Papers.«arxiv-2509.20433».smoModel`
- `Papers.«arxiv-2509.20433».ObsDominates`
- `Papers.«arxiv-2509.20433».ObsEquiv`

## Source correspondence

- `arXiv:2509.20433`, `dag-setup.tex` (Directed Acyclic Graph, parents, children, ancestors,
  subgraphs, induced subgraphs).
- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section `sec:setup`: Markov compatibility,
  `def_smo_model`, and `def_obs_equiv`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v w

/-! ### Partitioned vertices, directed graphs, and causal DAGs -/

/-- A vertex in a partitioned causal graph with visible vertices `V`, marginalized vertices `M`,
and selected vertices `S`. -/
inductive CausalVertex (V M S : Type u) : Type u
  /-- A visible (observable) vertex. -/
  | vis (v : V)
  /-- A marginalized (latent) vertex. -/
  | marg (m : M)
  /-- A selected vertex. -/
  | sel (s : S)
  deriving DecidableEq

/-- Equivalence between `CausalVertex V M S` and `V ⊕ M ⊕ S`. -/
def causalVertexEquivSum (V M S : Type u) : CausalVertex V M S ≃ V ⊕ M ⊕ S where
  toFun
    | .vis v => .inl v
    | .marg m => .inr (.inl m)
    | .sel s => .inr (.inr s)
  invFun
    | .inl v => .vis v
    | .inr (.inl m) => .marg m
    | .inr (.inr s) => .sel s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | (m | s) <;> rfl

@[simp]
lemma causalVertexEquivSum_vis {V M S : Type u} (v : V) :
    causalVertexEquivSum V M S (.vis v) = .inl v := by rfl

@[simp]
lemma causalVertexEquivSum_marg {V M S : Type u} (m : M) :
    causalVertexEquivSum V M S (.marg m) = .inr (.inl m) := by rfl

@[simp]
lemma causalVertexEquivSum_sel {V M S : Type u} (s : S) :
    causalVertexEquivSum V M S (.sel s) = .inr (.inr s) := by rfl

/-- Finite vertex-type instance for `CausalVertex V M S` when `V`, `M`, and `S` are finite. -/
instance instFintypeCausalVertex {V M S : Type u} [Fintype V] [Fintype M] [Fintype S] :
    Fintype (CausalVertex V M S) :=
  Fintype.ofEquiv (V ⊕ M ⊕ S) (causalVertexEquivSum V M S).symm

/-- Predicate identifying visible vertices in `CausalVertex V M S`. -/
def CausalVertex.IsVis {V M S : Type u} : CausalVertex V M S → Prop
  | .vis _ => True
  | .marg _ => False
  | .sel _ => False

@[simp]
lemma CausalVertex.isVis_vis {V M S : Type u} (v : V) :
    (CausalVertex.vis v : CausalVertex V M S).IsVis := trivial

@[simp]
lemma CausalVertex.not_isVis_marg {V M S : Type u} (m : M) :
    ¬ (CausalVertex.marg m : CausalVertex V M S).IsVis := id

@[simp]
lemma CausalVertex.not_isVis_sel {V M S : Type u} (s : S) :
    ¬ (CausalVertex.sel s : CausalVertex V M S).IsVis := id

/-- A directed graph whose vertices are partitioned into visible vertices `V`, finite marginalized
vertices `M`, and finite selected vertices `S`. -/
structure CausalGraph (V : Type u) : Type (u + 1) where
  /-- Type of marginalized (latent) vertices. -/
  M : Type u
  /-- Type of selected vertices. -/
  S : Type u
  /-- Finiteness of marginalized vertices. -/
  [instFintypeM : Fintype M]
  /-- Finiteness of selected vertices. -/
  [instFintypeS : Fintype S]
  /-- Underlying directed graph on `CausalVertex V M S`. -/
  graph : Digraph (CausalVertex V M S)

/-- Typeclass instance exposing `G.instFintypeM`. -/
instance instCausalGraphFintypeM {V : Type u} (G : CausalGraph V) : Fintype G.M :=
  G.instFintypeM

/-- Typeclass instance exposing `G.instFintypeS`. -/
instance instCausalGraphFintypeS {V : Type u} (G : CausalGraph V) : Fintype G.S :=
  G.instFintypeS

/-- Shorthand for the full vertex type `CausalVertex V G.M G.S` of a `CausalGraph V`. -/
abbrev CausalGraph.Vertex {V : Type u} (G : CausalGraph V) : Type u :=
  CausalVertex V G.M G.S

/-- Parent set of a vertex `w` in `G`. -/
def CausalGraph.parents {V : Type u} (G : CausalGraph V) (w : G.Vertex) : Set G.Vertex :=
  G.graph.inNeighborSet w

lemma CausalGraph.parents_def {V : Type u} (G : CausalGraph V) (w : G.Vertex) :
    G.parents w = G.graph.inNeighborSet w := by rfl

@[simp]
lemma CausalGraph.mem_parents_iff {V : Type u} {G : CausalGraph V} {u w : G.Vertex} :
    u ∈ G.parents w ↔ G.graph.Adj u w := by rfl

/-- Child set of a vertex `w` in `G`. -/
def CausalGraph.children {V : Type u} (G : CausalGraph V) (w : G.Vertex) : Set G.Vertex :=
  G.graph.outNeighborSet w

lemma CausalGraph.children_def {V : Type u} (G : CausalGraph V) (w : G.Vertex) :
    G.children w = G.graph.outNeighborSet w := by rfl

@[simp]
lemma CausalGraph.mem_children_iff {V : Type u} {G : CausalGraph V} {w u : G.Vertex} :
    u ∈ G.children w ↔ G.graph.Adj w u := by rfl

/-- Set of visible children of a marginalized vertex `m` in `G`. -/
def CausalGraph.visChildrenMarg {V : Type u} (G : CausalGraph V) (m : G.M) : Set V :=
  {v : V | G.graph.Adj (.marg m) (.vis v)}

@[simp]
lemma CausalGraph.mem_visChildrenMarg_iff {V : Type u} {G : CausalGraph V} {m : G.M} {v : V} :
    v ∈ G.visChildrenMarg m ↔ G.graph.Adj (.marg m) (.vis v) := by rfl

/-- Set of visible parents of a selected vertex `s` in `G`. -/
def CausalGraph.visParentsSel {V : Type u} (G : CausalGraph V) (s : G.S) : Set V :=
  {v : V | G.graph.Adj (.vis v) (.sel s)}

@[simp]
lemma CausalGraph.mem_visParentsSel_iff {V : Type u} {G : CausalGraph V} {s : G.S} {v : V} :
    v ∈ G.visParentsSel s ↔ G.graph.Adj (.vis v) (.sel s) := by rfl

/-- Ancestor set `an_G(A)` of a vertex set `A` in `G` (directed paths of length at least `0`). -/
def CausalGraph.ancestors {V : Type u} (G : CausalGraph V) (A : Set G.Vertex) : Set G.Vertex :=
  G.graph.ancestralClosure A

lemma CausalGraph.ancestors_def {V : Type u} (G : CausalGraph V) (A : Set G.Vertex) :
    G.ancestors A = G.graph.ancestralClosure A := by rfl

@[simp]
lemma CausalGraph.mem_ancestors_iff {V : Type u} {G : CausalGraph V} {A : Set G.Vertex}
    {u : G.Vertex} :
    u ∈ G.ancestors A ↔ ∃ w ∈ A, Relation.ReflTransGen G.graph.Adj u w := by
  rw [CausalGraph.ancestors_def, Digraph.mem_ancestralClosure_iff]

/-- Map a `CausalVertex V M₁ S₁` along functions on marginalized and selected vertices, fixing
every visible vertex `v : V`. -/
abbrev CausalVertex.mapNonVis {V M₁ S₁ M₂ S₂ : Type u} (fM : M₁ → M₂) (fS : S₁ → S₂) :
    CausalVertex V M₁ S₁ → CausalVertex V M₂ S₂
  | .vis v => .vis v
  | .marg m => .marg (fM m)
  | .sel s => .sel (fS s)

lemma CausalVertex.mapNonVis_vis {V M₁ S₁ M₂ S₂ : Type u} (fM : M₁ → M₂) (fS : S₁ → S₂)
    (v : V) : CausalVertex.mapNonVis fM fS (.vis v) = .vis v := by rfl

lemma CausalVertex.mapNonVis_marg {V M₁ S₁ M₂ S₂ : Type u} (fM : M₁ → M₂) (fS : S₁ → S₂)
    (m : M₁) : CausalVertex.mapNonVis (V := V) fM fS (.marg m) = .marg (fM m) := by rfl

lemma CausalVertex.mapNonVis_sel {V M₁ S₁ M₂ S₂ : Type u} (fM : M₁ → M₂) (fS : S₁ → S₂)
    (s : S₁) : CausalVertex.mapNonVis (V := V) fM fS (.sel s) = .sel (fS s) := by rfl

/-- An isomorphism between two `CausalGraph V` structures up to renaming non-visible vertices,
fixing every visible vertex `v : V`. -/
structure CausalGraph.NonVisIso {V : Type u} (G₁ G₂ : CausalGraph V) : Type u where
  /-- Bijection between marginalized vertex types. -/
  equivM : G₁.M ≃ G₂.M
  /-- Bijection between selected vertex types. -/
  equivS : G₁.S ≃ G₂.S
  /-- Preservation and reflection of directed edges across the induced vertex bijection. -/
  adj_iff : ∀ u w : G₁.Vertex,
    G₂.graph.Adj (CausalVertex.mapNonVis equivM equivS u)
      (CausalVertex.mapNonVis equivM equivS w) ↔ G₁.graph.Adj u w

/-- Induced bijection on full vertex sets from a `CausalGraph.NonVisIso`. -/
def CausalGraph.NonVisIso.vertexEquiv {V : Type u} {G₁ G₂ : CausalGraph V}
    (e : G₁.NonVisIso G₂) : G₁.Vertex ≃ G₂.Vertex where
  toFun := CausalVertex.mapNonVis e.equivM e.equivS
  invFun := CausalVertex.mapNonVis e.equivM.symm e.equivS.symm
  left_inv x := by cases x <;> dsimp [CausalVertex.mapNonVis] <;> simp
  right_inv x := by cases x <;> dsimp [CausalVertex.mapNonVis] <;> simp

@[simp]
lemma CausalGraph.NonVisIso.vertexEquiv_apply {V : Type u} {G₁ G₂ : CausalGraph V}
    (e : G₁.NonVisIso G₂) (x : G₁.Vertex) :
    e.vertexEquiv x = CausalVertex.mapNonVis e.equivM e.equivS x := by rfl

@[simp]
lemma CausalGraph.NonVisIso.vertexEquiv_symm_apply {V : Type u} {G₁ G₂ : CausalGraph V}
    (e : G₁.NonVisIso G₂) (y : G₂.Vertex) :
    e.vertexEquiv.symm y = CausalVertex.mapNonVis e.equivM.symm e.equivS.symm y := by rfl

/-- Digraph isomorphism induced by a `CausalGraph.NonVisIso`. -/
def CausalGraph.NonVisIso.toDigraphIso {V : Type u} {G₁ G₂ : CausalGraph V}
    (e : G₁.NonVisIso G₂) : G₁.graph.Iso G₂.graph where
  toEquiv := e.vertexEquiv
  map_rel_iff' := e.adj_iff _ _

/-- Reflexivity of `CausalGraph.NonVisIso`. -/
def CausalGraph.NonVisIso.refl {V : Type u} (G : CausalGraph V) : G.NonVisIso G where
  equivM := Equiv.refl G.M
  equivS := Equiv.refl G.S
  adj_iff u w := by cases u <;> cases w <;> rfl

/-- Symmetry of `CausalGraph.NonVisIso`. -/
def CausalGraph.NonVisIso.symm {V : Type u} {G₁ G₂ : CausalGraph V}
    (e : G₁.NonVisIso G₂) : G₂.NonVisIso G₁ where
  equivM := e.equivM.symm
  equivS := e.equivS.symm
  adj_iff u w := by
    have h := e.adj_iff (e.vertexEquiv.symm u) (e.vertexEquiv.symm w)
    cases u <;> cases w <;> dsimp [CausalVertex.mapNonVis] at h ⊢ <;> simpa using h.symm

/-- Transitivity of `CausalGraph.NonVisIso`. -/
def CausalGraph.NonVisIso.trans {V : Type u} {G₁ G₂ G₃ : CausalGraph V}
    (e₁ : G₁.NonVisIso G₂) (e₂ : G₂.NonVisIso G₃) : G₁.NonVisIso G₃ where
  equivM := e₁.equivM.trans e₂.equivM
  equivS := e₁.equivS.trans e₂.equivS
  adj_iff u w := by
    have h₁ := e₁.adj_iff u w
    have h₂ := e₂.adj_iff (e₁.vertexEquiv u) (e₁.vertexEquiv w)
    cases u <;> cases w <;> dsimp [CausalVertex.mapNonVis] at h₁ h₂ ⊢ <;>
      simpa using h₂.trans h₁

/-- Embedding witnessing that `G₁` is a subgraph of `G₂` on the same visible vertices `V` with
injective inclusions `M₁ ↪ M₂` and `S₁ ↪ S₂`. -/
structure CausalGraph.SubgraphEmbedding {V : Type u} (G₁ G₂ : CausalGraph V) : Type u where
  /-- Injective embedding of marginalized vertices. -/
  embM : G₁.M ↪ G₂.M
  /-- Injective embedding of selected vertices. -/
  embS : G₁.S ↪ G₂.S
  /-- Every directed edge of `G₁` maps to a directed edge of `G₂`. -/
  map_adj : ∀ {u w : G₁.Vertex}, G₁.graph.Adj u w →
    G₂.graph.Adj (CausalVertex.mapNonVis embM embS u) (CausalVertex.mapNonVis embM embS w)

/-- Induced injective vertex map of a `CausalGraph.SubgraphEmbedding`. -/
def CausalGraph.SubgraphEmbedding.vertexEmb {V : Type u} {G₁ G₂ : CausalGraph V}
    (ι : G₁.SubgraphEmbedding G₂) : G₁.Vertex ↪ G₂.Vertex where
  toFun := CausalVertex.mapNonVis ι.embM ι.embS
  inj' u w h := by
    cases u <;> cases w <;> dsimp [CausalVertex.mapNonVis] at h <;> simp at h <;> simp [h]

@[simp]
lemma CausalGraph.SubgraphEmbedding.vertexEmb_apply {V : Type u} {G₁ G₂ : CausalGraph V}
    (ι : G₁.SubgraphEmbedding G₂) (u : G₁.Vertex) :
    ι.vertexEmb u = CausalVertex.mapNonVis ι.embM ι.embS u := by rfl

/-- A directed acyclic graph (DAG) with vertices partitioned into visible vertices `V`, finite
marginalized vertices `M`, and finite selected vertices `S`. -/
structure CausalDAG (V : Type u) : Type (u + 1) extends CausalGraph V where
  /-- Acyclicity of the underlying directed graph. -/
  acyclic : graph.IsAcyclic

/-- Induced visible sub-DAG `D_A` of a `CausalDAG V` on a subset `A ⊆ V` (retaining no non-visible
vertices). -/
def CausalDAG.induceVis {V : Type u} (D : CausalDAG V) (A : Set V) : CausalDAG A :=
  let gA : Digraph (CausalVertex A PEmpty PEmpty) :=
    { Adj := fun u w ↦ match u, w with
        | .vis a, .vis b => D.graph.Adj (.vis a.1) (.vis b.1)
        | .marg m, _ => m.elim
        | _, .marg m => m.elim
        | .sel s, _ => s.elim
        | _, .sel s => s.elim }
  { M := PEmpty
    S := PEmpty
    graph := gA
    acyclic := by
      let φ : Digraph.Hom gA D.graph :=
        { toFun := fun u ↦ match u with
            | .vis a => .vis a.1
            | .marg m => m.elim
            | .sel s => s.elim
          map_rel' := fun {u w} h ↦ by
            cases u with
            | vis a =>
              cases w with
              | vis b => exact h
              | marg m => exact m.elim
              | sel s => exact s.elim
            | marg m => exact m.elim
            | sel s => exact s.elim }
      exact φ.isAcyclic_of_codomain D.acyclic }

/-! ### Finite probability distributions and equality indicators without `DecidableEq` -/

/-- Classical Kronecker delta indicator `1_{x = y} : ℝ`, requiring no `[DecidableEq]` binder. -/
noncomputable def indEq {β : Type*} (x y : β) : ℝ :=
  @ite ℝ (x = y) (Classical.propDecidable (x = y)) 1 0

@[simp]
lemma indEq_self {β : Type*} (x : β) : indEq x x = 1 := by
  simp [indEq]

lemma indEq_of_ne {β : Type*} {x y : β} (h : x ≠ y) : indEq x y = 0 := by
  simp [indEq, h]

lemma indEq_nonneg {β : Type*} (x y : β) : 0 ≤ indEq x y := by
  dsimp [indEq]
  split_ifs <;> norm_num

lemma indEq_eq_ite {β : Type*} [DecidableEq β] (x y : β) :
    indEq x y = if x = y then 1 else 0 := by
  dsimp [indEq]
  split_ifs <;> rfl

/-- Probability distribution predicate on an arbitrary (finite) type `X` phrased via `tsum`,
requiring no `[DecidableEq]` or explicit `[Fintype X]` binder in public signatures. -/
def IsProbMass {X : Type*} (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑' x, p x = 1

lemma isProbMass_def {X : Type*} (p : X → ℝ) :
    IsProbMass p = ((∀ x, 0 ≤ p x) ∧ ∑' x, p x = 1) := by rfl

@[simp]
lemma isProbMass_iff {X : Type*} {p : X → ℝ} :
    IsProbMass p ↔ (∀ x, 0 ≤ p x) ∧ ∑' x, p x = 1 := by rfl

/-- On any `[Fintype X]`, `IsProbMass p` coincides with `ProbabilityTheory.IsProbDist p`. -/
lemma isProbMass_iff_isProbDist {X : Type*} [Fintype X] {p : X → ℝ} :
    IsProbMass p ↔ IsProbDist p := by
  rw [isProbMass_iff, isProbDist_iff, tsum_fintype]

lemma IsProbMass.nonneg {X : Type*} {p : X → ℝ} (hp : IsProbMass p) (x : X) : 0 ≤ p x :=
  hp.1 x

lemma IsProbMass.tsum_eq_one {X : Type*} {p : X → ℝ} (hp : IsProbMass p) : ∑' x, p x = 1 :=
  hp.2

/-! ### Parameterizations, Markov compatibility, SMO, SMI, and Observe-Or-Do models -/

/-- Unified state-space family over `CausalVertex V M S` lifting visible state spaces `α a` into
`Type (max u v)`. Defined as an `abbrev` so `causalSpaceFamily` reduces on `.vis`, `.marg`, and
`.sel` across downstream modules. -/
abbrev causalSpaceFamily {V M S : Type u} (α : V → Type v)
    (αM : M → Type (max u v)) (αS : S → Type (max u v)) :
    CausalVertex V M S → Type (max u v)
  | .vis a => ULift.{u} (α a)
  | .marg m => αM m
  | .sel s => αS s

/-- Finiteness of `causalSpaceFamily α αM αS w` for every vertex `w`. -/
instance instFintypeCausalSpaceFamily {V M S : Type u} {α : V → Type v}
    {αM : M → Type (max u v)} {αS : S → Type (max u v)}
    [∀ a, Fintype (α a)] [instM : ∀ m, Fintype (αM m)] [instS : ∀ s, Fintype (αS s)] :
    ∀ w : CausalVertex V M S, Fintype (causalSpaceFamily α αM αS w)
  | .vis a => inferInstanceAs (Fintype (ULift.{u} (α a)))
  | .marg m => instM m
  | .sel s => instS s

/-- A parameterization of a partitioned causal graph `G` for visible state spaces `α : V → Type v`:
assigns finite nonempty state spaces `αM` and `αS`, a distinguished selected value `zeroS s` at
each `s : G.S`, and a conditional probability table family `K` (`IsCondProbTableFamily G.graph K`)
whose visible kernels are deterministic functions of their parents. -/
structure CausalParam {V : Type u} (G : CausalGraph V) (α : V → Type v)
    [∀ a, Fintype (α a)] : Type (max u v + 1) where
  /-- State space of each marginalized variable. -/
  αM : G.M → Type (max u v)
  /-- State space of each selected variable. -/
  αS : G.S → Type (max u v)
  /-- Finiteness of each marginalized state space. -/
  [instFintypeαM : ∀ m, Fintype (αM m)]
  /-- Nonemptiness of each marginalized state space. -/
  [instNonemptyαM : ∀ m, Nonempty (αM m)]
  /-- Finiteness of each selected state space. -/
  [instFintypeαS : ∀ s, Fintype (αS s)]
  /-- Distinguished selected value `0` on which each selected variable `s` is conditioned. -/
  zeroS : ∀ s, αS s
  /-- Markov kernels on all vertices of `G`. -/
  K : ∀ w : G.Vertex,
    (∀ u : G.graph.inNeighborSet w, causalSpaceFamily α αM αS u.1) →
    causalSpaceFamily α αM αS w → ℝ
  /-- Row-wise conditional probability table validity (`IsCondProbTableFamily G.graph K`). -/
  isCPT : IsCondProbTableFamily G.graph K
  /-- Deterministic mechanism for every visible vertex `a : V`. -/
  detVis : ∀ a : V,
    ∃ f : (∀ u : G.graph.inNeighborSet (.vis a), causalSpaceFamily α αM αS u.1) → α a,
    ∀ pa (x : ULift.{u} (α a)), K (.vis a) pa x = indEq x.down (f pa)

/-- Typeclass instance exposing `P.instFintypeαM`. -/
instance instCausalParamFintypeαM {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (m : G.M) : Fintype (P.αM m) :=
  P.instFintypeαM m

/-- Typeclass instance exposing `P.instNonemptyαM`. -/
instance instCausalParamNonemptyαM {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (m : G.M) : Nonempty (P.αM m) :=
  P.instNonemptyαM m

/-- Typeclass instance exposing `P.instFintypeαS`. -/
instance instCausalParamFintypeαS {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (s : G.S) : Fintype (P.αS s) :=
  P.instFintypeαS s

/-- Unified state space of a vertex `w` under a parameterization `P : CausalParam G α`. -/
abbrev CausalParam.vertexSpace {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (w : G.Vertex) : Type (max u v) :=
  causalSpaceFamily α P.αM P.αS w

/-- Nonemptiness of `P.vertexSpace w` when visible state spaces are nonempty. -/
instance CausalParam.instNonemptyVertexSpace {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] [∀ a, Nonempty (α a)] (P : CausalParam G α) (w : G.Vertex) :
    Nonempty (P.vertexSpace w) := by
  cases w with
  | vis a => exact ⟨⟨Classical.arbitrary (α a)⟩⟩
  | marg m => exact P.instNonemptyαM m
  | sel s => exact ⟨P.zeroS s⟩

/-- Deterministic structural function extracted for a visible vertex `a : V`. -/
noncomputable def CausalParam.visFun {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (a : V) :
    (∀ u : G.graph.inNeighborSet (.vis a), P.vertexSpace u.1) → α a :=
  (P.detVis a).choose

@[simp]
lemma CausalParam.K_vis_apply {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (a : V)
    (pa : ∀ u : G.graph.inNeighborSet (.vis a), P.vertexSpace u.1) (x : ULift.{u} (α a)) :
    P.K (.vis a) pa x = indEq x.down (P.visFun a pa) :=
  (P.detVis a).choose_spec pa x

/-- Conditional probability table dispatch for `CausalParam.ofKernels`. -/
noncomputable def CausalParam.ofKernelsK {V : Type u} {G : CausalGraph V} {α : V → Type v}
    {αM : G.M → Type (max u v)} {αS : G.S → Type (max u v)}
    (visF : ∀ a : V,
      (∀ u : G.graph.inNeighborSet (.vis a), causalSpaceFamily α αM αS u.1) → α a)
    (margK : ∀ m : G.M,
      (∀ u : G.graph.inNeighborSet (.marg m), causalSpaceFamily α αM αS u.1) → αM m → ℝ)
    (selK : ∀ s : G.S,
      (∀ u : G.graph.inNeighborSet (.sel s), causalSpaceFamily α αM αS u.1) → αS s → ℝ) :
    ∀ w : G.Vertex,
      (∀ u : G.graph.inNeighborSet w, causalSpaceFamily α αM αS u.1) →
      causalSpaceFamily α αM αS w → ℝ
  | .vis a, pa, x => indEq x.down (visF a pa)
  | .marg m, pa, x => margK m pa x
  | .sel s, pa, x => selK s pa x

@[simp]
lemma CausalParam.ofKernelsK_vis {V : Type u} {G : CausalGraph V} {α : V → Type v}
    {αM : G.M → Type (max u v)} {αS : G.S → Type (max u v)}
    (visF : ∀ a : V,
      (∀ u : G.graph.inNeighborSet (.vis a), causalSpaceFamily α αM αS u.1) → α a)
    (margK : ∀ m : G.M,
      (∀ u : G.graph.inNeighborSet (.marg m), causalSpaceFamily α αM αS u.1) → αM m → ℝ)
    (selK : ∀ s : G.S,
      (∀ u : G.graph.inNeighborSet (.sel s), causalSpaceFamily α αM αS u.1) → αS s → ℝ)
    (a : V) (pa) (x : ULift.{u} (α a)) :
    CausalParam.ofKernelsK visF margK selK (.vis a) pa x = indEq x.down (visF a pa) := by rfl

@[simp]
lemma CausalParam.ofKernelsK_marg {V : Type u} {G : CausalGraph V} {α : V → Type v}
    {αM : G.M → Type (max u v)} {αS : G.S → Type (max u v)}
    (visF : ∀ a : V,
      (∀ u : G.graph.inNeighborSet (.vis a), causalSpaceFamily α αM αS u.1) → α a)
    (margK : ∀ m : G.M,
      (∀ u : G.graph.inNeighborSet (.marg m), causalSpaceFamily α αM αS u.1) → αM m → ℝ)
    (selK : ∀ s : G.S,
      (∀ u : G.graph.inNeighborSet (.sel s), causalSpaceFamily α αM αS u.1) → αS s → ℝ)
    (m : G.M) (pa) (x : αM m) :
    CausalParam.ofKernelsK visF margK selK (.marg m) pa x = margK m pa x := by rfl

@[simp]
lemma CausalParam.ofKernelsK_sel {V : Type u} {G : CausalGraph V} {α : V → Type v}
    {αM : G.M → Type (max u v)} {αS : G.S → Type (max u v)}
    (visF : ∀ a : V,
      (∀ u : G.graph.inNeighborSet (.vis a), causalSpaceFamily α αM αS u.1) → α a)
    (margK : ∀ m : G.M,
      (∀ u : G.graph.inNeighborSet (.marg m), causalSpaceFamily α αM αS u.1) → αM m → ℝ)
    (selK : ∀ s : G.S,
      (∀ u : G.graph.inNeighborSet (.sel s), causalSpaceFamily α αM αS u.1) → αS s → ℝ)
    (s : G.S) (pa) (x : αS s) :
    CausalParam.ofKernelsK visF margK selK (.sel s) pa x = selK s pa x := by rfl

/-- `CausalParam.ofKernelsK` forms a valid conditional probability table family whenever `margK`
and `selK` have valid probability-distribution rows. -/
lemma CausalParam.isCPT_ofKernelsK {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)]
    {αM : G.M → Type (max u v)} [∀ m, Fintype (αM m)]
    {αS : G.S → Type (max u v)} [∀ s, Fintype (αS s)]
    (visF : ∀ a : V,
      (∀ u : G.graph.inNeighborSet (.vis a), causalSpaceFamily α αM αS u.1) → α a)
    (margK : ∀ m : G.M,
      (∀ u : G.graph.inNeighborSet (.marg m), causalSpaceFamily α αM αS u.1) → αM m → ℝ)
    (selK : ∀ s : G.S,
      (∀ u : G.graph.inNeighborSet (.sel s), causalSpaceFamily α αM αS u.1) → αS s → ℝ)
    (hMarg : ∀ m pa, IsProbDist (margK m pa))
    (hSel : ∀ s pa, IsProbDist (selK s pa)) :
    IsCondProbTableFamily G.graph (CausalParam.ofKernelsK visF margK selK) := by
  intro w pa
  cases w with
  | vis a =>
    classical
    rw [isProbDist_iff]
    refine ⟨fun x ↦ indEq_nonneg x.down (visF a pa), ?_⟩
    change (∑ x : ULift.{u} (α a), indEq (Equiv.ulift x) (visF a pa)) = 1
    rw [Equiv.ulift.sum_comp (fun y ↦ indEq y (visF a pa))]
    simp [indEq_eq_ite]
  | marg m => exact hMarg m pa
  | sel s => exact hSel s pa

/-- Smart constructor building a `CausalParam G α` directly from deterministic visible functions
`visF`, marginalized CPTs `margK`, and selected CPTs `selK`. Defined as an `abbrev` so
`(ofKernels ...).αM` and `(ofKernels ...).αS` reduce at reducible transparency downstream. -/
noncomputable abbrev CausalParam.ofKernels {V : Type u} {G : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)]
    (αM : G.M → Type (max u v)) [∀ m, Fintype (αM m)] [∀ m, Nonempty (αM m)]
    (αS : G.S → Type (max u v)) [∀ s, Fintype (αS s)]
    (zeroS : ∀ s, αS s)
    (visF : ∀ a : V,
      (∀ u : G.graph.inNeighborSet (.vis a), causalSpaceFamily α αM αS u.1) → α a)
    (margK : ∀ m : G.M,
      (∀ u : G.graph.inNeighborSet (.marg m), causalSpaceFamily α αM αS u.1) → αM m → ℝ)
    (selK : ∀ s : G.S,
      (∀ u : G.graph.inNeighborSet (.sel s), causalSpaceFamily α αM αS u.1) → αS s → ℝ)
    (hMarg : ∀ m pa, IsProbDist (margK m pa))
    (hSel : ∀ s pa, IsProbDist (selK s pa)) :
    CausalParam G α where
  αM := αM
  αS := αS
  zeroS := zeroS
  K := CausalParam.ofKernelsK visF margK selK
  isCPT := CausalParam.isCPT_ofKernelsK visF margK selK hMarg hSel
  detVis a := ⟨visF a, CausalParam.ofKernelsK_vis visF margK selK a⟩

lemma CausalParam.ofKernels_αM {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (αM : G.M → Type (max u v)) [∀ m, Fintype (αM m)] [∀ m, Nonempty (αM m)]
    (αS : G.S → Type (max u v)) [∀ s, Fintype (αS s)] (zeroS : ∀ s, αS s)
    (visF margK selK hMarg hSel) :
    (CausalParam.ofKernels (G := G) (α := α) αM αS zeroS visF margK selK hMarg hSel).αM = αM := by
  rfl

lemma CausalParam.ofKernels_αS {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (αM : G.M → Type (max u v)) [∀ m, Fintype (αM m)] [∀ m, Nonempty (αM m)]
    (αS : G.S → Type (max u v)) [∀ s, Fintype (αS s)] (zeroS : ∀ s, αS s)
    (visF margK selK hMarg hSel) :
    (CausalParam.ofKernels (G := G) (α := α) αM αS zeroS visF margK selK hMarg hSel).αS = αS := by
  rfl

lemma CausalParam.ofKernels_zeroS {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (αM : G.M → Type (max u v)) [∀ m, Fintype (αM m)] [∀ m, Nonempty (αM m)]
    (αS : G.S → Type (max u v)) [∀ s, Fintype (αS s)] (zeroS : ∀ s, αS s)
    (visF margK selK hMarg hSel) :
    (CausalParam.ofKernels (G := G) (α := α) αM αS zeroS visF margK selK hMarg hSel).zeroS =
      zeroS := by rfl

/-- Binary probability distribution on `ULift (Fin 2)` assigning probability `p` to `0` and
`1 - p` to `1`. -/
def bernoulliULift (p : ℝ) (x : ULift.{w} (Fin 2)) : ℝ :=
  if x.down = 0 then p else 1 - p

@[simp]
lemma bernoulliULift_zero (p : ℝ) : bernoulliULift p (ULift.up.{w} (0 : Fin 2)) = p := by rfl

@[simp]
lemma bernoulliULift_one (p : ℝ) : bernoulliULift p (ULift.up.{w} (1 : Fin 2)) = 1 - p := by rfl

/-- `bernoulliULift p` is a valid probability distribution whenever `0 ≤ p ≤ 1`. -/
lemma isProbDist_bernoulliULift {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbDist (bernoulliULift.{w} p) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rcases x with ⟨x⟩
    fin_cases x <;> simp [bernoulliULift, hp0, hp1]
  · rw [← Equiv.ulift.symm.sum_comp]
    simp [Fin.sum_univ_two, bernoulliULift]

/-- Uniform probability distribution on any finite type `β`. -/
noncomputable def unifDist (β : Type*) [Fintype β] (_ : β) : ℝ :=
  (Fintype.card β : ℝ)⁻¹

@[simp]
lemma unifDist_apply {β : Type*} [Fintype β] (b : β) :
    unifDist β b = (Fintype.card β : ℝ)⁻¹ := by rfl

/-- `unifDist β` is a valid probability distribution on every nonempty finite type `β`. -/
lemma isProbDist_unifDist (β : Type*) [Fintype β] [Nonempty β] :
    IsProbDist (unifDist β) := by
  rw [isProbDist_iff]
  have hpos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ inv_nonneg.mpr hpos.le, ?_⟩
  simp [unifDist, hpos.ne']

/-- Joint configuration on `G.Vertex` assembled from `xV`, `xM`, and `xS`. -/
def CausalParam.mkAssign {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α)
    (xV : ∀ a, α a) (xM : ∀ m, P.αM m) (xS : ∀ s, P.αS s) :
    ∀ w : G.Vertex, P.vertexSpace w
  | .vis a => ULift.up (xV a)
  | .marg m => xM m
  | .sel s => xS s

@[simp]
lemma CausalParam.mkAssign_vis {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α)
    (xV : ∀ a, α a) (xM : ∀ m, P.αM m) (xS : ∀ s, P.αS s) (a : V) :
    P.mkAssign xV xM xS (.vis a) = ULift.up (xV a) := by rfl

@[simp]
lemma CausalParam.mkAssign_marg {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α)
    (xV : ∀ a, α a) (xM : ∀ m, P.αM m) (xS : ∀ s, P.αS s) (m : G.M) :
    P.mkAssign xV xM xS (.marg m) = xM m := by rfl

@[simp]
lemma CausalParam.mkAssign_sel {V : Type u} {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α)
    (xV : ∀ a, α a) (xM : ∀ m, P.αM m) (xS : ∀ s, P.αS s) (s : G.S) :
    P.mkAssign xV xM xS (.sel s) = xS s := by rfl

/-- Markov compatibility of a full joint distribution `p` with a directed acyclic graph `D`
(re-exporting `ProbabilityTheory.HasBayesianFactorization D.graph p`). -/
def IsMarkovCompatible {V : Type u} [Fintype V] (D : CausalDAG V)
    {β : D.Vertex → Type*} [∀ w, Fintype (β w)] (p : (∀ w, β w) → ℝ) : Prop :=
  HasBayesianFactorization D.graph p

lemma isMarkovCompatible_def {V : Type u} [Fintype V] (D : CausalDAG V)
    {β : D.Vertex → Type*} [∀ w, Fintype (β w)] (p : (∀ w, β w) → ℝ) :
    IsMarkovCompatible D p = HasBayesianFactorization D.graph p := by rfl

@[simp]
lemma isMarkovCompatible_iff {V : Type u} [Fintype V] {D : CausalDAG V}
    {β : D.Vertex → Type*} [∀ w, Fintype (β w)] {p : (∀ w, β w) → ℝ} :
    IsMarkovCompatible D p ↔ HasBayesianFactorization D.graph p := by rfl

/-- Unnormalized selected-marginal observational weight `P(X_V = xV, X_S = 0)` obtained by summing
`bayesianJointDist G.graph P.K` over `xM`. -/
noncomputable def smoJointWeight {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (xV : ∀ a, α a) : ℝ :=
  ∑' xM : ∀ m, P.αM m, bayesianJointDist G.graph P.K (P.mkAssign xV xM P.zeroS)

lemma smoJointWeight_def {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (xV : ∀ a, α a) :
    smoJointWeight P xV =
      ∑' xM : ∀ m, P.αM m, bayesianJointDist G.graph P.K (P.mkAssign xV xM P.zeroS) := by rfl

/-- Nonnegativity of `smoJointWeight P xV`. -/
lemma smoJointWeight_nonneg {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (xV : ∀ a, α a) :
    0 ≤ smoJointWeight P xV := by
  classical
  rw [smoJointWeight_def, tsum_fintype]
  exact Finset.sum_nonneg fun xM _ ↦ bayesianJointDist_nonneg P.isCPT (P.mkAssign xV xM P.zeroS)

/-- Observational selection probability `P(X_S = 0) = ∑' xV, P(X_V = xV, X_S = 0)`. -/
noncomputable def smoSelProb {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) : ℝ :=
  ∑' xV : ∀ a, α a, smoJointWeight P xV

lemma smoSelProb_def {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) :
    smoSelProb P = ∑' xV : ∀ a, α a, smoJointWeight P xV := by rfl

/-- Selected-marginal observational conditional distribution `P(X_V = xV | X_S = 0)`. -/
noncomputable def smoDist {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (xV : ∀ a, α a) : ℝ :=
  smoJointWeight P xV / smoSelProb P

lemma smoDist_def {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) :
    smoDist P = fun xV ↦ smoJointWeight P xV / smoSelProb P := by rfl

@[simp]
lemma smoDist_apply {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (xV : ∀ a, α a) :
    smoDist P xV = smoJointWeight P xV / smoSelProb P := by rfl

/-- Whenever `0 < smoSelProb P`, `smoDist P` is a valid probability mass function on `∀ a, α a`. -/
lemma isProbMass_smoDist {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] {P : CausalParam G α} (hpos : 0 < smoSelProb P) :
    IsProbMass (smoDist P) := by
  classical
  rw [isProbMass_iff_isProbDist, isProbDist_iff]
  have hsel : smoSelProb P = ∑ xV, smoJointWeight P xV := by rw [smoSelProb_def, tsum_fintype]
  refine ⟨fun xV ↦ div_nonneg (smoJointWeight_nonneg P xV) hpos.le, ?_⟩
  simp only [smoDist_apply, ← Finset.sum_div, ← hsel]
  exact div_self hpos.ne'

/-- Scaling `smoJointWeight` by a positive constant `c > 0` leaves `smoDist` unchanged and
preserves positivity of `smoSelProb`. -/
lemma smoDist_eq_of_smoJointWeight_smul {V : Type u} [Fintype V] {G₁ G₂ : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)]
    (P₁ : CausalParam G₁ α) (P₂ : CausalParam G₂ α) {c : ℝ} (hc : 0 < c)
    (h : ∀ xV, smoJointWeight P₁ xV = c * smoJointWeight P₂ xV) :
    (0 < smoSelProb P₁ ↔ 0 < smoSelProb P₂) ∧ smoDist P₁ = smoDist P₂ := by
  classical
  have hsel : smoSelProb P₁ = c * smoSelProb P₂ := by
    simp only [smoSelProb_def, tsum_fintype, h, ← Finset.mul_sum]
  refine ⟨by rw [hsel]; exact mul_pos_iff_of_pos_left hc, ?_⟩
  ext xV
  simp only [smoDist_apply, h xV, hsel, mul_div_mul_left _ _ hc.ne']

/-- The selected-marginal observational (SMO) model `M(D, V | S)` of a causal DAG `D`: the set of
all conditional distributions `smoDist P` obtained from parameterizations `P` of `D` with strictly
positive selection probability `0 < smoSelProb P`. -/
def smoModel {V : Type u} [Fintype V] (D : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] : Set ((∀ a, α a) → ℝ) :=
  {p | ∃ P : CausalParam D.toCausalGraph α, 0 < smoSelProb P ∧ p = smoDist P}

lemma smoModel_def {V : Type u} [Fintype V] (D : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] :
    smoModel D α =
      {p | ∃ P : CausalParam D.toCausalGraph α, 0 < smoSelProb P ∧ p = smoDist P} := by rfl

@[simp]
lemma mem_smoModel_iff {V : Type u} [Fintype V] {D : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] {p : (∀ a, α a) → ℝ} :
    p ∈ smoModel D α ↔
      ∃ P : CausalParam D.toCausalGraph α, 0 < smoSelProb P ∧ p = smoDist P := by rfl

/-- Observational dominance: `D'` observationally dominates `D` if
`smoModel D α ⊆ smoModel D' α`. -/
def ObsDominates {V : Type u} [Fintype V] (D D' : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] : Prop :=
  smoModel D α ⊆ smoModel D' α

lemma obsDominates_def {V : Type u} [Fintype V] (D D' : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] :
    ObsDominates D D' α = (smoModel D α ⊆ smoModel D' α) := by rfl

@[simp]
lemma obsDominates_iff {V : Type u} [Fintype V] {D D' : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] :
    ObsDominates D D' α ↔ smoModel D α ⊆ smoModel D' α := by rfl

/-- Observational equivalence: `D` and `D'` have identical SMO models
`smoModel D α = smoModel D' α`. -/
def ObsEquiv {V : Type u} [Fintype V] (D D' : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] : Prop :=
  smoModel D α = smoModel D' α

lemma obsEquiv_def {V : Type u} [Fintype V] (D D' : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] :
    ObsEquiv D D' α = (smoModel D α = smoModel D' α) := by rfl

@[simp]
lemma obsEquiv_iff {V : Type u} [Fintype V] {D D' : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] :
    ObsEquiv D D' α ↔ smoModel D α = smoModel D' α := by rfl

end Papers.arxiv_2509_20433
