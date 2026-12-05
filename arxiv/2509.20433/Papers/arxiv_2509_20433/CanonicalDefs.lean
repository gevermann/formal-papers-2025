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

public import Papers.arxiv_2509_20433.Interventional
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Canonicalization Transformations and Selected-Marginalized Directed Graphs (smDGs)

This module defines the graphical transformations of Section 4 (`sec:invariances`) and the
selected-marginalized directed graph (smDG) data structures of Section 5 (`sec:smDGs`) in
`arXiv:2509.20433`:

- Stage predicates `CausalGraph.IsExogTerm`, `CausalGraph.IsMerged`, `CausalGraph.IsSplit`,
  `CausalGraph.IsToSpecial`, `CausalGraph.IsIrredundant`, and `IsCanonicalDAG`.
- Atomic and global DAG canonicalization operators:
  `termAt`, `term`, `exogAt`, `exog`, `mergeMAt`, `mergeM`, `mergeSAt`, `mergeS`, `splitMtoSAt`,
  `splitMtoS`, `toSpecialAt`, `toSpecial`, `rmvRedMAt`, `rmvRedM`, `rmvRedSAt`, `rmvRedS`, and
  `canonicalize`.
- Independence systems and smDGs:
  `IndependenceSystem`, `IndependenceSystem.maximalFaces`, `IndependenceSystem.nonemptyMaxFaces`,
  `IndependenceSystem.ofGenerator`, `SmDG`, `SmDG.induce`, `slpOfGraph`, `slp`, `SmDG.canGraph`,
  `SmDG.IsLiftable`, `SmDG.canDAG`, `SmDG.ObsDominates`, and `SmDG.ObsEquiv`.

## Main declarations

- `Papers.«arxiv-2509.20433».term`
- `Papers.«arxiv-2509.20433».exog`
- `Papers.«arxiv-2509.20433».mergeM`
- `Papers.«arxiv-2509.20433».mergeS`
- `Papers.«arxiv-2509.20433».splitMtoS`
- `Papers.«arxiv-2509.20433».toSpecial`
- `Papers.«arxiv-2509.20433».rmvRedM`
- `Papers.«arxiv-2509.20433».rmvRedS`
- `Papers.«arxiv-2509.20433».canonicalize`
- `Papers.«arxiv-2509.20433».IsCanonicalDAG`
- `Papers.«arxiv-2509.20433».IndependenceSystem`
- `Papers.«arxiv-2509.20433».SmDG`
- `Papers.«arxiv-2509.20433».slp`
- `Papers.«arxiv-2509.20433».SmDG.canGraph`
- `Papers.«arxiv-2509.20433».SmDG.IsLiftable`
- `Papers.«arxiv-2509.20433».SmDG.canDAG`
- `Papers.«arxiv-2509.20433».SmDG.ObsEquiv`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section `sec:invariances` (`prop_exog_term`,
  `prop_merging`, `prop:splitarrows`, `lemma_interchangeedges`, `prop_remove_redund`, canonical
  DAG).
- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section `sec:smDGs` (`Independence System`,
  `def_smgraph`, `def:slp-special-case`, `def_inverse_slp`, `Liftable smDG`) and Section
  `sec:observational-equivalence` (`Observational Equivalence of smDGs`).

## Formalization notes

- In `def_inverse_slp` (`smdag_arXiv.tex:1104-1105`), Steps 3 and 4 add marginalized/selected face
  vertices strictly for *nonempty* maximal faces (`nonemptyMaxFaces`), matching the paper's example
  at `smdag_arXiv.tex:1136` where `can(a → b → a)` has no non-visible vertices when
  `L = S = {∅}`.
-/

public section

namespace Papers.arxiv_2509_20433

universe u v

/-! ### Classical finiteness helpers and acyclicity of source-`M` / sink-`S` graphs -/

/-- Classical `Fintype` constructor on any quotient of a finite type. -/
@[instance_reducible]
noncomputable def fintypeQuot {α : Type u} [Fintype α] (r : α → α → Prop) : Fintype (Quot r) := by
  let _ := Classical.decEq (Quot r)
  exact Fintype.ofSurjective (Quot.mk r) Quot.exists_rep

/-- Classical `Fintype` constructor on `Set V` for `[Fintype V]`. -/
@[instance_reducible]
noncomputable def fintypeSet (V : Type u) [Fintype V] : Fintype (Set V) := by
  classical
  exact Fintype.ofEquiv (V → Bool)
    { toFun := fun f ↦ {a | f a = true}
      invFun := fun s a ↦ decide (a ∈ s)
      left_inv := fun f ↦ by funext a; simp
      right_inv := fun s ↦ by ext a; simp }

/-- Stage-1 structural condition (`Exog ∘ Term`): every marginalized vertex has in-degree `0` and
every selected vertex has out-degree `0`. -/
def CausalGraph.IsExogTerm {V : Type u} (G : CausalGraph V) : Prop :=
  (∀ (u : G.Vertex) (m : G.M), ¬ G.graph.Adj u (.marg m)) ∧
    (∀ (s : G.S) (w : G.Vertex), ¬ G.graph.Adj (.sel s) w)

lemma CausalGraph.isExogTerm_def {V : Type u} (G : CausalGraph V) :
    G.IsExogTerm =
      ((∀ (u : G.Vertex) (m : G.M), ¬ G.graph.Adj u (.marg m)) ∧
        (∀ (s : G.S) (w : G.Vertex), ¬ G.graph.Adj (.sel s) w)) := by rfl

/-- In any graph where marginalized vertices have no incoming edges and selected vertices have no
outgoing edges, every non-empty directed walk between visible vertices uses exclusively visible
vertices. -/
lemma transGen_vis_of_source_marg_sink_sel {V M S : Type u} {g : Digraph (CausalVertex V M S)}
    (hM : ∀ u m, ¬ g.Adj u (.marg m)) (hS : ∀ s w, ¬ g.Adj (.sel s) w)
    {a b : V} (h : Relation.TransGen g.Adj (.vis a) (.vis b)) :
    Relation.TransGen (fun x y : V ↦ g.Adj (.vis x) (.vis y)) a b := by
  have haux : ∀ {u w : CausalVertex V M S}, Relation.TransGen g.Adj u w →
      ∀ a b : V, u = .vis a → w = .vis b →
        Relation.TransGen (fun x y : V ↦ g.Adj (.vis x) (.vis y)) a b := by
    intro u w htr
    induction htr with
    | single huw =>
      rintro a b rfl rfl
      exact Relation.TransGen.single huw
    | @tail z _ hux hzw ih =>
      rintro a b rfl rfl
      cases z with
      | vis c => exact Relation.TransGen.tail (ih a c rfl rfl) hzw
      | marg m =>
        cases hux with
        | single h1 => exact (hM _ m h1).elim
        | tail _ h2 => exact (hM _ m h2).elim
      | sel s => exact (hS s _ hzw).elim
  exact haux h a b rfl rfl

/-- Any `Digraph (CausalVertex V M S)` whose marginalized vertices are sources, whose selected
vertices are sinks, and whose visible-to-visible edges embed into an acyclic graph is acyclic. -/
lemma isAcyclic_of_source_marg_sink_sel {V M S : Type u} {g : Digraph (CausalVertex V M S)}
    (hM : ∀ u m, ¬ g.Adj u (.marg m)) (hS : ∀ s w, ¬ g.Adj (.sel s) w)
    {D : Digraph V} (hD : D.IsAcyclic) (hVis : ∀ a b : V, g.Adj (.vis a) (.vis b) → D.Adj a b) :
    g.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro w hcyc
  cases w with
  | vis a =>
    have hva := transGen_vis_of_source_marg_sink_sel hM hS hcyc
    have hDa : ∀ {x y : V}, Relation.TransGen (fun x y : V ↦ g.Adj (.vis x) (.vis y)) x y →
        Relation.TransGen D.Adj x y := by
      intro x y hxy
      induction hxy with
      | single h1 => exact Relation.TransGen.single (hVis _ _ h1)
      | tail _ h2 ih => exact Relation.TransGen.tail ih (hVis _ _ h2)
    exact hD.not_transGen_self a (hDa hva)
  | marg m =>
    cases hcyc with
    | single h1 => exact hM _ m h1
    | tail _ h2 => exact hM _ m h2
  | sel s =>
    have hfirst : ∀ {u z : CausalVertex V M S}, Relation.TransGen g.Adj u z → ∃ y, g.Adj u y := by
      intro u z htr
      induction htr with
      | single h1 => exact ⟨_, h1⟩
      | tail _ _ ih => exact ih
    obtain ⟨y, hy⟩ := hfirst hcyc
    exact hS s y hy

/-- Visible-induced digraph of a `CausalDAG V` is acyclic. -/
lemma CausalDAG.visDigraph_isAcyclic {V : Type u} (D : CausalDAG V) :
    ({ Adj := fun a b : V ↦ D.graph.Adj (.vis a) (.vis b) } : Digraph V).IsAcyclic := by
  let φ : Digraph.Hom ({ Adj := fun a b : V ↦ D.graph.Adj (.vis a) (.vis b) } : Digraph V)
      D.graph := { toFun := CausalVertex.vis, map_rel' := fun h ↦ h }
  exact φ.isAcyclic_of_codomain D.acyclic

/-! ### Section 4, Step 1: Terminalization (`Term`) and Exogenization (`Exog`) -/

/-- Terminalize a single selected vertex `s : D.S` (`D_{\underline{s}}`, `prop_terminalizing`). -/
@[expose] def termAt {V : Type u} (D : CausalDAG V) (s : D.S) : CausalDAG V where
  M := D.M
  S := D.S
  graph := { Adj := fun u w ↦ D.graph.Adj u w ∧ u ≠ .sel s }
  acyclic := D.acyclic.anti fun _ _ h ↦ h.1

@[simp]
lemma termAt_adj {V : Type u} (D : CausalDAG V) (s : D.S) (u w : D.Vertex) :
    (termAt D s).graph.Adj u w ↔ D.graph.Adj u w ∧ u ≠ .sel s := by rfl

/-- Global `Term` transformation (`prop_exog_term`): remove all outgoing edges from `S`. -/
@[expose] def term {V : Type u} (D : CausalDAG V) : CausalDAG V where
  M := D.M
  S := D.S
  graph := { Adj := fun u w ↦ D.graph.Adj u w ∧ ∀ s : D.S, u ≠ .sel s }
  acyclic := D.acyclic.anti fun _ _ h ↦ h.1

@[simp]
lemma term_adj {V : Type u} (D : CausalDAG V) (u w : D.Vertex) :
    (term D).graph.Adj u w ↔ D.graph.Adj u w ∧ ∀ s : D.S, u ≠ .sel s := by rfl

/-- Exogenize a single marginalized vertex `m : D.M` (`r_m(D)`, `prop_exogenizing_interv`). -/
@[expose] def exogAt {V : Type u} (D : CausalDAG V) (m : D.M) : CausalDAG V where
  M := D.M
  S := D.S
  graph :=
    { Adj := fun u w ↦
        w ≠ .marg m ∧ (D.graph.Adj u w ∨ (D.graph.Adj u (.marg m) ∧ D.graph.Adj (.marg m) w)) }
  acyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hcyc
    have hsub : ∀ {x y : D.Vertex},
        Relation.TransGen (fun u w ↦ w ≠ .marg m ∧
          (D.graph.Adj u w ∨ (D.graph.Adj u (.marg m) ∧ D.graph.Adj (.marg m) w))) x y →
        Relation.TransGen D.graph.Adj x y := by
      intro x y htr
      induction htr with
      | single h1 =>
        rcases h1.2 with hdir | ⟨h1a, h1b⟩
        · exact Relation.TransGen.single hdir
        · exact Relation.TransGen.tail (Relation.TransGen.single h1a) h1b
      | tail _ h2 ih =>
        rcases h2.2 with hdir | ⟨h2a, h2b⟩
        · exact Relation.TransGen.tail ih hdir
        · exact Relation.TransGen.tail (Relation.TransGen.tail ih h2a) h2b
    exact D.acyclic.not_transGen_self v (hsub hcyc)

@[simp]
lemma exogAt_adj {V : Type u} (D : CausalDAG V) (m : D.M) (u w : D.Vertex) :
    (exogAt D m).graph.Adj u w ↔
      w ≠ .marg m ∧ (D.graph.Adj u w ∨ (D.graph.Adj u (.marg m) ∧ D.graph.Adj (.marg m) w)) := by
  rfl

/-- Global `Exog` transformation (`prop_exog_term`): sequentially exogenize all `m ∈ M`. -/
@[expose] def exog {V : Type u} (D : CausalDAG V) : CausalDAG V where
  M := D.M
  S := D.S
  graph :=
    { Adj := fun u w ↦
        (∀ m' : D.M, w ≠ .marg m') ∧
          (D.graph.Adj u w ∨ ∃ m₁ m₂ : D.M,
            D.graph.Adj u (.marg m₁) ∧
            Relation.ReflTransGen (fun a b : D.M ↦ D.graph.Adj (.marg a) (.marg b)) m₁ m₂ ∧
            D.graph.Adj (.marg m₂) w) }
  acyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hcyc
    have hM : ∀ {x : D.Vertex} {m₁ m₂ : D.M},
        Relation.TransGen D.graph.Adj x (.marg m₁) →
        Relation.ReflTransGen (fun a b : D.M ↦ D.graph.Adj (.marg a) (.marg b)) m₁ m₂ →
        Relation.TransGen D.graph.Adj x (.marg m₂) := by
      intro x m₁ m₂ hx hr
      induction hr with
      | refl => exact hx
      | tail _ hab ih => exact Relation.TransGen.tail ih hab
    have hstep : ∀ {x y : D.Vertex},
        (D.graph.Adj x y ∨ ∃ m₁ m₂ : D.M,
          D.graph.Adj x (.marg m₁) ∧
          Relation.ReflTransGen (fun a b : D.M ↦ D.graph.Adj (.marg a) (.marg b)) m₁ m₂ ∧
          D.graph.Adj (.marg m₂) y) →
        Relation.TransGen D.graph.Adj x y := by
      rintro x y (hdir | ⟨m₁, m₂, h1, hmid, h2⟩)
      · exact Relation.TransGen.single hdir
      · exact Relation.TransGen.tail (hM (Relation.TransGen.single h1) hmid) h2
    have hsub : ∀ {x y : D.Vertex},
        Relation.TransGen (fun u w ↦ (∀ m' : D.M, w ≠ .marg m') ∧
          (D.graph.Adj u w ∨ ∃ m₁ m₂ : D.M,
            D.graph.Adj u (.marg m₁) ∧
            Relation.ReflTransGen (fun a b : D.M ↦ D.graph.Adj (.marg a) (.marg b)) m₁ m₂ ∧
            D.graph.Adj (.marg m₂) w)) x y →
        Relation.TransGen D.graph.Adj x y := by
      intro x y htr
      induction htr with
      | single h1 => exact hstep h1.2
      | tail _ h2 ih => exact Relation.TransGen.trans ih (hstep h2.2)
    exact D.acyclic.not_transGen_self v (hsub hcyc)

@[simp]
lemma exog_adj {V : Type u} (D : CausalDAG V) (u w : D.Vertex) :
    (exog D).graph.Adj u w ↔
      (∀ m' : D.M, w ≠ .marg m') ∧
        (D.graph.Adj u w ∨ ∃ m₁ m₂ : D.M,
          D.graph.Adj u (.marg m₁) ∧
          Relation.ReflTransGen (fun a b : D.M ↦ D.graph.Adj (.marg a) (.marg b)) m₁ m₂ ∧
          D.graph.Adj (.marg m₂) w) := by rfl

/-- `exog (term D)` satisfies `IsExogTerm`. -/
lemma isExogTerm_exog_term {V : Type u} (D : CausalDAG V) :
    (exog (term D)).toCausalGraph.IsExogTerm := by
  refine ⟨fun u m h ↦ h.1 m rfl, fun s w h ↦ ?_⟩
  rcases h.2 with hdir | ⟨m₁, _, h1, _, _⟩
  · exact hdir.2 s rfl
  · exact h1.2 s rfl

/-! ### Section 4, Step 2: Merging (`MergeM` and `MergeS`) -/

/-- Two marginalized vertices share a common selected child (`ch(m₁) ∩ ch(m₂) ∩ S ≠ ∅`). -/
@[expose] def CausalGraph.SharesSelChild {V : Type u} (G : CausalGraph V) (m₁ m₂ : G.M) : Prop :=
  ∃ s : G.S, G.graph.Adj (.marg m₁) (.sel s) ∧ G.graph.Adj (.marg m₂) (.sel s)

/-- Two selected vertices share a common marginalized parent (`pa(s₁) ∩ pa(s₂) ∩ M ≠ ∅`). -/
@[expose] def CausalGraph.SharesMargParent {V : Type u} (G : CausalGraph V) (s₁ s₂ : G.S) : Prop :=
  ∃ m : G.M, G.graph.Adj (.marg m) (.sel s₁) ∧ G.graph.Adj (.marg m) (.sel s₂)

/-- Stage-2 structural condition (`MergeS ∘ MergeM ∘ Exog ∘ Term`). -/
@[expose] def CausalGraph.IsMerged {V : Type u} (G : CausalGraph V) : Prop :=
  G.IsExogTerm ∧
    (∀ (m₁ m₂ : G.M), G.SharesSelChild m₁ m₂ → m₁ = m₂) ∧
    (∀ (s₁ s₂ : G.S), G.SharesMargParent s₁ s₂ → s₁ = s₂)

/-- Quotient a `CausalDAG V` along a relation `rM` on `D.M`. -/
@[expose] noncomputable def quotMargDAG {V : Type u} (D : CausalDAG V) (rM : D.M → D.M → Prop) :
    CausalDAG V :=
  let _ : Fintype (Quot rM) := fintypeQuot rM
  let g : Digraph (CausalVertex V (Quot rM) D.S) :=
    { Adj := fun u w ↦ match u, w with
        | .vis a, .vis b => D.graph.Adj (.vis a) (.vis b)
        | .vis a, .sel s => D.graph.Adj (.vis a) (.sel s)
        | .marg q, .vis b => ∃ m : D.M, Quot.mk rM m = q ∧ D.graph.Adj (.marg m) (.vis b)
        | .marg q, .sel s => ∃ m : D.M, Quot.mk rM m = q ∧ D.graph.Adj (.marg m) (.sel s)
        | _, _ => False }
  { M := Quot rM
    S := D.S
    graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel
      (fun u _ ↦ by cases u <;> simp [g])
      (fun _ w ↦ by cases w <;> simp [g])
      D.visDigraph_isAcyclic (fun _ _ h ↦ h) }

/-- Merge a pair `m₁, m₂ : D.M` of marginalized vertices (`le:merging-endovars-projection`). -/
@[expose] noncomputable def mergeMAt {V : Type u} (D : CausalDAG V) (m₁ m₂ : D.M) : CausalDAG V :=
  quotMargDAG D (fun a b ↦ a = m₁ ∧ b = m₂)

/-- Global `MergeM` transformation (`prop_merging`a). -/
@[expose] noncomputable def mergeM {V : Type u} (D : CausalDAG V) : CausalDAG V :=
  quotMargDAG D D.toCausalGraph.SharesSelChild

/-- Quotient a `CausalDAG V` along a relation `rS` on `D.S` (dual to `quotMargDAG`). -/
@[expose] noncomputable def quotSelDAG {V : Type u} (D : CausalDAG V) (rS : D.S → D.S → Prop) :
    CausalDAG V :=
  let _ : Fintype (Quot rS) := fintypeQuot rS
  let g : Digraph (CausalVertex V D.M (Quot rS)) :=
    { Adj := fun u w ↦ match u, w with
        | .vis a, .vis b => D.graph.Adj (.vis a) (.vis b)
        | .marg m, .vis b => D.graph.Adj (.marg m) (.vis b)
        | .vis a, .sel q => ∃ s : D.S, Quot.mk rS s = q ∧ D.graph.Adj (.vis a) (.sel s)
        | .marg m, .sel q => ∃ s : D.S, Quot.mk rS s = q ∧ D.graph.Adj (.marg m) (.sel s)
        | _, _ => False }
  { M := D.M
    S := Quot rS
    graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel
      (fun u _ ↦ by cases u <;> simp [g])
      (fun _ w ↦ by cases w <;> simp [g])
      D.visDigraph_isAcyclic (fun _ _ h ↦ h) }

/-- Merge a pair `s₁, s₂ : D.S` of selected vertices (`le:merging-selected-projection`). -/
@[expose] noncomputable def mergeSAt {V : Type u} (D : CausalDAG V) (s₁ s₂ : D.S) : CausalDAG V :=
  quotSelDAG D (fun a b ↦ a = s₁ ∧ b = s₂)

/-- Global `MergeS` transformation (`prop_merging`b). -/
@[expose] noncomputable def mergeS {V : Type u} (D : CausalDAG V) : CausalDAG V :=
  quotSelDAG D D.toCausalGraph.SharesMargParent

/-! ### Section 4, Step 3: Splitting `m → s` edges (`SplitM->S`) -/

/-- An edge `m → s` is a special-edge pair if `s` has a unique visible parent and `m` has a unique
visible child (`prop:splitarrows`). -/
@[expose] def CausalGraph.IsSpecialPair {V : Type u} (G : CausalGraph V)
    (m : G.M) (s : G.S) : Prop :=
  G.graph.Adj (.marg m) (.sel s) ∧
    (∃! a : V, a ∈ G.visParentsSel s) ∧ (∃! b : V, b ∈ G.visChildrenMarg m)

/-- Stage-3 structural condition (`SplitM->S ∘ MergeS ∘ MergeM ∘ Exog ∘ Term`). -/
@[expose] def CausalGraph.IsSplit {V : Type u} (G : CausalGraph V) : Prop :=
  G.IsMerged ∧ ∀ (m : G.M) (s : G.S), G.graph.Adj (.marg m) (.sel s) → G.IsSpecialPair m s

/-- Split a single `m → s` edge (`prop:splitarrows`). -/
@[expose] noncomputable def splitMtoSAt {V : Type u} [Fintype V] (D : CausalDAG V)
    (m : D.M) (s : D.S) : CausalDAG V :=
  let _ := Classical.decPred (· ∈ D.visParentsSel s)
  let _ := Classical.decPred (· ∈ D.visChildrenMarg m)
  let Pair := D.visParentsSel s × D.visChildrenMarg m
  let g : Digraph (CausalVertex V (D.M ⊕ Pair) (D.S ⊕ Pair)) :=
    { Adj := fun u w ↦ match u, w with
        | .vis a, .vis b => D.graph.Adj (.vis a) (.vis b)
        | .vis a, .sel (.inl s') => D.graph.Adj (.vis a) (.sel s')
        | .marg (.inl m'), .vis b => D.graph.Adj (.marg m') (.vis b)
        | .marg (.inl m'), .sel (.inl s') =>
            D.graph.Adj (.marg m') (.sel s') ∧ ¬ (m' = m ∧ s' = s)
        | .vis a, .sel (.inr p) => a = p.1.1
        | .marg (.inr p), .sel (.inr p') => p = p'
        | .marg (.inr p), .vis b => b = p.2.1
        | _, _ => False }
  { M := D.M ⊕ Pair
    S := D.S ⊕ Pair
    graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel
      (fun u _ ↦ by cases u <;> simp [g])
      (fun _ w ↦ by cases w <;> simp [g])
      D.visDigraph_isAcyclic (fun _ _ h ↦ h) }

/-- Non-special `m → s` edges targeted by `splitMtoS`. -/
abbrev CausalGraph.NonSpecialMS {V : Type u} (G : CausalGraph V) : Type u :=
  {p : G.M × G.S // G.graph.Adj (.marg p.1) (.sel p.2) ∧ ¬ G.IsSpecialPair p.1 p.2}

/-- Triple `(p, a, b)` added as a special edge during global `splitMtoS`. -/
abbrev CausalGraph.SplitTriple {V : Type u} (G : CausalGraph V) : Type u :=
  Σ p : G.NonSpecialMS, G.visParentsSel p.1.2 × G.visChildrenMarg p.1.1

/-- Global `SplitM->S` transformation (`prop:splitarrows`). -/
@[expose] noncomputable def splitMtoS {V : Type u} [Fintype V] (D : CausalDAG V) : CausalDAG V :=
  let _ := Classical.propDecidable
  let T := D.toCausalGraph.SplitTriple
  let g : Digraph (CausalVertex V (D.M ⊕ T) (D.S ⊕ T)) :=
    { Adj := fun u w ↦ match u, w with
        | .vis a, .vis b => D.graph.Adj (.vis a) (.vis b)
        | .vis a, .sel (.inl s') => D.graph.Adj (.vis a) (.sel s')
        | .marg (.inl m'), .vis b => D.graph.Adj (.marg m') (.vis b)
        | .marg (.inl m'), .sel (.inl s') => D.toCausalGraph.IsSpecialPair m' s'
        | .vis a, .sel (.inr t) => a = t.2.1.1
        | .marg (.inr t), .sel (.inr t') => t = t'
        | .marg (.inr t), .vis b => b = t.2.2.1
        | _, _ => False }
  { M := D.M ⊕ T
    S := D.S ⊕ T
    graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel
      (fun u _ ↦ by cases u <;> simp [g])
      (fun _ w ↦ by cases w <;> simp [g])
      D.visDigraph_isAcyclic (fun _ _ h ↦ h) }

/-! ### Section 4, Step 4: Converting directed edges into special edges (`ToSpecial`) -/

/-- Visible vertex `a` has at least one selected child in `G`. -/
@[expose] def CausalGraph.HasSelChild {V : Type u} (G : CausalGraph V) (a : V) : Prop :=
  ∃ s : G.S, G.graph.Adj (.vis a) (.sel s)

/-- Visible vertex `b` has at least one marginalized parent in `G`. -/
@[expose] def CausalGraph.HasMargParent {V : Type u} (G : CausalGraph V) (b : V) : Prop :=
  ∃ m : G.M, G.graph.Adj (.marg m) (.vis b)

/-- A visible-to-visible edge `a → b` is convertible by `ToSpecial` if `a` has a selected child and
`b` has a marginalized parent (`lemma_interchangeedges`). -/
@[expose] def CausalGraph.IsConvertibleVisEdge {V : Type u} (G : CausalGraph V)
    (a b : V) : Prop :=
  G.graph.Adj (.vis a) (.vis b) ∧ G.HasSelChild a ∧ G.HasMargParent b

/-- Stage-4 structural condition (`ToSpecial ∘ SplitM->S ∘ MergeS ∘ MergeM ∘ Exog ∘ Term`). -/
@[expose] def CausalGraph.IsToSpecial {V : Type u} (G : CausalGraph V) : Prop :=
  G.IsSplit ∧ ∀ a b : V, ¬ G.IsConvertibleVisEdge a b

/-- Replace a single visible edge `a → b` with a special edge `a → s_{ab} ← m_{ab} → b`
(`lemma_interchangeedges`). -/
@[expose] def toSpecialAt {V : Type u} (D : CausalDAG V) (a₀ b₀ : V) : CausalDAG V :=
  let g : Digraph (CausalVertex V (D.M ⊕ PUnit) (D.S ⊕ PUnit)) :=
    { Adj := fun u w ↦ match u, w with
        | .vis a, .vis b => D.graph.Adj (.vis a) (.vis b) ∧ ¬ (a = a₀ ∧ b = b₀)
        | .vis a, .sel (.inl s) => D.graph.Adj (.vis a) (.sel s)
        | .marg (.inl m), .vis b => D.graph.Adj (.marg m) (.vis b)
        | .marg (.inl m), .sel (.inl s) => D.graph.Adj (.marg m) (.sel s)
        | .vis a, .sel (.inr _) => a = a₀
        | .marg (.inr _), .sel (.inr _) => True
        | .marg (.inr _), .vis b => b = b₀
        | _, _ => False }
  { M := D.M ⊕ PUnit
    S := D.S ⊕ PUnit
    graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel
      (fun u _ ↦ by cases u <;> simp [g])
      (fun _ w ↦ by cases w <;> simp [g])
      D.visDigraph_isAcyclic (fun _ _ h ↦ h.1) }

/-- Convertible visible edge subtype `{e : V × V // G.IsConvertibleVisEdge e.1 e.2}`. -/
abbrev CausalGraph.ConvEdge {V : Type u} (G : CausalGraph V) : Type u :=
  {e : V × V // G.IsConvertibleVisEdge e.1 e.2}

/-- Global `ToSpecial` transformation (`lemma_interchangeedges`). -/
@[expose] noncomputable def toSpecial {V : Type u} [Fintype V] (D : CausalDAG V) : CausalDAG V :=
  let _ := Classical.propDecidable
  let E := D.toCausalGraph.ConvEdge
  let g : Digraph (CausalVertex V (D.M ⊕ E) (D.S ⊕ E)) :=
      { Adj := fun u w ↦ match u, w with
        | .vis a, .vis b =>
            D.graph.Adj (.vis a) (.vis b) ∧ ¬ D.toCausalGraph.IsConvertibleVisEdge a b
        | .vis a, .sel (.inl s) => D.graph.Adj (.vis a) (.sel s)
        | .marg (.inl m), .vis b => D.graph.Adj (.marg m) (.vis b)
        | .marg (.inl m), .sel (.inl s) => D.graph.Adj (.marg m) (.sel s)
        | .vis a, .sel (.inr e) => a = e.1.1
        | .marg (.inr e), .sel (.inr e') => e = e'
        | .marg (.inr e), .vis b => b = e.1.2
        | _, _ => False }
  { M := D.M ⊕ E
    S := D.S ⊕ E
    graph := g
    acyclic := isAcyclic_of_source_marg_sink_sel
      (fun u _ ↦ by cases u <;> simp [g])
      (fun _ w ↦ by cases w <;> simp [g])
      D.visDigraph_isAcyclic (fun _ _ h ↦ h.1) }

/-! ### Section 4, Step 5: Removing redundant vertices (`RmvRedM`, `RmvRedS`, `canonicalize`) -/

/-- Induced sub-DAG of `D` retaining subtypes `{m : D.M // pM m}` and `{s : D.S // pS s}`. -/
@[expose] noncomputable def induceNonVisDAG {V : Type u} (D : CausalDAG V) (pM : D.M → Prop)
    (pS : D.S → Prop) : CausalDAG V :=
  let _ := Classical.decPred pM
  let _ := Classical.decPred pS
  let g : Digraph (CausalVertex V {m : D.M // pM m} {s : D.S // pS s}) :=
    { Adj := fun u w ↦
        D.graph.Adj (CausalVertex.mapNonVis Subtype.val Subtype.val u)
          (CausalVertex.mapNonVis Subtype.val Subtype.val w) }
  { M := {m : D.M // pM m}
    S := {s : D.S // pS s}
    graph := g
    acyclic := by
      let φ : Digraph.Hom g D.graph :=
        { toFun := CausalVertex.mapNonVis Subtype.val Subtype.val, map_rel' := fun h ↦ h }
      exact φ.isAcyclic_of_codomain D.acyclic }

/-- Remove a single marginalized vertex `m₁ : D.M` (`D_{-m₁}`, `prop_remove_redund`a). -/
@[expose] noncomputable def rmvRedMAt {V : Type u} (D : CausalDAG V) (m₁ : D.M) : CausalDAG V :=
  induceNonVisDAG D (fun m ↦ m ≠ m₁) (fun _ ↦ True)

/-- Remove a single selected vertex `s₁ : D.S` (`D_{-s₁}`, `prop_remove_redund`b). -/
@[expose] noncomputable def rmvRedSAt {V : Type u} (D : CausalDAG V) (s₁ : D.S) : CausalDAG V :=
  induceNonVisDAG D (fun _ ↦ True) (fun s ↦ s ≠ s₁)

/-- Maximal child-sets among marginalized vertices of `G`. -/
abbrev CausalGraph.MaxMargChildSet {V : Type u} (G : CausalGraph V) : Set (Set G.Vertex) :=
  {C | Maximal (fun A ↦ ∃ m : G.M, G.children (.marg m) = A) C}

/-- Maximal parent-sets among selected vertices of `G`. -/
abbrev CausalGraph.MaxSelParentSet {V : Type u} (G : CausalGraph V) : Set (Set G.Vertex) :=
  {P | Maximal (fun A ↦ ∃ s : G.S, G.parents (.sel s) = A) P}

/-- Global `RmvRedM` transformation (`prop_remove_redund`a): retain one representative marginalized
vertex for each maximal child-set `ch_D(m)`. -/
@[expose] noncomputable def rmvRedM {V : Type u} (D : CausalDAG V) : CausalDAG V :=
  induceNonVisDAG D
    (fun m ↦ ∃ C : D.toCausalGraph.MaxMargChildSet,
      Classical.choose (Set.mem_ofPred.mp C.2).prop = m)
    (fun _ ↦ True)

/-- Global `RmvRedS` transformation (`prop_remove_redund`b): retain one representative selected
vertex for each maximal parent-set `pa_D(s)`. -/
@[expose] noncomputable def rmvRedS {V : Type u} (D : CausalDAG V) : CausalDAG V :=
  induceNonVisDAG D
    (fun _ ↦ True)
    (fun s ↦ ∃ P : D.toCausalGraph.MaxSelParentSet,
      Classical.choose (Set.mem_ofPred.mp P.2).prop = s)

/-- Irredundancy of marginalized and selected vertices (`prop_remove_redund`). -/
@[expose] def CausalGraph.IsIrredundant {V : Type u} (G : CausalGraph V) : Prop :=
  (∀ m₁ m₂ : G.M, G.children (.marg m₁) ⊆ G.children (.marg m₂) → m₁ = m₂) ∧
    (∀ s₁ s₂ : G.S, G.parents (.sel s₁) ⊆ G.parents (.sel s₂) → s₁ = s₂)

/-- Full canonicalization pipeline (`smdag_arXiv.tex:902`):
`RmvRedS ∘ RmvRedM ∘ ToSpecial ∘ SplitM->S ∘ MergeS ∘ MergeM ∘ Exog ∘ Term`. -/
@[expose] noncomputable def canonicalize {V : Type u} [Fintype V] (D : CausalDAG V) :
    CausalDAG V :=
  rmvRedS (rmvRedM (toSpecial (splitMtoS (mergeS (mergeM (exog (term D)))))))

/-- A `CausalDAG V` is a *canonical DAG* (`smdag_arXiv.tex:901-906`) if it is isomorphic up to
renaming non-visible vertices to `canonicalize D`. -/
def IsCanonicalDAG {V : Type u} [Fintype V] (D : CausalDAG V) : Prop :=
  Nonempty (D.toCausalGraph.NonVisIso (canonicalize D).toCausalGraph)

lemma isCanonicalDAG_def {V : Type u} [Fintype V] (D : CausalDAG V) :
    IsCanonicalDAG D = Nonempty (D.toCausalGraph.NonVisIso (canonicalize D).toCausalGraph) := by
  rfl

/-! ### Section 5: Independence systems and selected-marginalized directed graphs (smDGs) -/

/-- An *independence system* over `V` (`smdag_arXiv.tex:925-930`): a collection of subsets (faces)
containing `∅` and closed downward under subset inclusion (`IsLowerSet`). -/
@[ext]
structure IndependenceSystem (V : Type u) : Type u where
  /-- Collection of faces of the independence system. -/
  faces : Set (Set V)
  /-- The empty set is always a face. -/
  empty_mem : ∅ ∈ faces
  /-- Downward closure: if `B ∈ faces` and `A ⊆ B`, then `A ∈ faces`. -/
  isLowerSet : IsLowerSet faces

instance instSetLikeIndependenceSystem (V : Type u) : SetLike (IndependenceSystem V) (Set V) where
  coe := IndependenceSystem.faces
  coe_injective _ _ h := IndependenceSystem.ext h

@[simp]
lemma IndependenceSystem.mem_mk {V : Type u} {F : Set (Set V)} {h0 : ∅ ∈ F} {hl : IsLowerSet F}
    {A : Set V} : A ∈ (⟨F, h0, hl⟩ : IndependenceSystem V) ↔ A ∈ F := by rfl

@[simp]
lemma IndependenceSystem.empty_mem_iff {V : Type u} (B : IndependenceSystem V) : ∅ ∈ B :=
  B.empty_mem

/-- Subset closure of faces in an `IndependenceSystem`. -/
lemma IndependenceSystem.subset_mem {V : Type u} (B : IndependenceSystem V) {A C : Set V}
    (hC : C ∈ B) (hAC : A ⊆ C) : A ∈ B :=
  B.isLowerSet hAC hC

/-- A vertex `v : V` belongs to *some* face of `B` if and only if `{v} ∈ B`. -/
lemma IndependenceSystem.exists_mem_iff_singleton_mem {V : Type u} (B : IndependenceSystem V)
    (v : V) : (∃ A ∈ B, v ∈ A) ↔ {v} ∈ B :=
  ⟨fun ⟨_, hA, hv⟩ ↦ B.subset_mem hA (Set.singleton_subset_iff.mpr hv),
   fun hv ↦ ⟨{v}, hv, Set.mem_singleton v⟩⟩

/-- Downward subset closure `cl(A) = {B | B ⊆ A}` of a vertex set `A` (`smdag_arXiv.tex:983`). -/
def setClosure {V : Type u} (A : Set V) : Set (Set V) :=
  {B | B ⊆ A}

@[simp]
lemma mem_setClosure_iff {V : Type u} {A B : Set V} : B ∈ setClosure A ↔ B ⊆ A := by rfl

/-- Independence system generated by `⋃_{C ∈ gen} cl(C) ∪ {∅}`. -/
def IndependenceSystem.ofGenerator {V : Type u} (gen : Set (Set V)) : IndependenceSystem V where
  faces := {A | A = ∅ ∨ ∃ C ∈ gen, A ⊆ C}
  empty_mem := Or.inl rfl
  isLowerSet C A hAC hC := by
    rcases hC with rfl | ⟨D, hD, hCD⟩
    · exact Or.inl (Set.eq_empty_of_subset hAC rfl)
    · exact Or.inr ⟨D, hD, hAC.trans hCD⟩

@[simp]
lemma IndependenceSystem.mem_ofGenerator_iff {V : Type u} {gen : Set (Set V)} {A : Set V} :
    A ∈ IndependenceSystem.ofGenerator gen ↔ A = ∅ ∨ ∃ C ∈ gen, A ⊆ C := by rfl

/-- Maximal faces of an independence system (`smdag_arXiv.tex:929`). -/
def IndependenceSystem.maximalFaces {V : Type u} (B : IndependenceSystem V) : Set (Set V) :=
  {A | Maximal (· ∈ B) A}

@[simp]
lemma IndependenceSystem.mem_maximalFaces_iff {V : Type u} {B : IndependenceSystem V} {A : Set V} :
    A ∈ B.maximalFaces ↔ Maximal (· ∈ B) A := by rfl

/-- Nonempty maximal faces of `B` (corresponding to face vertices in `def_inverse_slp`). -/
def IndependenceSystem.nonemptyMaxFaces {V : Type u} (B : IndependenceSystem V) : Set (Set V) :=
  {A | A ∈ B.maximalFaces ∧ A.Nonempty}

@[simp]
lemma IndependenceSystem.mem_nonemptyMaxFaces_iff {V : Type u} {B : IndependenceSystem V}
    {A : Set V} : A ∈ B.nonemptyMaxFaces ↔ A ∈ B.maximalFaces ∧ A.Nonempty := by rfl

/-- A *selected-marginalized directed graph* (smDG) `(V, E, L, S)` (`def_smgraph`,
`smdag_arXiv.tex:951-957`). -/
@[ext]
structure SmDG (V : Type u) : Type u where
  /-- Directed structure `(V, E)` (allowed to contain cycles and self-loops `v → v`). -/
  dirGraph : Digraph V
  /-- Marginalized independence system `L`. -/
  margSys : IndependenceSystem V
  /-- Selected independence system `S`. -/
  selSys : IndependenceSystem V

/-- Parents `pa_G(b)` in the directed structure of an smDG (`smdag_arXiv.tex:961`). -/
def SmDG.parents {V : Type u} (G : SmDG V) (b : V) : Set V :=
  G.dirGraph.inNeighborSet b

@[simp]
lemma SmDG.mem_parents_iff {V : Type u} {G : SmDG V} {a b : V} :
    a ∈ G.parents b ↔ G.dirGraph.Adj a b := by rfl

/-- Children `ch_G(a)` in the directed structure of an smDG. -/
def SmDG.children {V : Type u} (G : SmDG V) (a : V) : Set V :=
  G.dirGraph.outNeighborSet a

@[simp]
lemma SmDG.mem_children_iff {V : Type u} {G : SmDG V} {a b : V} :
    b ∈ G.children a ↔ G.dirGraph.Adj a b := by rfl

/-- Induced sub-smDG `G_{V'}` on a vertex subset `V' : Set V` (`smdag_arXiv.tex:965-967`). -/
@[expose] def SmDG.induce {V : Type u} (G : SmDG V) (V' : Set V) : SmDG V' where
  dirGraph := G.dirGraph.induce V'
  margSys :=
    { faces := {A | Subtype.val '' A ∈ G.margSys}
      empty_mem := by simp
      isLowerSet _ _ hAB hA := G.margSys.subset_mem hA (Set.image_mono hAB) }
  selSys :=
    { faces := {A | Subtype.val '' A ∈ G.selSys}
      empty_mem := by simp
      isLowerSet _ _ hAB hA := G.selSys.subset_mem hA (Set.image_mono hAB) }

/-- Direct selected-latent projection formula on a `CausalGraph V` (`def:slp-special-case`). -/
@[expose] def slpOfGraph {V : Type u} (G : CausalGraph V) : SmDG V where
  dirGraph :=
    { Adj := fun a b ↦
        G.graph.Adj (.vis a) (.vis b) ∨
          ∃ (m : G.M) (s : G.S),
            G.graph.Adj (.vis a) (.sel s) ∧
            G.graph.Adj (.marg m) (.sel s) ∧
            G.graph.Adj (.marg m) (.vis b) }
  margSys := IndependenceSystem.ofGenerator (Set.range G.visChildrenMarg)
  selSys := IndependenceSystem.ofGenerator (Set.range G.visParentsSel)

/-- Selected-latent projection `slp(D, V | S)` of any `CausalDAG V` (`def:slp-special-case`). -/
noncomputable def slp {V : Type u} [Fintype V] (D : CausalDAG V) : SmDG V :=
  slpOfGraph (canonicalize D).toCausalGraph

lemma slp_def {V : Type u} [Fintype V] (D : CausalDAG V) :
    slp D = slpOfGraph (canonicalize D).toCausalGraph := by rfl

/-- A directed edge `a → b` of `G` is a *special edge* (`def_inverse_slp` Step 1) if
`{a} ∈ G.selSys` and `{b} ∈ G.margSys`. -/
def SmDG.IsSpecialEdge {V : Type u} (G : SmDG V) (a b : V) : Prop :=
  G.dirGraph.Adj a b ∧ {a} ∈ G.selSys ∧ {b} ∈ G.margSys

@[simp]
lemma SmDG.isSpecialEdge_iff {V : Type u} {G : SmDG V} {a b : V} :
    G.IsSpecialEdge a b ↔ G.dirGraph.Adj a b ∧ {a} ∈ G.selSys ∧ {b} ∈ G.margSys := by rfl

/-- A directed edge `a → b` of `G` is an *ordinary* edge (`def_inverse_slp` Step 2). -/
def SmDG.IsOrdinaryEdge {V : Type u} (G : SmDG V) (a b : V) : Prop :=
  G.dirGraph.Adj a b ∧ ¬ ({a} ∈ G.selSys ∧ {b} ∈ G.margSys)

@[simp]
lemma SmDG.isOrdinaryEdge_iff {V : Type u} {G : SmDG V} {a b : V} :
    G.IsOrdinaryEdge a b ↔ G.dirGraph.Adj a b ∧ ¬ ({a} ∈ G.selSys ∧ {b} ∈ G.margSys) := by rfl

/-- Subtype of special edges `(a, b)` of `G`. -/
abbrev SmDG.SpecialEdgeType {V : Type u} (G : SmDG V) : Type u :=
  {e : V × V // G.IsSpecialEdge e.1 e.2}

/-- Subtype of nonempty maximal marginalized faces of `G`. -/
abbrev SmDG.MargFaceType {V : Type u} (G : SmDG V) : Type u :=
  {A : Set V // A ∈ G.margSys.nonemptyMaxFaces}

/-- Subtype of nonempty maximal selected faces of `G`. -/
abbrev SmDG.SelFaceType {V : Type u} (G : SmDG V) : Type u :=
  {A : Set V // A ∈ G.selSys.nonemptyMaxFaces}

/-- Canonical graph `can(G)` associated with an smDG `G` (`def_inverse_slp`). -/
@[expose] noncomputable def SmDG.canGraph {V : Type u} [Fintype V] (G : SmDG V) : CausalGraph V :=
  let _ : Fintype (Set V) := fintypeSet V
  let _ := Classical.propDecidable
  { M := G.SpecialEdgeType ⊕ G.MargFaceType
    S := G.SpecialEdgeType ⊕ G.SelFaceType
    graph :=
      { Adj := fun u w ↦ match u, w with
          | .vis a, .vis b => G.IsOrdinaryEdge a b
          | .vis a, .sel (.inl e) => a = e.1.1
          | .marg (.inl e), .sel (.inl e') => e = e'
          | .marg (.inl e), .vis b => b = e.1.2
          | .marg (.inr A), .vis b => b ∈ A.1
          | .vis a, .sel (.inr B) => a ∈ B.1
          | _, _ => False } }

/-- An smDG `G` is *liftable* (`smdag_arXiv.tex:1141-1143`) if `can(G)` is acyclic. -/
def SmDG.IsLiftable {V : Type u} [Fintype V] (G : SmDG V) : Prop :=
  G.canGraph.graph.IsAcyclic

lemma SmDG.isLiftable_def {V : Type u} [Fintype V] (G : SmDG V) :
    G.IsLiftable = G.canGraph.graph.IsAcyclic := by rfl

@[simp]
lemma SmDG.isLiftable_iff {V : Type u} [Fintype V] {G : SmDG V} :
    G.IsLiftable ↔ G.canGraph.graph.IsAcyclic := by rfl

/-- Canonical DAG associated with a liftable smDG `G` (`def_inverse_slp`). -/
@[expose] noncomputable def SmDG.canDAG {V : Type u} [Fintype V] (G : SmDG V)
    (h : G.IsLiftable) : CausalDAG V where
  toCausalGraph := G.canGraph
  acyclic := SmDG.isLiftable_iff.mp h

/-- Observational dominance between liftable smDGs (`smdag_arXiv.tex:1282-1285`). -/
@[expose] def SmDG.ObsDominates {V : Type u} [Fintype V] (G G' : SmDG V)
    (hG : G.IsLiftable) (hG' : G'.IsLiftable) (α : V → Type v) [∀ a, Fintype (α a)] : Prop :=
  Papers.arxiv_2509_20433.ObsDominates (G.canDAG hG) (G'.canDAG hG') α

/-- Observational equivalence between liftable smDGs (`smdag_arXiv.tex:1282-1285`). -/
def SmDG.ObsEquiv {V : Type u} [Fintype V] (G G' : SmDG V)
    (hG : G.IsLiftable) (hG' : G'.IsLiftable) (α : V → Type v) [∀ a, Fintype (α a)] : Prop :=
  Papers.arxiv_2509_20433.ObsEquiv (G.canDAG hG) (G'.canDAG hG') α

@[simp]
lemma SmDG.obsEquiv_iff {V : Type u} [Fintype V] {G G' : SmDG V}
    {hG : G.IsLiftable} {hG' : G'.IsLiftable} {α : V → Type v} [∀ a, Fintype (α a)] :
    SmDG.ObsEquiv G G' hG hG' α ↔
      Papers.arxiv_2509_20433.ObsEquiv (G.canDAG hG) (G'.canDAG hG') α := by rfl

end Papers.arxiv_2509_20433
