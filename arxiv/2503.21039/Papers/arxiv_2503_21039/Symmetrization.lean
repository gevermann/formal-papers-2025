module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2503_21039.Basic

import Mathlib.Tactic.Linarith

/-!
# Multiplier Existence via Graph Symmetrization and Discrete Poincaré Lemma

Formalization of Section 3.5 of `arXiv:2503.21039`, characterizing when a
nonnegative flow-cost pair `(i, ξ)` admits a node multiplier `u : V → ℝ` solving the constitutive
relation `min (i e) (ξ e - gradNode u e) = 0`.

## Main declarations

* Oddness condition: `Papers.arxiv_2503_21039.IsOddOver`, `isOddOver_def`, `IsOddOver.eq_neg`,
  `IsOddOver.mono`, `IsOddOver.self_loop_eq_zero`, `isOddOver_of_isUndirected`,
  `isOddOver_pos_iff_vanish`, `isOddOver_support_iff_vanish`.
* Graph symmetrization: `symDigraph`, `symDigraph_adj`, `symDigraph_mono`, `symDigraph_empty`,
  `symDigraph_eq_self_of_isUndirected`, `isUndirected_symDigraph_univ`, `Edge.toSym`,
  `Edge.revToSym`, `Walk.toSym`, `symEdgeSet`.
* Symmetrized weights & erratum analysis: `symWeight`, `symWeightRepaired`,
  `symWeightRepaired_eq_symWeight_of_asymm`, `symWeightRepaired_isOddOver`,
  `symWeight_isOddOver_of_asymm`, `constitutive_iff_gradNode_le_symWeightRepaired`,
  `constitutive_iff_gradNode_le_symWeight_of_asymm`, `cor_ext_literal_counterexample`.
* Non-negative loop condition & unsigned-metric geodesics: `NonnegLoopCond`,
  `walkLength_eraseLoops_le_of_nonnegLoopCond`, `exists_simple_geodesic_of_nonnegLoopCond`,
  `signedDist_ne_bot_of_nonnegLoopCond`, `signedDist_self_eq_zero_of_nonnegLoopCond`,
  `signedDist_le_of_edge`, `signedDist_ne_top_iff_nonempty_walk`.
* Discrete Poincaré lemma & 1-Lipschitz estimate: `exists_gradNode_le_iff_nonnegLoopCond`,
  `signedDist_neg_le_sub_le_signedDist`.
* Constitutive multiplier characterization: `exists_constitutive_multiplier_iff`,
  `exists_constitutive_multiplier_iff_vanish`, `exists_constitutive_multiplier_iff_of_asymm`,
  `IsConstitutiveSol`, `isConstitutiveSol_iff`, `isConstitutiveSol_iff_of_asymm`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.21039v1`), Section 3.5
(`\label{sec:sym}`, lines 1115–1248):

* Lines 1125–1135 (`\label{eq:hyp1}` and oddness definition): `IsOddOver`,
  `isOddOver_pos_iff_vanish`, `isOddOver_support_iff_vanish`.
* Lines 1139–1156 (graph and weight symmetrization): `symDigraph`, `Edge.toSym`, `Edge.revToSym`,
  `Walk.toSym`, `symWeight`, `symWeightRepaired`.
* Lines 1158–1165 (reduction of the constitutive relation to `Du ≤ Sym[ξ]`):
  `constitutive_iff_gradNode_le_symWeightRepaired`.
* Lines 1168–1180 (non-negative loop condition and simple geodesics): `NonnegLoopCond`,
  `walkLength_eraseLoops_le_of_nonnegLoopCond`, `exists_simple_geodesic_of_nonnegLoopCond`.
* Lines 1183–1206: `exists_gradNode_le_iff_nonnegLoopCond`.
* Lines 1208–1221: `signedDist_neg_le_sub_le_signedDist`.
* Lines 1232–1248 (`\label{cor:ext}` and constitutive-solution definition):
  `exists_constitutive_multiplier_iff`, `IsConstitutiveSol`, `isConstitutiveSol_iff`.

## Formalization Notes

In Section 3.5 (lines 1147–1165) and Corollary `\label{cor:ext}` (lines 1232–1238), the literal
symmetrized weight `symWeight` leaves `ξ(-e)` unchanged whenever the reverse edge `-e` already
belongs to `E \ {i > 0}`. Even on an undirected 3-vertex graph with `0 ≤ i`, `0 ≤ ξ`,
`IsOddOver {e | 0 < i e} ξ`, and `NonnegLoopCond (symWeight {e | 0 < i e} ξ)`, no multiplier
`u` need exist (`cor_ext_literal_counterexample`). Defining `symWeightRepaired` to take
`min (ξ e) (-ξ (-e))` when `e ∈ E` and `-e ∈ S` repairs the equivalence universally while
agreeing identically with `symWeight` whenever `∀ e ∈ S, ¬ G.Adj e.dst e.src`
(`symWeightRepaired_eq_symWeight_of_asymm`).
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Finset Function Set TauCeti
open scoped Papers.arxiv_2503_21039

section Oddness
variable {V : Type*} {G : Digraph V}

/-- Edge weight `ξ` is *odd over* `S` when opposite edges `e₁, e₂ ∈ S` satisfy `ξ e₂ = -ξ e₁`. -/
def IsOddOver (S : Set (Edge G)) (ξ : Edge G → ℝ) : Prop :=
  ∀ e₁ e₂ : Edge G, e₁ ∈ S → e₂ ∈ S → e₁.src = e₂.dst → e₁.dst = e₂.src → ξ e₂ = -ξ e₁

theorem isOddOver_def (S : Set (Edge G)) (ξ : Edge G → ℝ) :
    IsOddOver S ξ ↔
      ∀ e₁ e₂ : Edge G, e₁ ∈ S → e₂ ∈ S → e₁.src = e₂.dst → e₁.dst = e₂.src → ξ e₂ = -ξ e₁ :=
  Iff.rfl

/-- Application lemma for `IsOddOver`. -/
theorem IsOddOver.eq_neg {S : Set (Edge G)} {ξ : Edge G → ℝ} (h : IsOddOver S ξ)
    {e₁ e₂ : Edge G} (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S)
    (hsd : e₁.src = e₂.dst) (hds : e₁.dst = e₂.src) : ξ e₂ = -ξ e₁ :=
  h e₁ e₂ he₁ he₂ hsd hds

/-- Oddness is antitone in the edge set `S`. -/
theorem IsOddOver.mono {S₁ S₂ : Set (Edge G)} {ξ : Edge G → ℝ}
    (hsub : S₁ ⊆ S₂) (h : IsOddOver S₂ ξ) : IsOddOver S₁ ξ :=
  fun e₁ e₂ he₁ he₂ ↦ h e₁ e₂ (hsub he₁) (hsub he₂)

/-- Any self-loop in `S` carries zero weight under `IsOddOver S ξ`. -/
theorem IsOddOver.self_loop_eq_zero {S : Set (Edge G)} {ξ : Edge G → ℝ} (h : IsOddOver S ξ)
    {e : Edge G} (he : e ∈ S) (hsd : e.src = e.dst) : ξ e = 0 := by
  have hneg := h e e he he hsd hsd.symm
  linarith

/-- On an undirected digraph, `IsOddOver S ξ` reduces to `ξ (e.rev hG) = -ξ e` whenever
`e ∈ S` and `e.rev hG ∈ S`. -/
theorem isOddOver_of_isUndirected (hG : IsUndirected G) (S : Set (Edge G)) (ξ : Edge G → ℝ) :
    IsOddOver S ξ ↔ ∀ e ∈ S, e.rev hG ∈ S → ξ (e.rev hG) = -ξ e := by
  constructor
  · intro h e he hrev
    exact h e (e.rev hG) he hrev (Edge.dst_rev hG e).symm (Edge.src_rev hG e).symm
  · intro h e₁ e₂ he₁ he₂ hsd hds
    have heq : e₂ = e₁.rev hG :=
      Edge.ext (hds.symm.trans (Edge.src_rev hG e₁).symm)
        (hsd.symm.trans (Edge.dst_rev hG e₁).symm)
    subst heq
    exact h e₁ he₁ he₂

/-- For nonnegative `ξ`, `ξ` is odd over `{e | 0 < i e}` if and only if `ξ` vanishes on every
pair of opposite edges in `{e | 0 < i e}`. -/
theorem isOddOver_pos_iff_vanish {i ξ : Edge G → ℝ} (hξ : ∀ e, 0 ≤ ξ e) :
    IsOddOver {e : Edge G | 0 < i e} ξ ↔
      ∀ e₁ e₂ : Edge G, 0 < i e₁ → 0 < i e₂ → e₁.src = e₂.dst → e₁.dst = e₂.src →
        ξ e₁ = 0 ∧ ξ e₂ = 0 := by
  constructor
  · intro h e₁ e₂ h1 h2 hsd hds
    have hneg : ξ e₂ = -ξ e₁ := h e₁ e₂ h1 h2 hsd hds
    have h01 := hξ e₁
    have h02 := hξ e₂
    exact ⟨by linarith, by linarith⟩
  · intro h e₁ e₂ h1 h2 hsd hds
    obtain ⟨hz1, hz2⟩ := h e₁ e₂ h1 h2 hsd hds
    rw [hz1, hz2, neg_zero]

/-- For nonnegative `(i, ξ)`, `ξ` is odd over `Function.support i` if and only if `ξ` vanishes on
every pair of opposite edges with `0 < i`. -/
theorem isOddOver_support_iff_vanish {i ξ : Edge G → ℝ}
    (hi : ∀ e, 0 ≤ i e) (hξ : ∀ e, 0 ≤ ξ e) :
    IsOddOver (Function.support i) ξ ↔
      ∀ e₁ e₂ : Edge G, 0 < i e₁ → 0 < i e₂ → e₁.src = e₂.dst → e₁.dst = e₂.src →
        ξ e₁ = 0 ∧ ξ e₂ = 0 := by
  have hsupp : Function.support i = {e : Edge G | 0 < i e} := by
    ext e
    simp only [Function.mem_support, Set.mem_ofPred_eq]
    exact ⟨fun hne ↦ lt_of_le_of_ne (hi e) hne.symm, ne_of_gt⟩
  rw [hsupp]
  exact isOddOver_pos_iff_vanish hξ

end Oddness

section SymmetrizedDigraph
variable {V : Type*}

/-- Symmetrization `Sym_S(G)` of `G` over `S`, adjoining `-e = (e.dst, e.src)` for each
`e ∈ S`. -/
def symDigraph (G : Digraph V) (S : Set (Edge G)) : Digraph V where
  Adj x y := G.Adj x y ∨ ∃ h : G.Adj y x, Edge.mk' h ∈ S

@[simp, grind =] theorem symDigraph_adj (G : Digraph V) (S : Set (Edge G)) {x y : V} :
    (symDigraph G S).Adj x y ↔ G.Adj x y ∨ ∃ h : G.Adj y x, Edge.mk' h ∈ S :=
  Iff.rfl

/-- Symmetrizing over a larger edge set yields a larger digraph. -/
theorem symDigraph_mono {G : Digraph V} {S₁ S₂ : Set (Edge G)} (hsub : S₁ ⊆ S₂) :
    symDigraph G S₁ ≤ symDigraph G S₂ := by
  intro x y h
  rw [symDigraph_adj] at h ⊢
  rcases h with h1 | ⟨h2, hm⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h2, hsub hm⟩

@[simp] theorem symDigraph_empty (G : Digraph V) : symDigraph G ∅ = G := by
  ext x y
  simp [symDigraph_adj]

/-- Symmetrizing an already undirected digraph leaves it unchanged. -/
theorem symDigraph_eq_self_of_isUndirected {G : Digraph V} (hG : IsUndirected G)
    (S : Set (Edge G)) : symDigraph G S = G := by
  ext x y
  rw [symDigraph_adj]
  exact ⟨fun h ↦ h.elim id fun ⟨h2, _⟩ ↦ hG.symm h2, Or.inl⟩

/-- Symmetrizing over `Set.univ` produces an undirected digraph. -/
theorem isUndirected_symDigraph_univ (G : Digraph V) :
    IsUndirected (symDigraph G Set.univ) := by
  intro x y h
  rw [symDigraph_adj] at h ⊢
  rcases h with h1 | ⟨h2, _⟩
  · exact Or.inr ⟨h1, Set.mem_univ _⟩
  · exact Or.inl h2

variable {G : Digraph V}

/-- Embed an edge `e : Edge G` into `Edge (symDigraph G S)`. -/
def Edge.toSym (e : Edge G) (S : Set (Edge G)) : Edge (symDigraph G S) :=
  Edge.mk' (G := symDigraph G S) (Or.inl e.adj)

/-- Adjoin the reversed edge `-e = (e.dst, e.src)` in `Edge (symDigraph G S)` for `e ∈ S`. -/
def Edge.revToSym {S : Set (Edge G)} {e : Edge G} (he : e ∈ S) : Edge (symDigraph G S) :=
  Edge.mk' (G := symDigraph G S) (Or.inr ⟨e.adj, Edge.mk'_src_dst e ▸ he⟩)

theorem Edge.toSym_def (e : Edge G) (S : Set (Edge G)) :
    e.toSym S = Edge.mk' (G := symDigraph G S) (Or.inl e.adj) := rfl

theorem Edge.revToSym_def {S : Set (Edge G)} {e : Edge G} (he : e ∈ S) :
    Edge.revToSym he =
      Edge.mk' (G := symDigraph G S) (Or.inr ⟨e.adj, Edge.mk'_src_dst e ▸ he⟩) :=
  rfl

@[simp, grind =] theorem Edge.src_toSym (e : Edge G) (S : Set (Edge G)) :
    (e.toSym S).src = e.src := rfl

@[simp, grind =] theorem Edge.dst_toSym (e : Edge G) (S : Set (Edge G)) :
    (e.toSym S).dst = e.dst := rfl

@[simp, grind =] theorem Edge.src_revToSym {S : Set (Edge G)} {e : Edge G} (he : e ∈ S) :
    (Edge.revToSym he).src = e.dst := rfl

@[simp, grind =] theorem Edge.dst_revToSym {S : Set (Edge G)} {e : Edge G} (he : e ∈ S) :
    (Edge.revToSym he).dst = e.src := rfl

theorem Edge.toSym_injective (S : Set (Edge G)) :
    Function.Injective (fun e : Edge G ↦ e.toSym S) :=
  fun _ _ h ↦ Edge.ext (congrArg (Edge.src (G := symDigraph G S)) h)
    (congrArg (Edge.dst (G := symDigraph G S)) h)

@[simp] theorem Edge.toSym_inj {S : Set (Edge G)} {e₁ e₂ : Edge G} :
    e₁.toSym S = e₂.toSym S ↔ e₁ = e₂ :=
  (Edge.toSym_injective S).eq_iff

theorem Edge.revToSym_inj {S : Set (Edge G)} {e₁ e₂ : Edge G}
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) :
    Edge.revToSym he₁ = Edge.revToSym he₂ ↔ e₁ = e₂ :=
  ⟨fun h ↦ Edge.ext (congrArg Edge.dst h) (congrArg Edge.src h), fun h ↦ by subst h; rfl⟩

/-- Every edge of `symDigraph G S` arises either from `Edge G` via `Edge.toSym` or as a reversed
edge `Edge.revToSym he` for some `e ∈ S`. -/
theorem Edge.eq_toSym_or_revToSym {S : Set (Edge G)} (e' : Edge (symDigraph G S)) :
    (∃ e : Edge G, e' = e.toSym S) ∨ (∃ (e : Edge G) (he : e ∈ S), e' = Edge.revToSym he) := by
  rcases e'.adj with h1 | ⟨h2, hm⟩
  · exact Or.inl ⟨Edge.mk' h1, Edge.ext rfl rfl⟩
  · exact Or.inr ⟨Edge.mk' h2, hm, Edge.ext rfl rfl⟩

/-- The symmetrized support set `S ∪ -S ⊆ Edge (symDigraph G S)`. -/
def symEdgeSet (S : Set (Edge G)) : Set (Edge (symDigraph G S)) :=
  {e' | (∃ e ∈ S, e' = e.toSym S) ∨ (∃ (e : Edge G) (he : e ∈ S), e' = Edge.revToSym he)}

theorem symEdgeSet_def (S : Set (Edge G)) :
    symEdgeSet S =
      {e' | (∃ e ∈ S, e' = e.toSym S) ∨ (∃ (e : Edge G) (he : e ∈ S), e' = Edge.revToSym he)} :=
  rfl

theorem toSym_mem_symEdgeSet {S : Set (Edge G)} {e : Edge G} (he : e ∈ S) :
    e.toSym S ∈ symEdgeSet S :=
  Or.inl ⟨e, he, rfl⟩

theorem revToSym_mem_symEdgeSet {S : Set (Edge G)} {e : Edge G} (he : e ∈ S) :
    Edge.revToSym he ∈ symEdgeSet S :=
  Or.inr ⟨e, he, rfl⟩

/-- Map an `ArrowWalk` of `G` into `symDigraph G S`. -/
def arrowWalkToSym (S : Set (Edge G)) {x : V} :
    ∀ {y : V}, TauCeti.ArrowWalk G.AdjHom x y → TauCeti.ArrowWalk (symDigraph G S).AdjHom x y
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil x
  | _, @Quiver.Path.cons _ .(_) _ _ _ p a =>
      (arrowWalkToSym S p).cons ⟨(Or.inl a.down : (symDigraph G S).Adj _ _)⟩

@[simp] theorem arrowWalkToSym_vertices (S : Set (Edge G)) {x : V} :
    ∀ {y : V} (p : TauCeti.ArrowWalk G.AdjHom x y),
      (arrowWalkToSym S p).vertices = p.vertices
  | _, @Quiver.Path.nil _ .(_) _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ _ _ p a => by
    simp only [arrowWalkToSym, TauCeti.ArrowWalk.vertices_cons, arrowWalkToSym_vertices S p]

@[simp] theorem arrowWalkToSym_comp (S : Set (Edge G)) {x y z : V}
    (p₁ : TauCeti.ArrowWalk G.AdjHom x y) (p₂ : TauCeti.ArrowWalk G.AdjHom y z) :
    arrowWalkToSym S (p₁.comp p₂) = (arrowWalkToSym S p₁).comp (arrowWalkToSym S p₂) := by
  induction p₂ with
  | nil => rfl
  | cons p₂ a ih =>
    change arrowWalkToSym S ((p₁.comp p₂).cons a) =
      ((arrowWalkToSym S p₁).comp (arrowWalkToSym S p₂)).cons _
    simp only [arrowWalkToSym, ih]

/-- Embed a directed walk `w : Walk G` into `Walk (symDigraph G S)`. -/
def Walk.toSym (w : Walk G) (S : Set (Edge G)) : Walk (symDigraph G S) :=
  ⟨w.src, w.dst, arrowWalkToSym S w.walk⟩

@[simp, grind =] theorem Walk.src_toSym (w : Walk G) (S : Set (Edge G)) :
    (w.toSym S).src = w.src := rfl

@[simp, grind =] theorem Walk.dst_toSym (w : Walk G) (S : Set (Edge G)) :
    (w.toSym S).dst = w.dst := rfl

@[simp, grind =] theorem Walk.toSym_nil (x : V) (S : Set (Edge G)) :
    (Walk.nil x : Walk G).toSym S = Walk.nil x := rfl

@[simp, grind =] theorem Walk.toSym_single (e : Edge G) (S : Set (Edge G)) :
    (Walk.single e).toSym S = Walk.single (e.toSym S) :=
  rfl

@[simp, grind =] theorem Walk.toSym_cons (w : Walk G) (e : Edge G) (h : w.dst = e.src)
    (S : Set (Edge G)) :
    (w.cons e h).toSym S = (w.toSym S).cons (e.toSym S) h := by
  rcases w with ⟨x, y, p⟩
  change y = e.src at h
  subst h
  rfl

@[simp, grind =] theorem Walk.toSym_comp (w₁ w₂ : Walk G) (h : w₁.dst = w₂.src)
    (S : Set (Edge G)) :
    (w₁.comp w₂ h).toSym S = (w₁.toSym S).comp (w₂.toSym S) h := by
  rcases w₁ with ⟨x₁, y₁, p₁⟩
  rcases w₂ with ⟨x₂, y₂, p₂⟩
  change y₁ = x₂ at h
  subst h
  have hc :
      Walk.comp (⟨x₁, y₁, p₁⟩ : Walk G) ⟨y₁, y₂, p₂⟩ rfl =
        ⟨x₁, y₂, TauCeti.ArrowWalk.comp p₁ p₂⟩ := rfl
  rw [hc]
  have hc' :
      Walk.comp (⟨x₁, y₁, arrowWalkToSym S p₁⟩ : Walk (symDigraph G S))
          ⟨y₁, y₂, arrowWalkToSym S p₂⟩ rfl =
        ⟨x₁, y₂, TauCeti.ArrowWalk.comp (arrowWalkToSym S p₁) (arrowWalkToSym S p₂)⟩ := rfl
  change (⟨x₁, y₂, arrowWalkToSym S (TauCeti.ArrowWalk.comp p₁ p₂)⟩ : Walk (symDigraph G S)) =
    Walk.comp (⟨x₁, y₁, arrowWalkToSym S p₁⟩ : Walk (symDigraph G S))
      ⟨y₁, y₂, arrowWalkToSym S p₂⟩ rfl
  rw [hc', arrowWalkToSym_comp]

@[simp, grind =] theorem Walk.edgeList_toSym (w : Walk G) (S : Set (Edge G)) :
    (w.toSym S).edgeList = w.edgeList.map (·.toSym S) := by
  induction w using Walk.induction with
  | nil x => rw [Walk.toSym_nil, Walk.edgeList_nil, Walk.edgeList_nil, List.map_nil]
  | cons w e h ih =>
    rw [Walk.toSym_cons]
    rw [Walk.edgeList_cons (w.toSym S) (e.toSym S) h, Walk.edgeList_cons w e h, ih,
      List.map_append, List.map_singleton]

@[simp, grind =] theorem Walk.length_toSym (w : Walk G) (S : Set (Edge G)) :
    (w.toSym S).length = w.length := by
  rw [← Walk.length_edgeList, ← Walk.length_edgeList, Walk.edgeList_toSym, List.length_map]

@[simp] theorem Walk.isSimple_toSym (w : Walk G) (S : Set (Edge G)) :
    (w.toSym S).IsSimple ↔ w.IsSimple := by
  rw [Walk.isSimple_def, Walk.isSimple_def, TauCeti.ArrowWalk.isPath_def,
    TauCeti.ArrowWalk.isPath_def]
  change (arrowWalkToSym S w.walk).vertices.Nodup ↔ w.2.2.vertices.Nodup
  rw [arrowWalkToSym_vertices]
  rfl

@[simp] theorem Walk.isLoop_toSym (w : Walk G) (S : Set (Edge G)) :
    (w.toSym S).IsLoop ↔ w.IsLoop := by
  rw [Walk.isLoop_def, Walk.isLoop_def, Walk.src_toSym, Walk.dst_toSym, Walk.length_toSym]

/-- Weighted length of an embedded walk `w.toSym S` for `ξ' : Edge (symDigraph G S) → ℝ`. -/
theorem walkLength_toSym {S : Set (Edge G)} (ξ' : Edge (symDigraph G S) → ℝ) (w : Walk G) :
    walkLength ξ' (w.toSym S) = walkLength (fun e ↦ ξ' (e.toSym S)) w := by
  rw [walkLength_def, Walk.edgeList_toSym, List.map_map, walkLength_def]
  rfl

end SymmetrizedDigraph

section SymmetrizedWeights
variable {V : Type*} {G : Digraph V}

/-- Literal (odd) symmetrization of `ξ` on `symDigraph G S`: agrees with `ξ` on edges already
in `G` and takes `-ξ (-e)` on newly adjoined reverse edges outside `G`. -/
noncomputable def symWeight (S : Set (Edge G)) (ξ : Edge G → ℝ)
    (e : Edge (symDigraph G S)) : ℝ := by
  classical
  exact if h : G.Adj e.src e.dst then ξ (Edge.mk' h)
  else -(ξ (Edge.mk' (e.adj.elim (fun h1 ↦ absurd h1 h) fun ⟨h2, _⟩ ↦ h2)))

theorem symWeight_def (S : Set (Edge G)) (ξ : Edge G → ℝ) (e : Edge (symDigraph G S)) :
    symWeight S ξ e = by
      classical
      exact if h : G.Adj e.src e.dst then ξ (Edge.mk' h)
      else -(ξ (Edge.mk' (e.adj.elim (fun h1 ↦ absurd h1 h) fun ⟨h2, _⟩ ↦ h2))) :=
  rfl

@[simp] theorem symWeight_toSym (S : Set (Edge G)) (ξ : Edge G → ℝ) (e : Edge G) :
    symWeight S ξ (e.toSym S) = ξ e := by
  have hadj : G.Adj (e.toSym S).src (e.toSym S).dst := e.adj
  rw [symWeight_def, dite_eq_left hadj]
  exact congrArg ξ (Edge.mk'_src_dst e)

theorem symWeight_revToSym_of_not_adj {S : Set (Edge G)} (ξ : Edge G → ℝ) {e : Edge G}
    (he : e ∈ S) (hnot : ¬ G.Adj e.dst e.src) :
    symWeight S ξ (Edge.revToSym he) = -ξ e := by
  have hnot' : ¬ G.Adj (Edge.revToSym he).src (Edge.revToSym he).dst := hnot
  rw [symWeight_def, dite_eq_right hnot']
  exact congrArg (fun x ↦ -(ξ x)) (Edge.mk'_src_dst e)

theorem symWeight_revToSym_of_adj {S : Set (Edge G)} (ξ : Edge G → ℝ) {e : Edge G}
    (he : e ∈ S) (hadj : G.Adj e.dst e.src) :
    symWeight S ξ (Edge.revToSym he) = ξ (Edge.mk' hadj) := by
  have hadj' : G.Adj (Edge.revToSym he).src (Edge.revToSym he).dst := hadj
  rw [symWeight_def, dite_eq_left hadj']
  exact congrArg ξ (Edge.ext rfl rfl)

/-- On an undirected digraph, `symWeight S ξ` evaluates to `ξ` on some edge of `G` with the same
endpoints. -/
theorem symWeight_eq_of_isUndirected (hG : IsUndirected G) (S : Set (Edge G))
    (ξ : Edge G → ℝ) (e' : Edge (symDigraph G S)) :
    ∃ e : Edge G, e.src = e'.src ∧ e.dst = e'.dst ∧ symWeight S ξ e' = ξ e := by
  have hadj : G.Adj e'.src e'.dst := by
    rcases e'.adj with h | ⟨h, _⟩
    · exact h
    · exact hG.symm h
  refine ⟨Edge.mk' hadj, rfl, rfl, ?_⟩
  rw [symWeight_def, dite_eq_left hadj]

/-- Repaired symmetrized weight on `symDigraph G S`: when `e ∈ E` and `-e ∈ S`, takes
`min (ξ e) (-ξ (-e))` so that `gradNode u ≤ symWeightRepaired S ξ` enforces both
`gradNode u e ≤ ξ e` and `ξ (-e) ≤ gradNode u (-e)`. When `0 ≤ ξ`, this equals `-ξ (-e)`
whenever `-e ∈ S`; when `∀ e ∈ S, ¬ G.Adj e.dst e.src`, it agrees identically with
`symWeight S ξ`. -/
noncomputable def symWeightRepaired (S : Set (Edge G)) (ξ : Edge G → ℝ)
    (e : Edge (symDigraph G S)) : ℝ := by
  classical
  exact
    if h : G.Adj e.src e.dst then
      if hrev : ∃ h₂ : G.Adj e.dst e.src, Edge.mk' h₂ ∈ S then
        min (ξ (Edge.mk' h)) (-(ξ (Edge.mk' hrev.choose)))
      else
        ξ (Edge.mk' h)
    else
      -(ξ (Edge.mk' (e.adj.elim (fun h1 ↦ absurd h1 h) fun ⟨h2, _⟩ ↦ h2)))

theorem symWeightRepaired_def (S : Set (Edge G)) (ξ : Edge G → ℝ)
    (e : Edge (symDigraph G S)) :
    symWeightRepaired S ξ e = by
      classical
      exact
        if h : G.Adj e.src e.dst then
          if hrev : ∃ h₂ : G.Adj e.dst e.src, Edge.mk' h₂ ∈ S then
            min (ξ (Edge.mk' h)) (-(ξ (Edge.mk' hrev.choose)))
          else
            ξ (Edge.mk' h)
        else
          -(ξ (Edge.mk' (e.adj.elim (fun h1 ↦ absurd h1 h) fun ⟨h2, _⟩ ↦ h2))) :=
  rfl

theorem symWeightRepaired_toSym_of_not_mem_rev {S : Set (Edge G)} (ξ : Edge G → ℝ) {e : Edge G}
    (hno : ∀ h : G.Adj e.dst e.src, Edge.mk' h ∉ S) :
    symWeightRepaired S ξ (e.toSym S) = ξ e := by
  have hadj : G.Adj (e.toSym S).src (e.toSym S).dst := e.adj
  have hno' : ¬ ∃ h₂ : G.Adj (e.toSym S).dst (e.toSym S).src, Edge.mk' h₂ ∈ S :=
    fun ⟨h₂, hm₂⟩ ↦ hno h₂ hm₂
  rw [symWeightRepaired_def, dite_eq_left hadj, dite_eq_right hno']
  exact congrArg ξ (Edge.mk'_src_dst e)

theorem symWeightRepaired_toSym_of_mem_rev {S : Set (Edge G)} (ξ : Edge G → ℝ)
    {e₁ e₂ : Edge G} (he₂ : e₂ ∈ S) (hs : e₁.src = e₂.dst) (hd : e₁.dst = e₂.src) :
    symWeightRepaired S ξ (e₁.toSym S) = min (ξ e₁) (-ξ e₂) := by
  have hadj : G.Adj (e₁.toSym S).src (e₁.toSym S).dst := e₁.adj
  have h₂ : G.Adj (e₁.toSym S).dst (e₁.toSym S).src := hd ▸ hs ▸ e₂.adj
  have hm₂ : Edge.mk' h₂ ∈ S := by
    have heq : Edge.mk' h₂ = e₂ := Edge.ext hd hs
    rwa [heq]
  rw [symWeightRepaired_def, dite_eq_left hadj, dite_eq_left ⟨h₂, hm₂⟩]
  exact congrArg₂ min (congrArg ξ (Edge.mk'_src_dst e₁))
    (congrArg (fun x ↦ -(ξ x)) (Edge.ext hd hs))

theorem symWeightRepaired_revToSym_of_not_adj {S : Set (Edge G)} (ξ : Edge G → ℝ) {e : Edge G}
    (he : e ∈ S) (hnot : ¬ G.Adj e.dst e.src) :
    symWeightRepaired S ξ (Edge.revToSym he) = -ξ e := by
  have hnot' : ¬ G.Adj (Edge.revToSym he).src (Edge.revToSym he).dst := hnot
  rw [symWeightRepaired_def, dite_eq_right hnot']
  exact congrArg (fun x ↦ -(ξ x)) (Edge.mk'_src_dst e)

theorem symWeightRepaired_revToSym_of_adj {S : Set (Edge G)} (ξ : Edge G → ℝ) {e : Edge G}
    (he : e ∈ S) (hadj : G.Adj e.dst e.src) :
    symWeightRepaired S ξ (Edge.revToSym he) = min (ξ (Edge.mk' hadj)) (-ξ e) := by
  have hadj' : G.Adj (Edge.revToSym he).src (Edge.revToSym he).dst := hadj
  have hrev : G.Adj (Edge.revToSym he).dst (Edge.revToSym he).src := e.adj
  have hm : Edge.mk' hrev ∈ S := by
    have heq : Edge.mk' hrev = e := Edge.mk'_src_dst e
    rwa [heq]
  rw [symWeightRepaired_def, dite_eq_left hadj', dite_eq_left ⟨hrev, hm⟩]
  exact congrArg₂ min (congrArg ξ (Edge.ext rfl rfl))
    (congrArg (fun x ↦ -(ξ x)) (Edge.mk'_src_dst e))

theorem symWeightRepaired_le_toSym (S : Set (Edge G)) (ξ : Edge G → ℝ) (e : Edge G) :
    symWeightRepaired S ξ (e.toSym S) ≤ ξ e := by
  by_cases hrev : ∃ h₂ : G.Adj e.dst e.src, Edge.mk' h₂ ∈ S
  · obtain ⟨h₂, hm₂⟩ := hrev
    rw [symWeightRepaired_toSym_of_mem_rev ξ hm₂ rfl rfl]
    exact min_le_left _ _
  · push Not at hrev
    rw [symWeightRepaired_toSym_of_not_mem_rev ξ hrev]

theorem symWeightRepaired_le_revToSym {S : Set (Edge G)} (ξ : Edge G → ℝ)
    {e : Edge G} (he : e ∈ S) :
    symWeightRepaired S ξ (Edge.revToSym he) ≤ -ξ e := by
  by_cases hadj : G.Adj e.dst e.src
  · rw [symWeightRepaired_revToSym_of_adj ξ he hadj]
    exact min_le_right _ _
  · rw [symWeightRepaired_revToSym_of_not_adj ξ he hadj]

theorem symWeightRepaired_toSym_of_mem {S : Set (Edge G)} {ξ : Edge G → ℝ}
    (hodd : IsOddOver S ξ) {e : Edge G} (he : e ∈ S) :
    symWeightRepaired S ξ (e.toSym S) = ξ e := by
  by_cases hrev : ∃ h₂ : G.Adj e.dst e.src, Edge.mk' h₂ ∈ S
  · obtain ⟨h₂, hm₂⟩ := hrev
    rw [symWeightRepaired_toSym_of_mem_rev ξ hm₂ rfl rfl]
    have hneg : ξ (Edge.mk' h₂) = -ξ e := hodd e (Edge.mk' h₂) he hm₂ rfl rfl
    rw [hneg, neg_neg, min_self]
  · push Not at hrev
    exact symWeightRepaired_toSym_of_not_mem_rev ξ hrev

theorem symWeightRepaired_revToSym_of_nonneg {S : Set (Edge G)} {ξ : Edge G → ℝ}
    (hξ : ∀ e, 0 ≤ ξ e) {e : Edge G} (he : e ∈ S) :
    symWeightRepaired S ξ (Edge.revToSym he) = -ξ e := by
  by_cases hadj : G.Adj e.dst e.src
  · rw [symWeightRepaired_revToSym_of_adj ξ he hadj]
    exact min_eq_right (by linarith [hξ (Edge.mk' hadj), hξ e])
  · exact symWeightRepaired_revToSym_of_not_adj ξ he hadj

/-- On an asymmetric support `S` (no edge in `S` has a reverse edge in `G`), `symWeightRepaired`
equals literal `symWeight` identically. -/
theorem symWeightRepaired_eq_symWeight_of_asymm {S : Set (Edge G)} (ξ : Edge G → ℝ)
    (hasymm : ∀ e ∈ S, ¬ G.Adj e.dst e.src) :
    symWeightRepaired S ξ = symWeight S ξ := by
  ext e'
  rw [symWeightRepaired_def, symWeight_def]
  by_cases hadj : G.Adj e'.src e'.dst
  · rw [dite_eq_left hadj, dite_eq_left hadj,
      dite_eq_right (fun ⟨h₂, hm₂⟩ ↦ hasymm (Edge.mk' h₂) hm₂ hadj)]
  · rw [dite_eq_right hadj, dite_eq_right hadj]

/-- If `0 ≤ ξ` and `ξ` is odd over `S`, then `symWeightRepaired S ξ` is odd over `symEdgeSet S`
(`S ∪ -S`). -/
theorem symWeightRepaired_isOddOver {S : Set (Edge G)} {ξ : Edge G → ℝ}
    (hξ : ∀ e, 0 ≤ ξ e) (hodd : IsOddOver S ξ) :
    IsOddOver (symEdgeSet S) (symWeightRepaired S ξ) := by
  rintro e₁' e₂' (⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩) (⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩) hsd hds
  · rw [symWeightRepaired_toSym_of_mem hodd he₁, symWeightRepaired_toSym_of_mem hodd he₂]
    exact hodd e₁ e₂ he₁ he₂ hsd hds
  · have heq : e₁ = e₂ := Edge.ext (by simpa using hsd) (by simpa using hds)
    subst heq
    rw [symWeightRepaired_toSym_of_mem hodd he₁, symWeightRepaired_revToSym_of_nonneg hξ he₁]
  · have heq : e₁ = e₂ := Edge.ext (by simpa using hds) (by simpa using hsd)
    subst heq
    rw [symWeightRepaired_revToSym_of_nonneg hξ he₁, symWeightRepaired_toSym_of_mem hodd he₁,
      neg_neg]
  · rw [symWeightRepaired_revToSym_of_nonneg hξ he₁, symWeightRepaired_revToSym_of_nonneg hξ he₂]
    have hneg : ξ e₂ = -ξ e₁ := hodd e₁ e₂ he₁ he₂ hds hsd
    linarith

/-- On an asymmetric support `S`, literal `symWeight S ξ` is unconditionally odd over
`symEdgeSet S`. -/
theorem symWeight_isOddOver_of_asymm {S : Set (Edge G)} (ξ : Edge G → ℝ)
    (hasymm : ∀ e ∈ S, ¬ G.Adj e.dst e.src) :
    IsOddOver (symEdgeSet S) (symWeight S ξ) := by
  rintro e₁' e₂' (⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩) (⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩) hsd hds
  · exact absurd (hsd ▸ hds ▸ e₂.adj) (hasymm e₁ he₁)
  · have heq : e₁ = e₂ := Edge.ext (by simpa using hsd) (by simpa using hds)
    subst heq
    rw [symWeight_toSym, symWeight_revToSym_of_not_adj ξ he₁ (hasymm e₁ he₁)]
  · have heq : e₁ = e₂ := Edge.ext (by simpa using hds) (by simpa using hsd)
    subst heq
    rw [symWeight_revToSym_of_not_adj ξ he₁ (hasymm e₁ he₁), symWeight_toSym, neg_neg]
  · simp only [Edge.src_revToSym, Edge.dst_revToSym] at hsd hds
    exact absurd (hsd ▸ hds ▸ e₂.adj) (hasymm e₁ he₁)

/-- Equivalence between the constitutive relation `min (i e) (ξ e - gradNode u e) = 0` on `G` and
`gradNode u e' ≤ symWeightRepaired {e | 0 < i e} ξ e'` on `symDigraph G {e | 0 < i e}` for
nonnegative flow `i` and arbitrary weight `ξ`. -/
theorem constitutive_iff_gradNode_le_symWeightRepaired {i : Edge G → ℝ} (hi : ∀ e, 0 ≤ i e)
    (ξ : Edge G → ℝ) (u : V → ℝ) :
    (∀ e : Edge G, min (i e) (ξ e - gradNode u e) = 0) ↔
      ∀ e' : Edge (symDigraph G {e : Edge G | 0 < i e}),
        gradNode u e' ≤ symWeightRepaired {e : Edge G | 0 < i e} ξ e' := by
  let S : Set (Edge G) := {e : Edge G | 0 < i e}
  have hchar : ∀ e : Edge G, min (i e) (ξ e - gradNode u e) = 0 ↔
      gradNode u e ≤ ξ e ∧ (e ∈ S → gradNode u e = ξ e) := fun e ↦ by
    constructor
    · intro hmin
      have hle : gradNode u e ≤ ξ e := by
        have h0 : 0 ≤ ξ e - gradNode u e := hmin ▸ min_le_right _ _
        linarith
      refine ⟨hle, fun he ↦ ?_⟩
      have hlt : ¬ i e ≤ 0 := not_le_of_gt he
      have hsub : ξ e - gradNode u e = 0 := by
        rcases min_cases (i e) (ξ e - gradNode u e) with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact absurd (hm ▸ hmin).le hlt
        · exact hm ▸ hmin
      linarith
    · rintro ⟨hle, heq⟩
      by_cases hpos : 0 < i e
      · rw [heq hpos, sub_self]
        exact min_eq_right (hi e)
      · have hi0 : i e = 0 := le_antisymm (not_lt.mp hpos) (hi e)
        rw [hi0]
        exact min_eq_left (sub_nonneg.mpr hle)
  constructor
  · intro h e'
    have hspec : ∀ e : Edge G, gradNode u e ≤ ξ e ∧ (e ∈ S → gradNode u e = ξ e) :=
      fun e ↦ (hchar e).mp (h e)
    rcases Edge.eq_toSym_or_revToSym e' with ⟨e, rfl⟩ | ⟨e, he, rfl⟩
    · by_cases hrev : ∃ h₂ : G.Adj e.dst e.src, Edge.mk' h₂ ∈ S
      · obtain ⟨h₂, hm₂⟩ := hrev
        rw [symWeightRepaired_toSym_of_mem_rev ξ hm₂ rfl rfl]
        refine le_min ?_ ?_
        · simpa [gradNode_def] using (hspec e).1
        · have h2eq := (hspec (Edge.mk' h₂)).2 hm₂
          rw [gradNode_def] at h2eq ⊢
          simp only [Edge.src_toSym, Edge.dst_toSym]
          simp only [Edge.src_mk', Edge.dst_mk'] at h2eq
          linarith
      · push Not at hrev
        rw [symWeightRepaired_toSym_of_not_mem_rev ξ hrev]
        simpa [gradNode_def] using (hspec e).1
    · have heq := (hspec e).2 he
      rw [gradNode_def, Edge.src_revToSym, Edge.dst_revToSym]
      rw [gradNode_def] at heq
      by_cases hadj : G.Adj e.dst e.src
      · rw [symWeightRepaired_revToSym_of_adj ξ he hadj]
        refine le_min ?_ (by linarith)
        have hle := (hspec (Edge.mk' hadj)).1
        rw [gradNode_def, Edge.src_mk', Edge.dst_mk'] at hle
        exact hle
      · rw [symWeightRepaired_revToSym_of_not_adj ξ he hadj]
        linarith
  · intro h e
    refine (hchar e).mpr ⟨?_, fun he ↦ ?_⟩
    · have h1 := (h (e.toSym S)).trans (symWeightRepaired_le_toSym S ξ e)
      simpa [gradNode_def] using h1
    · have h1 := (h (e.toSym S)).trans (symWeightRepaired_le_toSym S ξ e)
      have h2 := (h (Edge.revToSym he)).trans (symWeightRepaired_le_revToSym ξ he)
      rw [gradNode_def, Edge.src_toSym, Edge.dst_toSym] at h1
      rw [gradNode_def, Edge.src_revToSym, Edge.dst_revToSym] at h2
      rw [gradNode_def]
      linarith

/-- Asymmetric-graph specialization of `constitutive_iff_gradNode_le_symWeightRepaired` using
literal `symWeight`. -/
theorem constitutive_iff_gradNode_le_symWeight_of_asymm {i : Edge G → ℝ} (hi : ∀ e, 0 ≤ i e)
    (ξ : Edge G → ℝ) (hasymm : ∀ e : Edge G, 0 < i e → ¬ G.Adj e.dst e.src) (u : V → ℝ) :
    (∀ e : Edge G, min (i e) (ξ e - gradNode u e) = 0) ↔
      ∀ e' : Edge (symDigraph G {e : Edge G | 0 < i e}),
        gradNode u e' ≤ symWeight {e : Edge G | 0 < i e} ξ e' := by
  rw [constitutive_iff_gradNode_le_symWeightRepaired hi ξ u,
    symWeightRepaired_eq_symWeight_of_asymm ξ hasymm]

end SymmetrizedWeights

section NonnegLoopAndGeodesics
variable {V : Type*} {G : Digraph V}

/-- An unsigned edge weight `ξ : Edge G → ℝ` satisfies the *non-negative loop condition* if
every loop `w` has `0 ≤ walkLength ξ w`. -/
def NonnegLoopCond (ξ : Edge G → ℝ) : Prop :=
  ∀ w : Walk G, w.IsLoop → 0 ≤ walkLength ξ w

theorem nonnegLoopCond_def (ξ : Edge G → ℝ) :
    NonnegLoopCond ξ ↔ ∀ w : Walk G, w.IsLoop → 0 ≤ walkLength ξ w :=
  Iff.rfl

theorem NonnegLoopCond.walkLength_nonneg {ξ : Edge G → ℝ} (h : NonnegLoopCond ξ) {w : Walk G}
    (hw : w.IsLoop) : 0 ≤ walkLength ξ w :=
  h w hw

/-- Every everywhere-nonnegative edge weight satisfies `NonnegLoopCond`. -/
theorem nonnegLoopCond_of_nonneg {ξ : Edge G → ℝ} (hξ : ∀ e, 0 ≤ ξ e) : NonnegLoopCond ξ :=
  fun w _ ↦ walkLength_nonneg hξ w

/-- Counterexample on `Fin 3` showing that literal `symWeight` does not characterize multiplier
existence when `G` contains a reverse edge outside `{e | 0 < i e}`: even on an undirected graph
with `0 ≤ i`, `0 ≤ ξ`, `IsOddOver {e | 0 < i e} ξ`, and
`NonnegLoopCond (symWeight {e | 0 < i e} ξ)`, no multiplier `u` exists. -/
theorem cor_ext_literal_counterexample :
    ∃ (G : Digraph (Fin 3)) (i ξ : Edge G → ℝ),
      IsUndirected G ∧
      (∀ e, 0 ≤ i e) ∧ (∀ e, 0 ≤ ξ e) ∧
      IsOddOver {e : Edge G | 0 < i e} ξ ∧
      NonnegLoopCond (symWeight {e : Edge G | 0 < i e} ξ) ∧
      ¬ ∃ u : Fin 3 → ℝ, ∀ e : Edge G, min (i e) (ξ e - gradNode u e) = 0 := by
  let G : Digraph (Fin 3) := { Adj := fun x y ↦ x ≠ y }
  have hG : IsUndirected G := fun _ _ hxy ↦ hxy.symm
  let i : Edge G → ℝ := fun e ↦ if e.src = 0 ∧ e.dst = 1 then 1 else 0
  let ξ : Edge G → ℝ := fun e ↦
    if e.src = 0 ∧ e.dst = 1 then 5
    else if (e.src = 0 ∧ e.dst = 2) ∨ (e.src = 2 ∧ e.dst = 1) then 1
    else 10
  have hi : ∀ e, 0 ≤ i e := fun e ↦ by dsimp only [i]; split_ifs <;> norm_num
  have hξ : ∀ e, 0 ≤ ξ e := fun e ↦ by dsimp only [ξ]; split_ifs <;> norm_num
  have hodd : IsOddOver {e : Edge G | 0 < i e} ξ := by
    intro e₁ e₂ h1 h2 hsd _
    have hs1 : e₁.src = 0 ∧ e₁.dst = 1 := by
      dsimp only [i, Set.mem_ofPred_eq] at h1
      split_ifs at h1 with h
      · exact h
      · norm_num at h1
    have hs2 : e₂.src = 0 ∧ e₂.dst = 1 := by
      dsimp only [i, Set.mem_ofPred_eq] at h2
      split_ifs at h2 with h
      · exact h
      · norm_num at h2
    have h01 : (0 : Fin 3) = 1 := hs1.1.symm.trans (hsd.trans hs2.2)
    exact absurd h01 (by decide)
  have hloop : NonnegLoopCond (symWeight {e : Edge G | 0 < i e} ξ) :=
    nonnegLoopCond_of_nonneg fun e' ↦ by
      obtain ⟨e, _, _, heq⟩ := symWeight_eq_of_isUndirected hG {e : Edge G | 0 < i e} ξ e'
      rw [heq]
      exact hξ e
  refine ⟨G, i, ξ, hG, hi, hξ, hodd, hloop, ?_⟩
  rintro ⟨u, hu⟩
  let e01 : Edge G := Edge.mk' (show G.Adj 0 1 by decide)
  let e02 : Edge G := Edge.mk' (show G.Adj 0 2 by decide)
  let e21 : Edge G := Edge.mk' (show G.Adj 2 1 by decide)
  have h01 := hu e01
  have h02 := hu e02
  have h21 := hu e21
  have hi01 : i e01 = 1 := by simp [i, e01]
  have hi02 : i e02 = 0 := by simp [i, e02]
  have hi21 : i e21 = 0 := by simp [i, e21]
  have hξ01 : ξ e01 = 5 := by simp [ξ, e01]
  have hξ02 : ξ e02 = 1 := by simp [ξ, e02]
  have hξ21 : ξ e21 = 1 := by simp [ξ, e21]
  rw [hi01, hξ01, gradNode_def, Edge.src_mk', Edge.dst_mk'] at h01
  rw [hi02, hξ02, gradNode_def, Edge.src_mk', Edge.dst_mk'] at h02
  rw [hi21, hξ21, gradNode_def, Edge.src_mk', Edge.dst_mk'] at h21
  have hu01 : u 1 - u 0 = 5 := by
    rcases min_cases (1 : ℝ) (5 - (u 1 - u 0)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · linarith
    · linarith
  have hu02 : u 2 - u 0 ≤ 1 := by linarith [min_le_right (0 : ℝ) (1 - (u 2 - u 0))]
  have hu21 : u 1 - u 2 ≤ 1 := by linarith [min_le_right (0 : ℝ) (1 - (u 1 - u 2))]
  linarith

private lemma walkLength_eq_sum_edgeCount_of_subset (s : Finset (Edge G)) (ξ : Edge G → ℝ)
    (w : Walk G) (hw : ∀ e, w.memEdge e → e ∈ s) :
    walkLength ξ w = ∑ e ∈ s, (w.edgeCount e : ℝ) * ξ e := by
  classical
  induction w using Walk.induction with
  | nil x => simp
  | cons w e' h ih =>
    have he' : e' ∈ s := hw e' ((Walk.memEdge_cons w e' e' h).mpr (Or.inr rfl))
    have hw' : ∀ e, w.memEdge e → e ∈ s :=
      fun e he ↦ hw e ((Walk.memEdge_cons w e e' h).mpr (Or.inl he))
    rw [walkLength_cons, ih hw']
    have hcnt : ∑ e ∈ s, ((w.cons e' h).edgeCount e : ℝ) * ξ e =
        (∑ e ∈ s, (w.edgeCount e : ℝ) * ξ e) +
          ∑ e ∈ s, (if e' = e then (1 : ℝ) else 0) * ξ e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Walk.edgeCount_cons]
      push_cast
      split_ifs <;> ring
    have hsingle : ∑ e ∈ s, (if e' = e then (1 : ℝ) else 0) * ξ e = ξ e' := by
      simp [Finset.sum_ite_eq, he']
    rw [hcnt, hsingle]

private lemma sum_edgeCount_eq_length_of_subset (s : Finset (Edge G))
    (w : Walk G) (hw : ∀ e, w.memEdge e → e ∈ s) :
    ∑ e ∈ s, w.edgeCount e = w.length := by
  classical
  induction w using Walk.induction with
  | nil x => simp
  | cons w e' h ih =>
    have he' : e' ∈ s := hw e' ((Walk.memEdge_cons w e' e' h).mpr (Or.inr rfl))
    have hw' : ∀ e, w.memEdge e → e ∈ s :=
      fun e he ↦ hw e ((Walk.memEdge_cons w e e' h).mpr (Or.inl he))
    rw [Walk.length_cons, ← ih hw']
    have hcnt : ∑ e ∈ s, (w.cons e' h).edgeCount e =
        (∑ e ∈ s, w.edgeCount e) + ∑ e ∈ s, if e' = e then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Walk.edgeCount_cons]
    rw [hcnt, Finset.sum_ite_eq]
    simp [he']

private lemma sum_edgeCount_src_add_eq_dst_add [DecidableEq V] (s : Finset (Edge G))
    (w : Walk G) (hw : ∀ e, w.memEdge e → e ∈ s) (x : V) :
    (∑ e ∈ s, if e.src = x then w.edgeCount e else 0) + (if w.dst = x then 1 else 0) =
      (∑ e ∈ s, if e.dst = x then w.edgeCount e else 0) + (if w.src = x then 1 else 0) := by
  induction w using Walk.induction with
  | nil y =>
    simp only [Walk.src_nil, Walk.dst_nil, Walk.edgeCount_nil, ite_self, Finset.sum_const_zero,
      zero_add]
    rfl
  | cons w e' h ih =>
    have he' : e' ∈ s := hw e' ((Walk.memEdge_cons w e' e' h).mpr (Or.inr rfl))
    have hw' : ∀ e, w.memEdge e → e ∈ s :=
      fun e he ↦ hw e ((Walk.memEdge_cons w e e' h).mpr (Or.inl he))
    have hsrc : ∑ e ∈ s, (if e.src = x then (w.cons e' h).edgeCount e else 0) =
        (∑ e ∈ s, if e.src = x then w.edgeCount e else 0) + (if e'.src = x then 1 else 0) := by
      have hsplit : ∀ e ∈ s,
          (if e.src = x then (w.cons e' h).edgeCount e else 0) =
            (if e.src = x then w.edgeCount e else 0) +
              (if e' = e then (if e'.src = x then 1 else 0) else 0) := fun e _ ↦ by
        rw [Walk.edgeCount_cons]
        by_cases heq : e' = e
        · subst heq; split_ifs <;> omega
        · split_ifs <;> omega
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp [he']
    have hdst : ∑ e ∈ s, (if e.dst = x then (w.cons e' h).edgeCount e else 0) =
        (∑ e ∈ s, if e.dst = x then w.edgeCount e else 0) + (if e'.dst = x then 1 else 0) := by
      have hsplit : ∀ e ∈ s,
          (if e.dst = x then (w.cons e' h).edgeCount e else 0) =
            (if e.dst = x then w.edgeCount e else 0) +
              (if e' = e then (if e'.dst = x then 1 else 0) else 0) := fun e _ ↦ by
        rw [Walk.edgeCount_cons]
        by_cases heq : e' = e
        · subst heq; split_ifs <;> omega
        · split_ifs <;> omega
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp [he']
    have ihx := ih hw'
    rw [hsrc, hdst, Walk.dst_cons, Walk.src_cons]
    have hmid : (if w.dst = x then 1 else 0) = (if e'.src = x then 1 else 0) := by
      rw [h]
    omega

private lemma sum_ite_sub_add_eq (s : Finset (Edge G))
    (f g : Edge G → ℕ) (hfg : ∀ e, g e ≤ f e) (P : Edge G → Prop) [DecidablePred P] :
    (∑ e ∈ s, if P e then f e - g e else 0) + (∑ e ∈ s, if P e then g e else 0) =
      ∑ e ∈ s, if P e then f e else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs
  · exact Nat.sub_add_cancel (hfg e)
  · rfl

private lemma exists_loop_le_balanced_nat_flow [DecidableEq V] (s : Finset (Edge G))
    (n : ℕ) (hn : 0 < n) (c : Edge G → ℕ)
    (hsum : ∑ e ∈ s, c e = n)
    (hsupp : ∀ e, e ∉ s → c e = 0)
    (hbal : ∀ x : V,
      (∑ e ∈ s, if e.src = x then c e else 0) = ∑ e ∈ s, if e.dst = x then c e else 0) :
    ∃ L : Walk G, L.IsLoop ∧ ∀ e, L.edgeCount e ≤ c e := by
  classical
  have hex : ∃ e ∈ s, 0 < c e := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ e ∈ s, c e = 0 :=
      Finset.sum_eq_zero fun e he ↦ Nat.eq_zero_of_le_zero (hnone e he)
    omega
  obtain ⟨e₀, he₀s, he₀⟩ := hex
  by_cases hsd : e₀.src = e₀.dst
  · refine ⟨Walk.single e₀, ⟨hsd, by simp⟩, fun e ↦ ?_⟩
    rw [Walk.edgeCount_single]
    split_ifs with heq
    · subst heq; exact he₀
    · exact Nat.zero_le _
  · let P : ℕ → Prop := fun k ↦
      ∃ q : SimpleWalk G, q.1.length = k ∧ 1 ≤ q.1.length ∧ ∀ e, q.1.edgeCount e ≤ c e
    let K : Finset ℕ := (Finset.range (n + 1)).filter P
    have hsimp0 : (Walk.single e₀).IsSimple := by
      rw [Walk.isSimple_def, Walk.single_def, TauCeti.ArrowWalk.isPath_def,
        TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil, List.concat_eq_append,
        List.singleton_append, List.nodup_cons]
      exact ⟨fun hmem ↦ hsd (List.mem_singleton.mp hmem), List.nodup_singleton _⟩
    have h1n : 1 ≤ n := by
      have hle := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) he₀s
      omega
    have h1K : 1 ∈ K := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨Walk.single e₀, hsimp0⟩, Walk.length_single e₀, le_rfl, fun e ↦ ?_⟩
      rw [Walk.edgeCount_single]
      split_ifs with heq
      · subst heq; exact he₀
      · exact Nat.zero_le _
    let kmax := K.max' ⟨1, h1K⟩
    have hkmax := Finset.mem_filter.mp (Finset.max'_mem K ⟨1, h1K⟩)
    obtain ⟨q, hqlen, hq1, hqc⟩ := hkmax.2
    have hqs : ∀ e, q.1.memEdge e → e ∈ s := by
      intro e he
      have hpos := (Walk.edgeCount_pos_iff_memEdge e q.1).mpr he
      by_contra hns
      have hc0 := hsupp e hns
      have hle := hqc e
      omega
    let x := q.1.dst
    have hne_sx : q.1.src ≠ x := by
      intro heq
      have h0 := Walk.length_eq_zero_of_isSimple_of_src_eq_dst q.2 heq
      omega
    have hqbal := sum_edgeCount_src_add_eq_dst_add s q.1 hqs x
    simp only [x, hne_sx, ↓reduceIte, add_zero] at hqbal
    have hsum_le :
        (∑ e ∈ s, if e.dst = x then q.1.edgeCount e else 0) ≤
          ∑ e ∈ s, if e.dst = x then c e else 0 := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      split_ifs
      · exact hqc e
      · exact le_rfl
    have hlt_sum :
        (∑ e ∈ s, if e.src = x then q.1.edgeCount e else 0) <
          ∑ e ∈ s, if e.src = x then c e else 0 := by
      rw [hbal x]
      dsimp only [x] at hqbal hsum_le ⊢
      omega
    obtain ⟨e₁, he₁s, he₁lt⟩ := Finset.exists_lt_of_sum_lt hlt_sum
    have he₁x : e₁.src = x := by
      by_contra hne'
      simp [hne'] at he₁lt
    have he₁lt' : q.1.edgeCount e₁ < c e₁ := by
      simpa [he₁x] using he₁lt
    have hy : e₁.dst ∈ q.1.walk.vertices := by
      by_contra hny
      let q' : Walk G := q.1.cons e₁ he₁x.symm
      have hq'simp : q'.IsSimple := by
        dsimp only [q']
        rw [Walk.isSimple_def, Walk.cons_def, TauCeti.ArrowWalk.isPath_def,
          TauCeti.ArrowWalk.vertices_cons]
        have hnd : q.1.walk.vertices.Nodup :=
          (TauCeti.ArrowWalk.isPath_def _).mp ((Walk.isSimple_def q.1).mp q.2)
        exact hnd.concat hny
      have hq'c : ∀ e, q'.edgeCount e ≤ c e := fun e ↦ by
        dsimp only [q']
        rw [Walk.edgeCount_cons]
        split_ifs with heq
        · subst heq; omega
        · rw [add_zero]; exact hqc e
      have hq's : ∀ e, q'.memEdge e → e ∈ s := fun e he ↦ by
        have hpos := (Walk.edgeCount_pos_iff_memEdge e q').mpr he
        by_contra hns
        have hc0 := hsupp e hns
        have hle := hq'c e
        omega
      have hq'len : q'.length ≤ n := by
        rw [← sum_edgeCount_eq_length_of_subset s q' hq's, ← hsum]
        exact Finset.sum_le_sum fun e _ ↦ hq'c e
      have hq'len_eq : q'.length = kmax + 1 := by
        dsimp only [q']
        rw [Walk.length_cons, hqlen]
      have hk1 : kmax + 1 ∈ K := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by dsimp only [kmax]; omega), ⟨q', hq'simp⟩,
          hq'len_eq, by dsimp only [q']; simp, hq'c⟩
      have hle_max := Finset.le_max' K (kmax + 1) hk1
      omega
    obtain ⟨p₁, p₂, hp⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.AdjHom⟩ q.1.src q.1.dst q.1.walk e₁.dst hy
    let w₁ : Walk G := ⟨q.1.src, e₁.dst, p₁⟩
    let w₂ : Walk G := ⟨e₁.dst, q.1.dst, p₂⟩
    have hq_eq : q.1 = w₁.comp w₂ rfl := by
      have hw : w₁.comp w₂ rfl = ⟨q.1.src, q.1.dst, TauCeti.ArrowWalk.comp p₁ p₂⟩ := rfl
      rw [hw]
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (by
        rw [← Walk.walk_def q.1, hp]))))
    have hw₂d : w₂.dst = e₁.src := he₁x.symm
    let L : Walk G := w₂.cons e₁ hw₂d
    refine ⟨L, ⟨rfl, ?_⟩, fun e ↦ ?_⟩
    · dsimp only [L]
      rw [Walk.length_cons]
      omega
    · have hwe : w₂.edgeCount e ≤ q.1.edgeCount e := by
        have hcomp := congrArg (fun w : Walk G ↦ w.edgeCount e) hq_eq
        rw [Walk.edgeCount_comp w₁ w₂ rfl e] at hcomp
        omega
      dsimp only [L]
      rw [Walk.edgeCount_cons w₂ e e₁ hw₂d]
      split_ifs with heq
      · subst heq; omega
      · rw [add_zero]; exact hwe.trans (hqc e)

private lemma balanced_nat_flow_walkLength_nonneg [DecidableEq V] {ξ : Edge G → ℝ}
    (hloop : NonnegLoopCond ξ) (s : Finset (Edge G)) :
    ∀ n : ℕ, ∀ c : Edge G → ℕ,
      ∑ e ∈ s, c e = n →
      (∀ e, e ∉ s → c e = 0) →
      (∀ x : V,
        (∑ e ∈ s, if e.src = x then c e else 0) = ∑ e ∈ s, if e.dst = x then c e else 0) →
      0 ≤ ∑ e ∈ s, (c e : ℝ) * ξ e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hsum hsupp hbal
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hc0 : ∀ e ∈ s, c e = 0 := fun e he ↦ by
        have hle := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) he
        omega
      exact le_of_eq (Finset.sum_eq_zero fun e he ↦ by simp [hc0 e he]).symm
    · obtain ⟨L, hLloop, hLc⟩ := exists_loop_le_balanced_nat_flow s n hn c hsum hsupp hbal
      have hLs : ∀ e, L.memEdge e → e ∈ s := fun e he ↦ by
        have hpos := (Walk.edgeCount_pos_iff_memEdge e L).mpr he
        by_contra hns
        have hc0 := hsupp e hns
        have hle := hLc e
        omega
      let c' : Edge G → ℕ := fun e ↦ c e - L.edgeCount e
      have hLlen : ∑ e ∈ s, L.edgeCount e = L.length := sum_edgeCount_eq_length_of_subset s L hLs
      have hL1 : 1 ≤ L.length := ((Walk.isLoop_def L).mp hLloop).2
      have hL_le_n : L.length ≤ n := by
        rw [← hLlen, ← hsum]
        exact Finset.sum_le_sum fun e _ ↦ hLc e
      have hsum' : ∑ e ∈ s, c' e = n - L.length := by
        have hadd : (∑ e ∈ s, c' e) + ∑ e ∈ s, L.edgeCount e = ∑ e ∈ s, c e := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          exact Nat.sub_add_cancel (hLc e)
        omega
      have hsupp' : ∀ e, e ∉ s → c' e = 0 := fun e he ↦ by simp [c', hsupp e he]
      have hbalL : ∀ x : V,
          (∑ e ∈ s, if e.src = x then L.edgeCount e else 0) =
            ∑ e ∈ s, if e.dst = x then L.edgeCount e else 0 := fun x ↦ by
        have hb := sum_edgeCount_src_add_eq_dst_add s L hLs x
        have hsd : L.src = L.dst := ((Walk.isLoop_def L).mp hLloop).1
        rw [hsd] at hb
        omega
      have hbal' : ∀ x : V,
          (∑ e ∈ s, if e.src = x then c' e else 0) =
            ∑ e ∈ s, if e.dst = x then c' e else 0 := fun x ↦ by
        have h1 := sum_ite_sub_add_eq s c L.edgeCount hLc (fun e ↦ e.src = x)
        have h2 := sum_ite_sub_add_eq s c L.edgeCount hLc (fun e ↦ e.dst = x)
        have hb := hbal x
        have hbL := hbalL x
        dsimp only [c']
        omega
      have hih : 0 ≤ ∑ e ∈ s, (c' e : ℝ) * ξ e :=
        ih (n - L.length) (by omega) c' hsum' hsupp' hbal'
      have hLnn : 0 ≤ walkLength ξ L := hloop L hLloop
      have heq_sum :
          ∑ e ∈ s, (c e : ℝ) * ξ e = walkLength ξ L + ∑ e ∈ s, (c' e : ℝ) * ξ e := by
        rw [walkLength_eq_sum_edgeCount_of_subset s ξ L hLs, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hce : (c e : ℝ) = (L.edgeCount e : ℝ) + (c' e : ℝ) := by
          have hnat : L.edgeCount e + c' e = c e := Nat.add_sub_of_le (hLc e)
          exact_mod_cast hnat.symm
        rw [hce, add_mul]
      linarith

/-- Under `NonnegLoopCond ξ`, erasing loops from a walk does not increase its `ξ`-length. -/
theorem walkLength_eraseLoops_le_of_nonnegLoopCond {ξ : Edge G → ℝ}
    (hloop : NonnegLoopCond ξ) (w : Walk G) :
    walkLength ξ (w.eraseLoops : Walk G) ≤ walkLength ξ w := by
  classical
  let s : Finset (Edge G) := w.edgeList.toFinset
  let p : Walk G := (w.eraseLoops : Walk G)
  have hws : ∀ e, w.memEdge e → e ∈ s := fun e he ↦
    List.mem_toFinset.mpr ((Walk.memEdge_def e w).mp he)
  have hps : ∀ e, p.memEdge e → e ∈ s := fun e he ↦ hws e (Walk.eraseLoops_memEdge he)
  let c : Edge G → ℕ := fun e ↦ w.edgeCount e - p.edgeCount e
  have hpw : ∀ e, p.edgeCount e ≤ w.edgeCount e := Walk.eraseLoops_edgeCount_le w
  have hsupp : ∀ e, e ∉ s → c e = 0 := fun e hns ↦ by
    have hnw : ¬ w.memEdge e := fun he ↦ hns (hws e he)
    have hw0 : w.edgeCount e = 0 := by
      by_contra hne
      exact hnw ((Walk.edgeCount_pos_iff_memEdge e w).mp (Nat.pos_of_ne_zero hne))
    simp [c, hw0]
  have hbal : ∀ x : V,
      (∑ e ∈ s, if e.src = x then c e else 0) = ∑ e ∈ s, if e.dst = x then c e else 0 := by
    intro x
    have hbw := sum_edgeCount_src_add_eq_dst_add s w hws x
    have hbp := sum_edgeCount_src_add_eq_dst_add s p hps x
    have hsrc : p.src = w.src := Walk.eraseLoops_src w
    have hdst : p.dst = w.dst := Walk.eraseLoops_dst w
    rw [hsrc, hdst] at hbp
    have h1 := sum_ite_sub_add_eq s w.edgeCount p.edgeCount hpw (fun e ↦ e.src = x)
    have h2 := sum_ite_sub_add_eq s w.edgeCount p.edgeCount hpw (fun e ↦ e.dst = x)
    dsimp only [c]
    omega
  have hnonneg : 0 ≤ ∑ e ∈ s, (c e : ℝ) * ξ e :=
    balanced_nat_flow_walkLength_nonneg hloop s (∑ e ∈ s, c e) c rfl hsupp hbal
  have hdiff : walkLength ξ w - walkLength ξ p = ∑ e ∈ s, (c e : ℝ) * ξ e := by
    rw [walkLength_eq_sum_edgeCount_of_subset s ξ w hws,
      walkLength_eq_sum_edgeCount_of_subset s ξ p hps, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hce : (c e : ℝ) = (w.edgeCount e : ℝ) - (p.edgeCount e : ℝ) := by
      have hnat : p.edgeCount e + c e = w.edgeCount e := Nat.add_sub_of_le (hpw e)
      have hreal : (p.edgeCount e : ℝ) + (c e : ℝ) = (w.edgeCount e : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [hce, sub_mul]
  linarith

/-- Under `NonnegLoopCond ξ` on a finite vertex type, whenever a walk connects `x` to `y`, some
simple walk from `x` to `y` attains `signedDist ξ x y`. -/
theorem exists_simple_geodesic_of_nonnegLoopCond [Finite V] {ξ : Edge G → ℝ}
    (hloop : NonnegLoopCond ξ) {x y : V} (hw : ∃ w : Walk G, w.src = x ∧ w.dst = y) :
    ∃ w : SimpleWalk G, w.1.src = x ∧ w.1.dst = y ∧
      (walkLength ξ w.1 : EReal) = signedDist ξ x y := by
  classical
  have instFin : Fintype (SimpleWalk G) := Fintype.ofFinite (SimpleWalk G)
  let T : Finset (SimpleWalk G) := Finset.univ.filter fun w ↦ w.1.src = x ∧ w.1.dst = y
  obtain ⟨w₀, hs₀, hd₀⟩ := hw
  have hTne : T.Nonempty := ⟨w₀.eraseLoops, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa using hs₀, by simpa using hd₀⟩⟩
  obtain ⟨w, hwT, hwmin⟩ := T.exists_min_image (fun w : SimpleWalk G ↦ walkLength ξ w.1) hTne
  obtain ⟨hs, hd⟩ := (Finset.mem_filter.mp hwT).2
  refine ⟨w, hs, hd, le_antisymm ?_ (signedDist_le_walkLength ξ hs hd)⟩
  rw [signedDist_def]
  refine le_sInf fun r ⟨u, hus, hud, hr⟩ ↦ ?_
  subst hr
  rw [EReal.coe_le_coe_iff]
  have huT : u.eraseLoops ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa using hus, by simpa using hud⟩
  exact (hwmin u.eraseLoops huT).trans (walkLength_eraseLoops_le_of_nonnegLoopCond hloop u)

/-- A single edge `e` gives an upper bound `signedDist ξ e.src e.dst ≤ ξ e`. -/
theorem signedDist_le_of_edge (ξ : Edge G → ℝ) (e : Edge G) :
    signedDist ξ e.src e.dst ≤ (ξ e : EReal) :=
  (signedDist_le_walkLength ξ (Walk.src_single e) (Walk.dst_single e)).trans_eq
    (by rw [walkLength_single])

/-- `signedDist ξ x y ≠ ⊤` if and only if some walk connects `x` to `y`. -/
theorem signedDist_ne_top_iff_nonempty_walk (ξ : Edge G → ℝ) (x y : V) :
    signedDist ξ x y ≠ ⊤ ↔ ∃ w : Walk G, w.src = x ∧ w.dst = y := by
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    have hempty : {r : EReal | ∃ w : Walk G, w.src = x ∧ w.dst = y ∧
        r = (walkLength ξ w : EReal)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hs, hd, -⟩
      exact hnone w hs hd
    rw [signedDist_def, hempty, sInf_empty] at hne
    exact hne rfl
  · rintro ⟨w, hs, hd⟩ htop
    have hle := signedDist_le_walkLength ξ hs hd
    rw [htop] at hle
    exact (EReal.coe_lt_top (walkLength ξ w)).not_ge hle

/-- Under `NonnegLoopCond ξ` on a finite vertex type, `signedDist ξ x y` is never `⊥`. -/
theorem signedDist_ne_bot_of_nonnegLoopCond [Finite V] {ξ : Edge G → ℝ}
    (hloop : NonnegLoopCond ξ) (x y : V) : signedDist ξ x y ≠ ⊥ := by
  by_cases hw : ∃ w : Walk G, w.src = x ∧ w.dst = y
  · obtain ⟨w, _, _, heq⟩ := exists_simple_geodesic_of_nonnegLoopCond hloop hw
    rw [← heq]
    exact EReal.coe_ne_bot _
  · have htop : signedDist ξ x y = ⊤ := by
      by_contra hne
      exact hw ((signedDist_ne_top_iff_nonempty_walk ξ x y).mp hne)
    rw [htop]
    simp

/-- Under `NonnegLoopCond ξ`, the self-distance `signedDist ξ x x` equals `0`. -/
theorem signedDist_self_eq_zero_of_nonnegLoopCond {ξ : Edge G → ℝ}
    (hloop : NonnegLoopCond ξ) (x : V) : signedDist ξ x x = 0 := by
  refine le_antisymm (signedDist_self_le_zero ξ x) ?_
  rw [signedDist_def]
  refine le_sInf fun r ⟨w, hs, hd, hr⟩ ↦ ?_
  subst hr
  change (0 : EReal) ≤ (walkLength ξ w : EReal)
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
  rcases Nat.eq_zero_or_pos w.length with hlen0 | hlen1
  · rw [Walk.eq_nil_of_length_zero hlen0, walkLength_nil]
  · exact hloop w ((Walk.isLoop_def w).mpr ⟨hs.trans hd.symm, hlen1⟩)

end NonnegLoopAndGeodesics

section DiscretePoincare
variable {V : Type*} {G : Digraph V}

/-- **Discrete Poincaré's lemma**: on a digraph with finitely many vertices, there exists a node
potential `u : V → ℝ` with `gradNode u ≤ ξ` if and only if `ξ` satisfies the non-negative loop
condition. -/
theorem exists_gradNode_le_iff_nonnegLoopCond [Finite V] (ξ : Edge G → ℝ) :
    (∃ u : V → ℝ, ∀ e : Edge G, gradNode u e ≤ ξ e) ↔ NonnegLoopCond ξ := by
  have instFin : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨u, hu⟩ w hw
    have hsd : w.src = w.dst := ((Walk.isLoop_def w).mp hw).1
    have h0 : walkLength (gradNode u) w = 0 := by
      rw [walkLength_gradNode, hsd, sub_self]
    exact h0 ▸ walkLength_mono hu w
  · intro hloop
    let u : V → ℝ := fun x ↦ (⨅ x₀ : V, signedDist ξ x₀ x).toReal
    have hu_eq : ∀ x : V, ∃ x₀ : V,
        ((u x : ℝ) : EReal) = signedDist ξ x₀ x ∧
          ∀ z : V, signedDist ξ x₀ x ≤ signedDist ξ z x := by
      intro x
      obtain ⟨x₀, _, hx₀min⟩ :=
        Finset.univ.exists_min_image (fun z : V ↦ signedDist ξ z x) ⟨x, Finset.mem_univ x⟩
      have hx₀ : ∀ z : V, signedDist ξ x₀ x ≤ signedDist ξ z x :=
        fun z ↦ hx₀min z (Finset.mem_univ z)
      have hinf : (⨅ z : V, signedDist ξ z x) = signedDist ξ x₀ x :=
        le_antisymm (iInf_le _ x₀) (le_iInf hx₀)
      have hne_top : signedDist ξ x₀ x ≠ ⊤ := by
        have hle := (hx₀ x).trans_eq (signedDist_self_eq_zero_of_nonnegLoopCond hloop x)
        intro htop
        rw [htop] at hle
        exact (EReal.coe_lt_top (0 : ℝ)).not_ge hle
      have hne_bot : signedDist ξ x₀ x ≠ ⊥ := signedDist_ne_bot_of_nonnegLoopCond hloop x₀ x
      refine ⟨x₀, ?_, hx₀⟩
      change (((⨅ z : V, signedDist ξ z x).toReal : ℝ) : EReal) = signedDist ξ x₀ x
      rw [hinf]
      exact EReal.coe_toReal hne_top hne_bot
    refine ⟨u, fun e ↦ ?_⟩
    obtain ⟨x₀, hux, hx₀_min⟩ := hu_eq e.src
    obtain ⟨y₀, huy, hy₀_min⟩ := hu_eq e.dst
    have hne_top1 : signedDist ξ x₀ e.src ≠ ⊤ := by
      rw [← hux]
      exact EReal.coe_ne_top _
    have hne_top2 : signedDist ξ e.src e.dst ≠ ⊤ := by
      have hle := signedDist_le_of_edge ξ e
      intro htop
      rw [htop] at hle
      exact (EReal.coe_lt_top (ξ e)).not_ge hle
    have htri := signedDist_triangle ξ hne_top1 hne_top2
    have hchain : ((u e.dst : ℝ) : EReal) ≤ ((u e.src + ξ e : ℝ) : EReal) := by
      calc ((u e.dst : ℝ) : EReal)
          = signedDist ξ y₀ e.dst := huy
        _ ≤ signedDist ξ x₀ e.dst := hy₀_min x₀
        _ ≤ signedDist ξ x₀ e.src + signedDist ξ e.src e.dst := htri
        _ ≤ ((u e.src : ℝ) : EReal) + (ξ e : EReal) :=
            add_le_add hux.symm.le (signedDist_le_of_edge ξ e)
        _ = ((u e.src + ξ e : ℝ) : EReal) := (EReal.coe_add (u e.src) (ξ e)).symm
    rw [EReal.coe_le_coe_iff] at hchain
    rw [gradNode_def]
    linarith

/-- **1-Lipschitz type estimate**: if `gradNode u ≤ ξ`, then for all `x, y : V`,
`-signedDist ξ y x ≤ (u y - u x : EReal) ≤ signedDist ξ x y`. -/
theorem signedDist_neg_le_sub_le_signedDist {ξ : Edge G → ℝ} {u : V → ℝ}
    (h : ∀ e : Edge G, gradNode u e ≤ ξ e) (x y : V) :
    -signedDist ξ y x ≤ ((u y - u x : ℝ) : EReal) ∧
      ((u y - u x : ℝ) : EReal) ≤ signedDist ξ x y := by
  have hright : ∀ a b : V, ((u b - u a : ℝ) : EReal) ≤ signedDist ξ a b := by
    intro a b
    rw [signedDist_def]
    refine le_sInf fun r hr ↦ ?_
    obtain ⟨w, rfl, rfl, rfl⟩ := hr
    rw [EReal.coe_le_coe_iff, ← walkLength_gradNode u w]
    exact walkLength_mono h w
  refine ⟨?_, hright x y⟩
  have hneg : -((u y - u x : ℝ) : EReal) ≤ signedDist ξ y x := by
    rw [← EReal.coe_neg, neg_sub]
    exact hright y x
  exact EReal.neg_le_of_neg_le hneg

end DiscretePoincare

section ConstitutiveCharacterization
variable {V : Type*} {G : Digraph V}

/-- Characterization of constitutive multiplier existence (with repaired symmetrization): on a
digraph with finitely many vertices and nonnegative flow `i`, there exists `u : V → ℝ` solving
`min (i e) (ξ e - gradNode u e) = 0` for all `e` if and only if `ξ` is odd over `{e | 0 < i e}`
and `symWeightRepaired {e | 0 < i e} ξ` satisfies the non-negative loop condition on
`symDigraph G {e | 0 < i e}`. -/
theorem exists_constitutive_multiplier_iff [Finite V] {i : Edge G → ℝ} (hi : ∀ e, 0 ≤ i e)
    (ξ : Edge G → ℝ) :
    (∃ u : V → ℝ, ∀ e : Edge G, min (i e) (ξ e - gradNode u e) = 0) ↔
      IsOddOver {e : Edge G | 0 < i e} ξ ∧
        NonnegLoopCond (symWeightRepaired {e : Edge G | 0 < i e} ξ) := by
  constructor
  · rintro ⟨u, hu⟩
    have hgrad := (constitutive_iff_gradNode_le_symWeightRepaired hi ξ u).mp hu
    have hloop : NonnegLoopCond (symWeightRepaired {e : Edge G | 0 < i e} ξ) :=
      (exists_gradNode_le_iff_nonnegLoopCond _).mp ⟨u, hgrad⟩
    have hodd : IsOddOver {e : Edge G | 0 < i e} ξ := by
      intro e₁ e₂ h1 h2 hsd hds
      have heq1 : ξ e₁ = gradNode u e₁ := by
        have hm := hu e₁
        rcases min_cases (i e₁) (ξ e₁ - gradNode u e₁) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd (h ▸ hm) (ne_of_gt h1)
        · linarith [h ▸ hm]
      have heq2 : ξ e₂ = gradNode u e₂ := by
        have hm := hu e₂
        rcases min_cases (i e₂) (ξ e₂ - gradNode u e₂) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd (h ▸ hm) (ne_of_gt h2)
        · linarith [h ▸ hm]
      rw [heq1, heq2, gradNode_def, gradNode_def, hsd, hds, neg_sub]
    exact ⟨hodd, hloop⟩
  · rintro ⟨_, hloop⟩
    obtain ⟨u, hu⟩ := (exists_gradNode_le_iff_nonnegLoopCond _).mpr hloop
    exact ⟨u, (constitutive_iff_gradNode_le_symWeightRepaired hi ξ u).mpr hu⟩

/-- Vanishing-form characterization of multiplier existence for nonnegative `(i, ξ)` on a digraph
with finitely many vertices: a multiplier exists if and only if `ξ` vanishes on every opposite
pair in `{e | 0 < i e}` and `symWeightRepaired {e | 0 < i e} ξ` satisfies `NonnegLoopCond`. -/
theorem exists_constitutive_multiplier_iff_vanish [Finite V] {i ξ : Edge G → ℝ}
    (hi : ∀ e, 0 ≤ i e) (hξ : ∀ e, 0 ≤ ξ e) :
    (∃ u : V → ℝ, ∀ e : Edge G, min (i e) (ξ e - gradNode u e) = 0) ↔
      (∀ e₁ e₂ : Edge G, 0 < i e₁ → 0 < i e₂ → e₁.src = e₂.dst → e₁.dst = e₂.src →
        ξ e₁ = 0 ∧ ξ e₂ = 0) ∧
        NonnegLoopCond (symWeightRepaired {e : Edge G | 0 < i e} ξ) := by
  rw [exists_constitutive_multiplier_iff hi ξ, isOddOver_pos_iff_vanish hξ]

/-- On digraphs where no edge in `{e | 0 < i e}` has a reverse edge in `G` (for example,
time-expanded or acyclic graphs), multiplier existence is characterized directly by literal
`symWeight {e | 0 < i e} ξ`. -/
theorem exists_constitutive_multiplier_iff_of_asymm [Finite V] {i : Edge G → ℝ}
    (hi : ∀ e, 0 ≤ i e) (ξ : Edge G → ℝ)
    (hasymm : ∀ e : Edge G, 0 < i e → ¬ G.Adj e.dst e.src) :
    (∃ u : V → ℝ, ∀ e : Edge G, min (i e) (ξ e - gradNode u e) = 0) ↔
      IsOddOver {e : Edge G | 0 < i e} ξ ∧
        NonnegLoopCond (symWeight {e : Edge G | 0 < i e} ξ) := by
  rw [exists_constitutive_multiplier_iff hi ξ,
    symWeightRepaired_eq_symWeight_of_asymm ξ hasymm]

/-- A flow `i : Edge G → ℝ` is a *solution of the constitutive relation* for potential `H` when
`i ∈ orthant (Edge G)` and there exists a node multiplier `u : V → ℝ` solving
`min (i e) (gradWithin H i e - gradNode u e) = 0` for all `e : Edge G`. -/
def IsConstitutiveSol (H : (Edge G → ℝ) → ℝ) (i : Edge G → ℝ) : Prop :=
  i ∈ orthant (Edge G) ∧
    ∃ u : V → ℝ, ∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0

theorem isConstitutiveSol_def (H : (Edge G → ℝ) → ℝ) (i : Edge G → ℝ) :
    IsConstitutiveSol H i ↔
      i ∈ orthant (Edge G) ∧
        ∃ u : V → ℝ, ∀ e : Edge G, min (i e) (gradWithin H i e - gradNode u e) = 0 :=
  Iff.rfl

/-- Multiplier-free characterization of `IsConstitutiveSol` on a digraph with finitely many
vertices. -/
theorem isConstitutiveSol_iff [Finite V] (H : (Edge G → ℝ) → ℝ) (i : Edge G → ℝ) :
    IsConstitutiveSol H i ↔
      i ∈ orthant (Edge G) ∧
        IsOddOver {e : Edge G | 0 < i e} (gradWithin H i) ∧
        NonnegLoopCond (symWeightRepaired {e : Edge G | 0 < i e} (gradWithin H i)) := by
  rw [isConstitutiveSol_def]
  constructor
  · rintro ⟨hi, hu⟩
    have hi' : ∀ e, 0 ≤ i e := (mem_orthant_iff).mp hi
    exact ⟨hi, (exists_constitutive_multiplier_iff hi' (gradWithin H i)).mp hu⟩
  · rintro ⟨hi, h⟩
    have hi' : ∀ e, 0 ≤ i e := (mem_orthant_iff).mp hi
    exact ⟨hi, (exists_constitutive_multiplier_iff hi' (gradWithin H i)).mpr h⟩

/-- Asymmetric-graph specialization of `isConstitutiveSol_iff` using literal `symWeight`. -/
theorem isConstitutiveSol_iff_of_asymm [Finite V] (H : (Edge G → ℝ) → ℝ) (i : Edge G → ℝ)
    (hasymm : ∀ e : Edge G, 0 < i e → ¬ G.Adj e.dst e.src) :
    IsConstitutiveSol H i ↔
      i ∈ orthant (Edge G) ∧
        IsOddOver {e : Edge G | 0 < i e} (gradWithin H i) ∧
        NonnegLoopCond (symWeight {e : Edge G | 0 < i e} (gradWithin H i)) := by
  rw [isConstitutiveSol_iff H i, symWeightRepaired_eq_symWeight_of_asymm _ hasymm]

end ConstitutiveCharacterization

end Papers.arxiv_2503_21039
