module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Topological persistence of
   configuration spaces and independence complexes for digraphs", arXiv:2504.15126,
   https://arxiv.org/abs/2504.15126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.MetricGirth
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Digraph Distances, Reflexive Morphisms, and Strong Totally Geodesic Immersions

This module formalizes Section 2 (`\label{ssa.2}`, Definitions 1–6, Lemmas 2.1 and 2.3–2.4,
Example 2.2, and Propositions 2.5–2.7) of Shiquan Ren, *Topological persistence of configuration
spaces and independence complexes for digraphs* (`arXiv:2504.15126`), under standard Lean axioms on
canonical `Digraph` and `SimpleGraph` carriers (with Examples 2.8–2.9 and the Section 3.1
semimetric counterexamples placed in `Papers.«arxiv-2504.15126».DigraphExamples`):

1. **Elementary paths and canonical symmetric digraph distance**: `ElementaryPath`,
   `IsRegularElemPath`, `IsAllowedElemPath`, `IsGraphAllowedElemPath`, `symmEdist`, infimum
   characterizations over allowed and regular allowed elementary paths, adjacency/separation
   criteria (`symmEdist_eq_one_iff`, `one_lt_symmEdist_iff`), and `SimpleGraph.toDigraph` bridges.
2. **Underlying simple-graph distance comparison**: `edist_toSimpleGraphInclusive_le_symmEdist`,
   equality for bidirected lifts, and `transitiveTournamentFinThree`.
3. **Reflexive (GLMY) morphisms and automorphisms**: `DigraphMorphism`, `GraphMorphism`,
   `DigraphMorphism.toGraphMorphism`, distance contraction, `DigraphAut`, unit-group isomorphisms,
   injective `digraphAutToGraphAut`, and geodesic invariance of automorphisms.
4. **Geodesic immersions, embeddings, half-diameter, and path-connectedness**: symmetric and
   directed geodesic immersions/embeddings, `digraphHalfDiam`, `graphHalfDiam`,
   `IsDigraphPathConnected`, `outForkFinThree` (`0 ← 1 → 2`), passage from all-radius immersions to
   embeddings on path-connected carriers, and canonical `k`-fold product extended distances
   `digraphTupleEdist` and `graphTupleEdist`.

## Main declarations

- `Papers.«arxiv-2504.15126».ElementaryPath`, `Papers.«arxiv-2504.15126».IsRegularElemPath`,
  `Papers.«arxiv-2504.15126».IsAllowedElemPath`, `Papers.«arxiv-2504.15126».IsGraphAllowedElemPath`,
  `Papers.«arxiv-2504.15126».symmEdist`, `Papers.«arxiv-2504.15126».symmEdist_eq_one_iff`,
  `Papers.«arxiv-2504.15126».one_lt_symmEdist_iff`,
  `Papers.«arxiv-2504.15126».digraphTupleEdist`, `Papers.«arxiv-2504.15126».graphTupleEdist`
- `Papers.«arxiv-2504.15126».edist_toSimpleGraphInclusive_le_symmEdist`,
  `Papers.«arxiv-2504.15126».DigraphMorphism`, `Papers.«arxiv-2504.15126».GraphMorphism`,
  `Papers.«arxiv-2504.15126».DigraphAut`, `Papers.«arxiv-2504.15126».digraphAutToGraphAut`
- `Papers.«arxiv-2504.15126».DigraphMorphism.IsStrongTotallyGeodesicEmbedding`,
  `Papers.«arxiv-2504.15126».DigraphMorphism.IsStrongTotallyGeodesicImmersion`,
  `Papers.«arxiv-2504.15126».DigraphMorphism.IsDirectedTotallyGeodesicEmbedding`,
  `Papers.«arxiv-2504.15126».DigraphMorphism.IsDirectedGeodesicImmersion`
- `Papers.«arxiv-2504.15126».digraphHalfDiam`, `Papers.«arxiv-2504.15126».graphHalfDiam`,
  `Papers.«arxiv-2504.15126».IsDigraphPathConnected`,
  `Papers.«arxiv-2504.15126».graph_preconnected_iff_edist_ne_top`,
  `Papers.«arxiv-2504.15126».outForkFinThree`

## Source correspondence

- `independence_complex_for_digraphs_2025may.tex`
  (`arXiv:2504.15126`):
  - `\label{def-dig-25-apr-1}`, `\label{def--2}`, `\label{def--3}`: `ElementaryPath`,
    `IsRegularElemPath`, `IsAllowedElemPath`, `IsGraphAllowedElemPath`, `symmEdist`,
    `symmEdist_eq_iInf_allowedElemPath`, `symmEdist_eq_iInf_regularAllowedElemPath`,
    `edist_toDigraph`, `symmEdist_toDigraph`.
  - `\label{le-2.1}`, `\label{eq--2.a1}`: `edist_toSimpleGraphInclusive_le_symmEdist`,
    `edist_toSimpleGraphInclusive_eq_symmEdist_of_eq_toDigraph`,
    `symmEdist_eq_edist_top_of_toSimpleGraphInclusive_eq_top`, `transitiveTournamentFinThree`.
  - `\label{def-1}`, `\label{le-3.3a}`, `\label{le-2.91}`, `\label{eq-25-03-15-1}`:
    `DigraphMorphism`, `GraphMorphism`, `DigraphMorphism.toGraphMorphism`,
    `DigraphMorphism.edist_map_le`, `DigraphMorphism.symmEdist_map_le`,
    `GraphMorphism.edist_map_le`.
  - `\label{def-2}`, `\label{pr-2.b2}`, `\label{le-2.2}`, `\label{co-2.cc1}`:
    `DigraphMorphism.IsStrongTotallyGeodesicEmbedding`,
    `DigraphMorphism.IsStrongTotallyGeodesicImmersion`, `digraphHalfDiam`, `graphHalfDiam`,
    `IsDigraphPathConnected`, `DigraphAut`, `digraphAutToGraphAut`, `outForkFinThree`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15126

open Function Relation

/-! ### 1. Elementary Paths and Canonical Symmetric Digraph Distance -/

section ElementaryPathsAndDistance
variable {V : Type*}

/-- An elementary `n`-path on a vertex type `V`, given as a sequence `Fin (n + 1) → V`. -/
abbrev ElementaryPath (V : Type*) (n : ℕ) := Fin (n + 1) → V

/-- An elementary `n`-path is regular if all consecutive vertices are distinct. -/
def IsRegularElemPath {n : ℕ} (γ : ElementaryPath V n) : Prop :=
  ∀ j : Fin n, γ j.castSucc ≠ γ j.succ
lemma isRegularElemPath_def {n : ℕ} (γ : ElementaryPath V n) :
    IsRegularElemPath γ = ∀ j : Fin n, γ j.castSucc ≠ γ j.succ := rfl
@[simp, grind =] theorem isRegularElemPath_iff {n : ℕ} {γ : ElementaryPath V n} :
    IsRegularElemPath γ ↔ ∀ j : Fin n, γ j.castSucc ≠ γ j.succ := .rfl

/-- An elementary `n`-path on `V` is allowed in a digraph `D` if each step either traverses a
directed arc of `D` or repeats the current vertex. -/
def IsAllowedElemPath (D : Digraph V) {n : ℕ} (γ : ElementaryPath V n) : Prop :=
  ∀ j : Fin n, D.Adj (γ j.castSucc) (γ j.succ) ∨ γ j.castSucc = γ j.succ
lemma isAllowedElemPath_def (D : Digraph V) {n : ℕ} (γ : ElementaryPath V n) :
    IsAllowedElemPath D γ =
      ∀ j : Fin n, D.Adj (γ j.castSucc) (γ j.succ) ∨ γ j.castSucc = γ j.succ := rfl
@[simp, grind =] theorem isAllowedElemPath_iff {D : Digraph V} {n : ℕ} {γ : ElementaryPath V n} :
    IsAllowedElemPath D γ ↔
      ∀ j : Fin n, D.Adj (γ j.castSucc) (γ j.succ) ∨ γ j.castSucc = γ j.succ := .rfl

/-- An elementary `n`-path on `V` is allowed in a simple graph `G` if each step either traverses an
edge of `G` or repeats the current vertex. -/
def IsGraphAllowedElemPath (G : SimpleGraph V) {n : ℕ} (γ : ElementaryPath V n) : Prop :=
  ∀ j : Fin n, G.Adj (γ j.castSucc) (γ j.succ) ∨ γ j.castSucc = γ j.succ
lemma isGraphAllowedElemPath_def (G : SimpleGraph V) {n : ℕ} (γ : ElementaryPath V n) :
    IsGraphAllowedElemPath G γ =
      ∀ j : Fin n, G.Adj (γ j.castSucc) (γ j.succ) ∨ γ j.castSucc = γ j.succ := rfl
@[simp, grind =] theorem isGraphAllowedElemPath_iff {G : SimpleGraph V} {n : ℕ}
    {γ : ElementaryPath V n} :
    IsGraphAllowedElemPath G γ ↔
      ∀ j : Fin n, G.Adj (γ j.castSucc) (γ j.succ) ∨ γ j.castSucc = γ j.succ := .rfl
theorem isAllowedElemPath_toDigraph_iff {G : SimpleGraph V} {n : ℕ}
    {γ : ElementaryPath V n} :
    IsAllowedElemPath G.toDigraph γ ↔ IsGraphAllowedElemPath G γ := .rfl

/-- Canonical symmetric extended distance `d_{\vec G}(u, v)` on a digraph `D`, defined as the
minimum of the directed extended distances `D.edist u v` and `D.edist v u`. -/
noncomputable def symmEdist (D : Digraph V) (u v : V) : ℕ∞ :=
  min (D.edist u v) (D.edist v u)
lemma symmEdist_def (D : Digraph V) (u v : V) :
    symmEdist D u v = min (D.edist u v) (D.edist v u) := rfl
@[simp] theorem symmEdist_self (D : Digraph V) (v : V) : symmEdist D v v = 0 := by
  simp [symmEdist_def]

/-- Symmetric digraph distance is symmetric in its two vertex arguments. -/
theorem symmEdist_comm (D : Digraph V) (u v : V) : symmEdist D u v = symmEdist D v u :=
  min_comm (D.edist u v) (D.edist v u)
theorem symmEdist_le_edist_left (D : Digraph V) (u v : V) : symmEdist D u v ≤ D.edist u v :=
  min_le_left _ _
theorem symmEdist_le_edist_right (D : Digraph V) (u v : V) : symmEdist D u v ≤ D.edist v u :=
  min_le_right _ _
@[simp] theorem symmEdist_reverse (D : Digraph V) (u v : V) :
    symmEdist D.reverse u v = symmEdist D u v := by
  rw [symmEdist_def, Digraph.edist_reverse, Digraph.edist_reverse, min_comm, symmEdist_def]

/-- On a symmetric digraph, `symmEdist` coincides with the directed distance `D.edist`. -/
theorem symmEdist_eq_edist_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric) (u v : V) :
    symmEdist D u v = D.edist u v := by
  have hrev : D.edist v u = D.edist u v := by
    rw [← D.edist_reverse u v, Digraph.isSymmetric_iff_reverse_eq.mp hD]
  rw [symmEdist_def, hrev, min_self]

@[simp] theorem symmEdist_eq_zero_iff {D : Digraph V} {u v : V} :
    symmEdist D u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  rcases min_cases (D.edist u v) (D.edist v u) with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact Digraph.edist_eq_zero_iff.mp (heq.symm.trans h)
  · exact (Digraph.edist_eq_zero_iff.mp (heq.symm.trans h)).symm

/-- Distinct vertices in any digraph have positive symmetric extended distance. -/
theorem symmEdist_pos_of_ne {D : Digraph V} {u v : V} (hne : u ≠ v) : 0 < symmEdist D u v :=
  pos_iff_ne_zero.mpr (symmEdist_eq_zero_iff.not.mpr hne)

/-- Two vertices lie at symmetric distance `1` in `D` if and only if they are adjacent in the
inclusive underlying simple graph `D.toSimpleGraphInclusive`. -/
@[simp] theorem symmEdist_eq_one_iff {D : Digraph V} {u v : V} :
    symmEdist D u v = 1 ↔ D.toSimpleGraphInclusive.Adj u v := by
  rw [symmEdist_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  constructor
  · intro h
    have hne : u ≠ v := by rintro rfl; simp at h
    rcases min_cases (D.edist u v) (D.edist v u) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact ⟨hne, .inl (Digraph.edist_eq_one_iff.mp (heq.symm.trans h)).1⟩
    · exact ⟨hne, .inr (Digraph.edist_eq_one_iff.mp (heq.symm.trans h)).1⟩
  · rintro ⟨hne, hadj | hadj⟩
    · rw [Digraph.edist_eq_one_of_adj_of_ne hadj hne,
        min_eq_left (Order.one_le_iff_pos.mpr (Digraph.edist_pos_of_ne hne.symm))]
    · rw [Digraph.edist_eq_one_of_adj_of_ne hadj hne.symm,
        min_eq_right (Order.one_le_iff_pos.mpr (Digraph.edist_pos_of_ne hne))]

/-- In a loopless digraph, `symmEdist D u v = 1` holds if and only if `(u, v)` or `(v, u)` is an
arc of `D`. -/
theorem symmEdist_eq_one_iff_adj_or_adj {D : Digraph V} (hD : D.IsLoopless) {u v : V} :
    symmEdist D u v = 1 ↔ D.Adj u v ∨ D.Adj v u := by
  rw [symmEdist_eq_one_iff, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨And.right, fun h ↦ ⟨h.elim hD.ne_of_adj fun hvu ↦ (hD.ne_of_adj hvu).symm, h⟩⟩

/-- Symmetric digraph distance exceeds `1` if and only if the two vertices are distinct and
non-adjacent in `D.toSimpleGraphInclusive`. -/
theorem one_lt_symmEdist_iff {D : Digraph V} {u v : V} :
    1 < symmEdist D u v ↔ u ≠ v ∧ ¬ D.toSimpleGraphInclusive.Adj u v := by
  refine ⟨fun h ↦ ⟨by rintro rfl; simp at h, fun hadj ↦ h.ne' (symmEdist_eq_one_iff.mpr hadj)⟩,
    fun ⟨hne, hnadj⟩ ↦ lt_of_le_of_ne (Order.one_le_iff_pos.mpr (symmEdist_pos_of_ne hne))
      fun heq ↦ hnadj (symmEdist_eq_one_iff.mp heq.symm)⟩

private lemma edist_le_of_isAllowedElemPath {D : Digraph V} {n : ℕ} {γ : ElementaryPath V n}
    (hγ : IsAllowedElemPath D γ) : D.edist (γ 0) (γ (Fin.last n)) ≤ n := by
  induction n with
  | zero => rw [show (Fin.last 0 : Fin 1) = 0 from rfl]; simp
  | succ m ih =>
    let γ' : ElementaryPath V m := fun i ↦ γ i.castSucc
    have hstep : D.edist (γ (Fin.castSucc (Fin.last m))) (γ (Fin.last (m + 1))) ≤ 1 :=
      (hγ (Fin.last m)).elim Digraph.edist_le_of_adj fun heq ↦ by rw [heq]; simp
    exact (D.edist_triangle _ _ _).trans
      (by simpa [Nat.cast_add, γ'] using add_le_add (ih (γ := γ') fun j ↦ hγ j.castSucc) hstep)

private lemma exists_regularAllowedElemPath_of_edist_eq_coe {D : Digraph V} {u v : V} {n : ℕ}
    (h : D.edist u v = n) :
    ∃ γ : ElementaryPath V n,
      IsRegularElemPath γ ∧ IsAllowedElemPath D γ ∧ γ 0 = u ∧ γ (Fin.last n) = v := by
  obtain ⟨p, hp, rfl⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe h
  have hlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  have hchain := List.isChain_iff_getElem.mp (Digraph.isChain_vertices p)
  let γ : ElementaryPath V p.length := fun i ↦ p.vertices[i.val]'(by omega)
  refine ⟨γ, fun j heq ↦ Nat.ne_of_lt (Nat.lt_succ_self j.val)
    ((List.Nodup.getElem_inj_iff hnodup).mp heq),
    fun j ↦ .inl (hchain j.val (by omega)),
    @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ u v p, ?_⟩
  have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ u v p
  have hgl := @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ u v p hne
  rw [List.getLast_eq_getElem] at hgl
  simpa [γ, hlen] using hgl

/-- Directed extended distance equals the infimum of lengths of allowed elementary paths from `u`
to `v`. -/
theorem edist_eq_iInf_allowedElemPath (D : Digraph V) (u v : V) :
    D.edist u v =
      ⨅ (n : ℕ) (_ : ∃ γ : ElementaryPath V n,
        IsAllowedElemPath D γ ∧ γ 0 = u ∧ γ (Fin.last n) = v), (n : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun n ⟨γ, hγ, hu, hv⟩ ↦ hu ▸ hv ▸ edist_le_of_isAllowedElemPath hγ)
    ?_
  cases h : D.edist u v with
  | top => exact le_top
  | coe n =>
    obtain ⟨γ, _, hγ, hu, hv⟩ := exists_regularAllowedElemPath_of_edist_eq_coe h
    exact iInf₂_le n ⟨γ, hγ, hu, hv⟩

/-- Directed extended distance equals the infimum of lengths of regular allowed elementary paths
from `u` to `v`. -/
theorem edist_eq_iInf_regularAllowedElemPath (D : Digraph V) (u v : V) :
    D.edist u v =
      ⨅ (n : ℕ) (_ : ∃ γ : ElementaryPath V n,
        IsRegularElemPath γ ∧ IsAllowedElemPath D γ ∧ γ 0 = u ∧ γ (Fin.last n) = v), (n : ℕ∞) := by
  refine le_antisymm
    (le_iInf₂ fun n ⟨γ, _, hγ, hu, hv⟩ ↦ hu ▸ hv ▸ edist_le_of_isAllowedElemPath hγ) ?_
  cases h : D.edist u v with
  | top => exact le_top
  | coe n =>
    obtain ⟨γ, hreg, hγ, hu, hv⟩ := exists_regularAllowedElemPath_of_edist_eq_coe h
    exact iInf₂_le n ⟨γ, hreg, hγ, hu, hv⟩

private lemma min_iInf_or {P Q : ℕ → Prop} :
    min (⨅ (n : ℕ) (_ : P n), (n : ℕ∞)) (⨅ (n : ℕ) (_ : Q n), (n : ℕ∞)) =
      ⨅ (n : ℕ) (_ : P n ∨ Q n), (n : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun n hn ↦ hn.elim (fun hp ↦ min_le_of_left_le (iInf₂_le n hp))
    (fun hq ↦ min_le_of_right_le (iInf₂_le n hq)))
    (le_min (le_iInf₂ fun n hp ↦ iInf₂_le n (.inl hp)) (le_iInf₂ fun n hq ↦ iInf₂_le n (.inr hq)))

/-- Symmetric digraph distance equals the infimum of lengths of allowed elementary paths on `D`
running either from `u` to `v` or from `v` to `u`. -/
theorem symmEdist_eq_iInf_allowedElemPath (D : Digraph V) (u v : V) :
    symmEdist D u v =
      ⨅ (n : ℕ) (_ : ∃ γ : ElementaryPath V n, IsAllowedElemPath D γ ∧
        ((γ 0 = u ∧ γ (Fin.last n) = v) ∨ (γ 0 = v ∧ γ (Fin.last n) = u))), (n : ℕ∞) := by
  rw [symmEdist_def, edist_eq_iInf_allowedElemPath D u v, edist_eq_iInf_allowedElemPath D v u,
    min_iInf_or]
  simp only [← exists_or, ← and_or_left]

/-- Symmetric digraph distance equals the infimum of lengths of regular allowed elementary paths on
`D` running either from `u` to `v` or from `v` to `u`. -/
theorem symmEdist_eq_iInf_regularAllowedElemPath (D : Digraph V) (u v : V) :
    symmEdist D u v =
      ⨅ (n : ℕ) (_ : ∃ γ : ElementaryPath V n, IsRegularElemPath γ ∧ IsAllowedElemPath D γ ∧
        ((γ 0 = u ∧ γ (Fin.last n) = v) ∨ (γ 0 = v ∧ γ (Fin.last n) = u))), (n : ℕ∞) := by
  rw [symmEdist_def, edist_eq_iInf_regularAllowedElemPath D u v,
    edist_eq_iInf_regularAllowedElemPath D v u, min_iInf_or]
  simp only [← exists_or, ← and_or_left]

/-- Directed distance on the bidirected digraph `G.toDigraph` coincides with `G.edist`. -/
@[simp] theorem edist_toDigraph (G : SimpleGraph V) (u v : V) :
    G.toDigraph.edist u v = G.edist u v := by
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.edist]
    refine le_iInf fun w ↦ ?_
    induction w with
    | nil => simp
    | @cons x y z hadj _ ih =>
      exact (G.toDigraph.edist_triangle x y z).trans
        (by simpa [Nat.cast_add, add_comm] using add_le_add (Digraph.edist_le_of_adj hadj) ih)
  · rw [Digraph.edist_def]
    refine le_iInf fun p ↦ ?_
    induction p with
    | nil => simp
    | @cons x y q e ih =>
      have htr : G.edist u y ≤ G.edist u x + G.edist x y := SimpleGraph.edist_triangle
      exact htr.trans
        (by simpa [Nat.cast_add] using
          add_le_add ih (SimpleGraph.edist_eq_one_iff_adj.mpr e.down).le)

/-- Symmetric distance on the bidirected digraph `G.toDigraph` coincides with `G.edist`. -/
@[simp] theorem symmEdist_toDigraph (G : SimpleGraph V) (u v : V) :
    symmEdist G.toDigraph u v = G.edist u v := by
  rw [symmEdist_def, edist_toDigraph, edist_toDigraph, SimpleGraph.edist_comm, min_self]

/-- Simple-graph extended distance equals the infimum of lengths of regular allowed elementary
paths on `G` from `u` to `v`. -/
theorem graph_edist_eq_iInf_regularAllowedElemPath (G : SimpleGraph V) (u v : V) :
    G.edist u v =
      ⨅ (n : ℕ) (_ : ∃ γ : ElementaryPath V n,
        IsRegularElemPath γ ∧ IsGraphAllowedElemPath G γ ∧ γ 0 = u ∧ γ (Fin.last n) = v),
        (n : ℕ∞) := by
  rw [← edist_toDigraph G u v, edist_eq_iInf_regularAllowedElemPath]; rfl

end ElementaryPathsAndDistance

/-! ### 2. Underlying Graph Distance Comparison and Complete-Graph Example -/

section UnderlyingGraphComparison
variable {V : Type*}

private lemma edist_toSimpleGraphInclusive_le_edist (D : Digraph V) (u v : V) :
    D.toSimpleGraphInclusive.edist u v ≤ D.edist u v := by
  rw [Digraph.edist_def]
  refine le_iInf fun p ↦ ?_
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    have htr : D.toSimpleGraphInclusive.edist u y ≤
        D.toSimpleGraphInclusive.edist u x + D.toSimpleGraphInclusive.edist x y :=
      SimpleGraph.edist_triangle
    have hstep : D.toSimpleGraphInclusive.edist x y ≤ 1 := by
      by_cases hxy : x = y
      · subst hxy; simp
      · have hadj : D.toSimpleGraphInclusive.Adj x y := ⟨hxy, .inl e.down⟩
        exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
    exact htr.trans (by simpa [Nat.cast_add] using add_le_add ih hstep)

/-- For every digraph `D` and vertices `u, v`, the extended distance on the inclusive underlying
simple graph `D.toSimpleGraphInclusive` is bounded above by `symmEdist D u v`. -/
theorem edist_toSimpleGraphInclusive_le_symmEdist (D : Digraph V) (u v : V) :
    D.toSimpleGraphInclusive.edist u v ≤ symmEdist D u v :=
  le_min (edist_toSimpleGraphInclusive_le_edist D u v)
    (SimpleGraph.edist_comm.trans_le (edist_toSimpleGraphInclusive_le_edist D v u))

/-- When `D` equals the bidirected lift of its inclusive underlying simple graph, underlying graph
distance and `symmEdist D` coincide everywhere. -/
theorem edist_toSimpleGraphInclusive_eq_symmEdist_of_eq_toDigraph {D : Digraph V}
    (h : D = D.toSimpleGraphInclusive.toDigraph) (u v : V) :
    D.toSimpleGraphInclusive.edist u v = symmEdist D u v := by
  conv_rhs => rw [h]
  exact (symmEdist_toDigraph D.toSimpleGraphInclusive u v).symm

/-- Any digraph whose inclusive underlying simple graph is the complete graph `⊤` has symmetric
distance identical to `(⊤ : SimpleGraph V).edist`. -/
theorem symmEdist_eq_edist_top_of_toSimpleGraphInclusive_eq_top {D : Digraph V}
    (hD : D.toSimpleGraphInclusive = ⊤) (u v : V) :
    symmEdist D u v = (⊤ : SimpleGraph V).edist u v := by
  by_cases huv : u = v
  · subst huv; simp
  · have hadj : D.toSimpleGraphInclusive.Adj u v := by rw [hD]; exact huv
    rw [symmEdist_eq_one_iff.mpr hadj, SimpleGraph.edist_eq_one_iff_adj.mpr huv]

/-- Explicit loopless transitive tournament on `Fin 3` (`u < v`) whose underlying simple graph is
`⊤` yet which is strictly smaller than `(⊤ : SimpleGraph (Fin 3)).toDigraph`. -/
def transitiveTournamentFinThree : Digraph (Fin 3) where Adj u v := u < v
lemma transitiveTournamentFinThree_def : transitiveTournamentFinThree = ⟨(· < ·)⟩ := rfl
@[simp] theorem transitiveTournamentFinThree_adj (u v : Fin 3) :
    transitiveTournamentFinThree.Adj u v ↔ u < v := .rfl

/-- `transitiveTournamentFinThree` is loopless, has inclusive underlying graph `⊤`, satisfies
`symmEdist = (⊤ : SimpleGraph (Fin 3)).edist`, and is distinct from `(⊤ : SimpleGraph _).toDigraph`.
-/
theorem transitiveTournamentFinThree_spec :
    transitiveTournamentFinThree.IsLoopless ∧
      transitiveTournamentFinThree.toSimpleGraphInclusive = ⊤ ∧
      transitiveTournamentFinThree ≠ (⊤ : SimpleGraph (Fin 3)).toDigraph ∧
      ∀ u v : Fin 3,
        symmEdist transitiveTournamentFinThree u v = (⊤ : SimpleGraph (Fin 3)).edist u v := by
  have htop : transitiveTournamentFinThree.toSimpleGraphInclusive = ⊤ := by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      transitiveTournamentFinThree_adj, SimpleGraph.top_adj]
    exact ⟨And.left, fun h ↦ ⟨h, lt_or_gt_of_ne h⟩⟩
  refine ⟨fun _ ↦ lt_irrefl _, htop, fun heq ↦ ?_,
    symmEdist_eq_edist_top_of_toSimpleGraphInclusive_eq_top htop⟩
  have h10 : (⊤ : SimpleGraph (Fin 3)).toDigraph.Adj 1 0 := by
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]; decide
  rw [← heq, transitiveTournamentFinThree_adj] at h10
  exact absurd h10 (by decide)

end UnderlyingGraphComparison

/-! ### 3. Reflexive (GLMY) Morphisms and Automorphisms -/

section MorphismsAndAutomorphisms
variable {V V' V'' : Type*}

/-- A reflexive (GLMY) morphism of digraphs `φ : DigraphMorphism D D'`, sending each directed arc
`(u, v)` of `D` either to a directed arc `(φ u, φ v)` of `D'` or to a degenerate vertex `φ u = φ v`.
-/
structure DigraphMorphism (D : Digraph V) (D' : Digraph V') where
  /-- Underlying map on vertices. -/
  toFun : V → V'
  /-- Every arc maps either to an arc or to an equality of endpoints. -/
  map_adj' : ∀ ⦃u v : V⦄, D.Adj u v → D'.Adj (toFun u) (toFun v) ∨ toFun u = toFun v

/-- A reflexive (simplicial) morphism of simple graphs `ψ : GraphMorphism G G'`, sending each edge
`{u, v}` of `G` either to an edge `{ψ u, ψ v}` of `G'` or to a single vertex `ψ u = ψ v`. -/
structure GraphMorphism (G : SimpleGraph V) (G' : SimpleGraph V') where
  /-- Underlying map on vertices. -/
  toFun : V → V'
  /-- Every edge maps either to an edge or to an equality of endpoints. -/
  map_adj' : ∀ ⦃u v : V⦄, G.Adj u v → G'.Adj (toFun u) (toFun v) ∨ toFun u = toFun v

namespace GraphMorphism
variable {G : SimpleGraph V} {G' : SimpleGraph V'} {G'' : SimpleGraph V''}

/-- `FunLike` coercion for `GraphMorphism`. -/
instance instFunLike : FunLike (GraphMorphism G G') V V' where
  coe := GraphMorphism.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (ψ : GraphMorphism G G') : ψ.toFun = ψ := rfl
@[simp] theorem coe_mk (f : V → V') (hf) : ⇑(GraphMorphism.mk (G := G) (G' := G') f hf) = f := rfl
@[ext] theorem ext {ψ χ : GraphMorphism G G'} (h : ∀ v, ψ v = χ v) : ψ = χ := DFunLike.ext ψ χ h

/-- Edge-or-equality preservation law for `GraphMorphism`. -/
theorem map_adj (ψ : GraphMorphism G G') {u v : V} (h : G.Adj u v) :
    G'.Adj (ψ u) (ψ v) ∨ ψ u = ψ v := ψ.map_adj' h

/-- Identity reflexive graph morphism on `G`. -/
def id (G : SimpleGraph V) : GraphMorphism G G := ⟨_root_.id, fun _ _ h ↦ .inl h⟩
@[simp] theorem id_apply (G : SimpleGraph V) (v : V) : GraphMorphism.id G v = v := rfl

/-- Composition of reflexive graph morphisms. -/
def comp (χ : GraphMorphism G' G'') (ψ : GraphMorphism G G') : GraphMorphism G G'' :=
  ⟨χ ∘ ψ, fun _ _ h ↦ (ψ.map_adj h).elim (fun h' ↦ χ.map_adj h') fun heq ↦ .inr (congrArg χ heq)⟩
@[simp] theorem comp_apply (χ : GraphMorphism G' G'') (ψ : GraphMorphism G G') (v : V) :
    χ.comp ψ v = χ (ψ v) := rfl

/-- Monoid structure on reflexive endomorphisms `GraphMorphism G G` under composition. -/
instance instMonoidEnd (G : SimpleGraph V) : Monoid (GraphMorphism G G) where
  mul := comp
  one := id G
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- Promote a strict graph homomorphism `G →g G'` to a reflexive `GraphMorphism`. -/
def ofHom (f : G →g G') : GraphMorphism G G' := ⟨f, fun _ _ h ↦ .inl (f.map_adj h)⟩
@[simp] theorem ofHom_apply (f : G →g G') (v : V) : ofHom f v = f v := rfl

/-- Promote a graph isomorphism `G ≃g G'` to a reflexive `GraphMorphism`. -/
def ofIso (e : G ≃g G') : GraphMorphism G G' := ofHom e.toHom
@[simp] theorem ofIso_apply (e : G ≃g G') (v : V) : ofIso e v = e v := rfl

/-- View a reflexive graph morphism `GraphMorphism G G'` as a `DigraphMorphism` between bidirected
lifts. -/
def toDigraphMorphism (ψ : GraphMorphism G G') : DigraphMorphism G.toDigraph G'.toDigraph :=
  ⟨ψ, ψ.map_adj'⟩

end GraphMorphism

namespace DigraphMorphism
variable {D : Digraph V} {D' : Digraph V'} {D'' : Digraph V''}

/-- `FunLike` coercion for `DigraphMorphism`. -/
instance instFunLike : FunLike (DigraphMorphism D D') V V' where
  coe := DigraphMorphism.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (φ : DigraphMorphism D D') : φ.toFun = φ := rfl
@[simp] theorem coe_mk (f : V → V') (hf) : ⇑(DigraphMorphism.mk (D := D) (D' := D') f hf) = f := rfl
@[ext] theorem ext {φ ψ : DigraphMorphism D D'} (h : ∀ v, φ v = ψ v) : φ = ψ := DFunLike.ext φ ψ h

/-- Arc-or-equality preservation law for `DigraphMorphism`. -/
theorem map_adj (φ : DigraphMorphism D D') {u v : V} (h : D.Adj u v) :
    D'.Adj (φ u) (φ v) ∨ φ u = φ v := φ.map_adj' h

/-- Identity reflexive digraph morphism on `D`. -/
def id (D : Digraph V) : DigraphMorphism D D := ⟨_root_.id, fun _ _ h ↦ .inl h⟩
@[simp] theorem id_apply (D : Digraph V) (v : V) : DigraphMorphism.id D v = v := rfl

/-- Composition of reflexive digraph morphisms. -/
def comp (ψ : DigraphMorphism D' D'') (φ : DigraphMorphism D D') : DigraphMorphism D D'' :=
  ⟨ψ ∘ φ, fun _ _ h ↦ (φ.map_adj h).elim (fun h' ↦ ψ.map_adj h') fun heq ↦ .inr (congrArg ψ heq)⟩
@[simp] theorem comp_apply (ψ : DigraphMorphism D' D'') (φ : DigraphMorphism D D') (v : V) :
    ψ.comp φ v = ψ (φ v) := rfl

/-- Monoid structure on reflexive endomorphisms `DigraphMorphism D D` under composition. -/
instance instMonoidEnd (D : Digraph V) : Monoid (DigraphMorphism D D) where
  mul := comp
  one := id D
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- Promote an arc-preserving homomorphism `Digraph.Hom` to a reflexive `DigraphMorphism`. -/
def ofHom (f : D.Hom D') : DigraphMorphism D D' := ⟨f, fun _ _ h ↦ .inl (f.map_rel h)⟩
@[simp] theorem ofHom_apply (f : D.Hom D') (v : V) : ofHom f v = f v := rfl

/-- Promote a digraph isomorphism `Digraph.Iso` to a reflexive `DigraphMorphism`. -/
def ofIso (e : D.Iso D') : DigraphMorphism D D' := ofHom e.toRelEmbedding.toRelHom
@[simp] theorem ofIso_apply (e : D.Iso D') (v : V) : ofIso e v = e v := rfl

/-- Reflexive digraph morphisms push allowed elementary paths forward to allowed elementary paths.
-/
theorem map_isAllowedElemPath (φ : DigraphMorphism D D') {n : ℕ} {γ : ElementaryPath V n}
    (hγ : IsAllowedElemPath D γ) : IsAllowedElemPath D' (φ ∘ γ) :=
  fun j ↦ (hγ j).elim (fun hadj ↦ φ.map_adj hadj) fun heq ↦ .inr (congrArg φ heq)

/-- Any reflexive digraph morphism `φ : DigraphMorphism D D'` induces a reflexive graph morphism
between the inclusive underlying simple graphs `D.toSimpleGraphInclusive` and
`D'.toSimpleGraphInclusive`, without looplessness assumptions. -/
def toGraphMorphism (φ : DigraphMorphism D D') :
    GraphMorphism D.toSimpleGraphInclusive D'.toSimpleGraphInclusive where
  toFun := φ
  map_adj' u v h := by
    by_cases hφ : φ u = φ v
    · exact .inr hφ
    · exact .inl ⟨hφ, h.2.imp (fun huv ↦ (φ.map_adj huv).resolve_right hφ)
        fun hvu ↦ (φ.map_adj hvu).resolve_right (Ne.symm hφ)⟩

@[simp] theorem toGraphMorphism_apply (φ : DigraphMorphism D D') (v : V) :
    φ.toGraphMorphism v = φ v := rfl

/-- Reflexive digraph morphisms contract directed extended distance `Digraph.edist`. -/
theorem edist_map_le (φ : DigraphMorphism D D') (u v : V) :
    D'.edist (φ u) (φ v) ≤ D.edist u v := by
  rw [Digraph.edist_def D]
  refine le_iInf fun p ↦ ?_
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    have hstep : D'.edist (φ x) (φ y) ≤ 1 :=
      (φ.map_adj e.down).elim Digraph.edist_le_of_adj fun heq ↦ by rw [heq]; simp
    exact (D'.edist_triangle _ _ _).trans (by simpa [Nat.cast_add] using add_le_add ih hstep)

/-- Reflexive digraph morphisms contract canonical symmetric digraph distance `symmEdist`. -/
theorem symmEdist_map_le (φ : DigraphMorphism D D') (u v : V) :
    symmEdist D' (φ u) (φ v) ≤ symmEdist D u v :=
  min_le_min (φ.edist_map_le u v) (φ.edist_map_le v u)

end DigraphMorphism

@[simp] theorem GraphMorphism.toDigraphMorphism_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    (ψ : GraphMorphism G G') (v : V) : ψ.toDigraphMorphism v = ψ v := rfl

/-- Reflexive graph morphisms contract `SimpleGraph.edist`. -/
theorem GraphMorphism.edist_map_le {G : SimpleGraph V} {G' : SimpleGraph V'}
    (ψ : GraphMorphism G G') (u v : V) :
    G'.edist (ψ u) (ψ v) ≤ G.edist u v := by
  simpa only [edist_toDigraph, GraphMorphism.toDigraphMorphism_apply] using
    ψ.toDigraphMorphism.edist_map_le u v

/-- Automorphism group of a digraph `D`, defined as self-isomorphisms `D.Iso D`. -/
abbrev DigraphAut (D : Digraph V) := D.Iso D

/-- On a loopless digraph `D`, `DigraphAut D` is canonically isomorphic as a group to the unit group
`(DigraphMorphism D D)ˣ` of invertible reflexive digraph morphisms. -/
def digraphAutMulEquivUnits {D : Digraph V} (hD : D.IsLoopless) :
    DigraphAut D ≃* (DigraphMorphism D D)ˣ where
  toFun φ :=
    { val := DigraphMorphism.ofIso φ
      inv := DigraphMorphism.ofIso φ.symm
      val_inv := by ext v; exact φ.apply_symm_apply v
      inv_val := by ext v; exact φ.symm_apply_apply v }
  invFun u :=
    { toFun := u.val
      invFun := u.inv
      left_inv := fun v ↦ DFunLike.congr_fun u.inv_val v
      right_inv := fun v ↦ DFunLike.congr_fun u.val_inv v
      map_rel_iff' := fun {x y} ↦ by
        change D.Adj (u.val x) (u.val y) ↔ D.Adj x y
        have hinj : Injective u.val :=
          LeftInverse.injective fun v ↦ DFunLike.congr_fun u.inv_val v
        refine ⟨fun hadj ↦ ?_, fun hadj ↦ (u.val.map_adj hadj).resolve_right
          (hinj.ne (hD.ne_of_adj hadj))⟩
        have hne : x ≠ y := fun heq ↦ hD.ne_of_adj hadj (congrArg u.val heq)
        have h := u.inv.map_adj hadj
        have hinvx : u.inv (u.val x) = x := DFunLike.congr_fun u.inv_val x
        have hinvy : u.inv (u.val y) = y := DFunLike.congr_fun u.inv_val y
        rw [hinvx, hinvy] at h
        exact h.resolve_right hne }
  left_inv _ := RelIso.ext fun _ ↦ rfl
  right_inv _ := Units.ext (DigraphMorphism.ext fun _ ↦ rfl)
  map_mul' _ _ := Units.ext (DigraphMorphism.ext fun _ ↦ rfl)

@[simp] theorem digraphAutMulEquivUnits_val_apply {D : Digraph V} (hD : D.IsLoopless)
    (φ : DigraphAut D) (v : V) : ((digraphAutMulEquivUnits hD φ).val : V → V) v = φ v := rfl
@[simp] theorem digraphAutMulEquivUnits_symm_apply {D : Digraph V} (hD : D.IsLoopless)
    (u : (DigraphMorphism D D)ˣ) (v : V) : (digraphAutMulEquivUnits hD).symm u v = u.val v := rfl

/-- For every simple graph `G`, `G.Aut` is canonically isomorphic as a group to the unit group
`(GraphMorphism G G)ˣ` of invertible reflexive graph morphisms. -/
def graphAutMulEquivUnits (G : SimpleGraph V) : G.Aut ≃* (GraphMorphism G G)ˣ where
  toFun ψ :=
    { val := GraphMorphism.ofIso ψ
      inv := GraphMorphism.ofIso ψ.symm
      val_inv := by ext v; exact ψ.apply_symm_apply v
      inv_val := by ext v; exact ψ.symm_apply_apply v }
  invFun u :=
    { toFun := u.val
      invFun := u.inv
      left_inv := fun v ↦ DFunLike.congr_fun u.inv_val v
      right_inv := fun v ↦ DFunLike.congr_fun u.val_inv v
      map_rel_iff' := fun {x y} ↦ by
        change G.Adj (u.val x) (u.val y) ↔ G.Adj x y
        have hinj : Injective u.val :=
          LeftInverse.injective fun v ↦ DFunLike.congr_fun u.inv_val v
        refine ⟨fun hadj ↦ ?_, fun hadj ↦ (u.val.map_adj hadj).resolve_right (hinj.ne hadj.ne)⟩
        have hne : x ≠ y := fun heq ↦ hadj.ne (congrArg u.val heq)
        have h := u.inv.map_adj hadj
        have hinvx : u.inv (u.val x) = x := DFunLike.congr_fun u.inv_val x
        have hinvy : u.inv (u.val y) = y := DFunLike.congr_fun u.inv_val y
        rw [hinvx, hinvy] at h
        exact h.resolve_right hne }
  left_inv _ := RelIso.ext fun _ ↦ rfl
  right_inv _ := Units.ext (GraphMorphism.ext fun _ ↦ rfl)
  map_mul' _ _ := Units.ext (GraphMorphism.ext fun _ ↦ rfl)

@[simp] theorem graphAutMulEquivUnits_val_apply (G : SimpleGraph V) (ψ : G.Aut) (v : V) :
    ((graphAutMulEquivUnits G ψ).val : V → V) v = ψ v := rfl
@[simp] theorem graphAutMulEquivUnits_symm_apply (G : SimpleGraph V)
    (u : (GraphMorphism G G)ˣ) (v : V) : (graphAutMulEquivUnits G).symm u v = u.val v := rfl

/-- Canonical group homomorphism embedding `DigraphAut D` into the automorphism group
`D.toSimpleGraphInclusive.Aut` of its inclusive underlying simple graph. -/
def digraphAutToGraphAut (D : Digraph V) : DigraphAut D →* D.toSimpleGraphInclusive.Aut where
  toFun φ :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, RelIso.coe_fn_toEquiv]
        exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (congrArg φ heq),
            h.imp φ.map_rel_iff.mp φ.map_rel_iff.mp⟩,
          fun ⟨hne, h⟩ ↦ ⟨φ.injective.ne hne, h.imp φ.map_rel_iff.mpr φ.map_rel_iff.mpr⟩⟩ }
  map_one' := RelIso.ext fun _ ↦ rfl
  map_mul' _ _ := RelIso.ext fun _ ↦ rfl

@[simp] theorem digraphAutToGraphAut_apply (D : Digraph V) (φ : DigraphAut D) (v : V) :
    digraphAutToGraphAut D φ v = φ v := rfl

/-- `digraphAutToGraphAut D` is injective, realizing `DigraphAut D` as a subgroup of
`D.toSimpleGraphInclusive.Aut`. -/
theorem digraphAutToGraphAut_injective (D : Digraph V) : Injective (digraphAutToGraphAut D) :=
  fun _ _ h ↦ RelIso.ext fun v ↦ DFunLike.congr_fun h v

/-- Every digraph automorphism preserves canonical symmetric distance `symmEdist`. -/
@[simp] theorem DigraphAut.symmEdist_eq {D : Digraph V} (φ : DigraphAut D) (u v : V) :
    symmEdist D (φ u) (φ v) = symmEdist D u v := by
  rw [symmEdist_def, φ.edist_eq, φ.edist_eq, symmEdist_def]

end MorphismsAndAutomorphisms

/-! ### 4. Strong Totally Geodesic Immersions, Embeddings, Radius, and Path-Connectedness -/

section GeodesicImmersionsAndConnectedness
variable {V V' V'' : Type*}

namespace DigraphMorphism
variable {D : Digraph V} {D' : Digraph V'} {D'' : Digraph V''}

/-- A reflexive digraph morphism `φ` is a strong totally geodesic embedding if it preserves
`symmEdist` globally across all pairs of vertices. -/
def IsStrongTotallyGeodesicEmbedding (φ : DigraphMorphism D D') : Prop :=
  ∀ u v : V, symmEdist D u v = symmEdist D' (φ u) (φ v)
lemma isStrongTotallyGeodesicEmbedding_def (φ : DigraphMorphism D D') :
    φ.IsStrongTotallyGeodesicEmbedding =
      ∀ u v : V, symmEdist D u v = symmEdist D' (φ u) (φ v) := rfl
@[simp, grind =] theorem isStrongTotallyGeodesicEmbedding_iff {φ : DigraphMorphism D D'} :
    φ.IsStrongTotallyGeodesicEmbedding ↔
      ∀ u v : V, symmEdist D u v = symmEdist D' (φ u) (φ v) := .rfl

/-- Every strong totally geodesic embedding of digraphs is injective on vertices. -/
theorem IsStrongTotallyGeodesicEmbedding.injective {φ : DigraphMorphism D D'}
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) : Injective φ := fun u v heq ↦ by
  have h := hφ u v; rwa [heq, symmEdist_self, symmEdist_eq_zero_iff] at h

theorem isStrongTotallyGeodesicEmbedding_id (D : Digraph V) :
    (DigraphMorphism.id D).IsStrongTotallyGeodesicEmbedding := fun _ _ ↦ rfl

theorem IsStrongTotallyGeodesicEmbedding.comp {ψ : DigraphMorphism D' D''}
    {φ : DigraphMorphism D D'} (hψ : ψ.IsStrongTotallyGeodesicEmbedding)
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) :
    (ψ.comp φ).IsStrongTotallyGeodesicEmbedding := fun u v ↦ (hφ u v).trans (hψ (φ u) (φ v))

/-- A reflexive digraph morphism `φ` is a strong totally geodesic immersion of radius `n / 2` if it
preserves `symmEdist` on every pair of vertices with `symmEdist D u v ≤ n`. -/
def IsStrongTotallyGeodesicImmersion (φ : DigraphMorphism D D') (n : ℕ) : Prop :=
  ∀ u v : V, symmEdist D u v ≤ n → symmEdist D u v = symmEdist D' (φ u) (φ v)
lemma isStrongTotallyGeodesicImmersion_def (φ : DigraphMorphism D D') (n : ℕ) :
    φ.IsStrongTotallyGeodesicImmersion n =
      ∀ u v : V, symmEdist D u v ≤ n → symmEdist D u v = symmEdist D' (φ u) (φ v) := rfl
@[simp, grind =] theorem isStrongTotallyGeodesicImmersion_iff {φ : DigraphMorphism D D'} {n : ℕ} :
    φ.IsStrongTotallyGeodesicImmersion n ↔
      ∀ u v : V, symmEdist D u v ≤ n → symmEdist D u v = symmEdist D' (φ u) (φ v) := .rfl

theorem IsStrongTotallyGeodesicEmbedding.isStrongTotallyGeodesicImmersion {φ : DigraphMorphism D D'}
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) (n : ℕ) :
    φ.IsStrongTotallyGeodesicImmersion n := fun u v _ ↦ hφ u v

/-- Every reflexive digraph morphism is a strong totally geodesic immersion of radius `0`. -/
theorem isStrongTotallyGeodesicImmersion_zero (φ : DigraphMorphism D D') :
    φ.IsStrongTotallyGeodesicImmersion 0 := fun u v hle ↦ by
  rcases symmEdist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hle) with rfl; simp

/-- Decreasing the radius preserves being a strong totally geodesic immersion of digraphs. -/
theorem IsStrongTotallyGeodesicImmersion.of_le {φ : DigraphMorphism D D'} {m n : ℕ}
    (hmn : m ≤ n) (hφ : φ.IsStrongTotallyGeodesicImmersion n) :
    φ.IsStrongTotallyGeodesicImmersion m :=
  fun u v huv ↦ hφ u v (huv.trans (Nat.cast_le.mpr hmn))

/-- A strong totally geodesic immersion of radius `n / 2` is injective on any subset whose pairwise
symmetric distances are at most `n`. -/
theorem IsStrongTotallyGeodesicImmersion.injOn {φ : DigraphMorphism D D'} {n : ℕ} {S : Set V}
    (hφ : φ.IsStrongTotallyGeodesicImmersion n) (hS : ∀ u ∈ S, ∀ v ∈ S, symmEdist D u v ≤ n) :
    Set.InjOn φ S := fun u hu v hv heq ↦ by
  have h := hφ u v (hS u hu v hv); rwa [heq, symmEdist_self, symmEdist_eq_zero_iff] at h

/-- For `1 ≤ n` on a loopless digraph `D`, a strong totally geodesic immersion of radius `n / 2`
maps every directed arc of `D` to distinct vertices (and hence to a genuine directed arc of `D'`).
-/
theorem IsStrongTotallyGeodesicImmersion.ne_of_adj {φ : DigraphMorphism D D'} {n : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion n) (hn : 1 ≤ n) (hD : D.IsLoopless) {u v : V}
    (huv : D.Adj u v) : φ u ≠ φ v := by
  have hd1 : symmEdist D u v = 1 := (symmEdist_eq_one_iff_adj_or_adj hD).mpr (.inl huv)
  intro heq
  have h := hφ u v (by rw [hd1]; exact_mod_cast hn)
  rw [hd1, heq, symmEdist_self] at h
  exact one_ne_zero h

theorem IsStrongTotallyGeodesicImmersion.map_adj_of_one_le {φ : DigraphMorphism D D'} {n : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion n) (hn : 1 ≤ n) (hD : D.IsLoopless) {u v : V}
    (huv : D.Adj u v) : D'.Adj (φ u) (φ v) :=
  (φ.map_adj huv).resolve_right (hφ.ne_of_adj hn hD huv)

/-- A reflexive digraph morphism `φ` is a directed totally geodesic embedding if it preserves
directed extended distance `Digraph.edist` globally across all ordered pairs of vertices. -/
def IsDirectedTotallyGeodesicEmbedding (φ : DigraphMorphism D D') : Prop :=
  ∀ u v : V, D.edist u v = D'.edist (φ u) (φ v)
lemma isDirectedTotallyGeodesicEmbedding_def (φ : DigraphMorphism D D') :
    φ.IsDirectedTotallyGeodesicEmbedding =
      ∀ u v : V, D.edist u v = D'.edist (φ u) (φ v) := rfl
@[simp, grind =] theorem isDirectedTotallyGeodesicEmbedding_iff {φ : DigraphMorphism D D'} :
    φ.IsDirectedTotallyGeodesicEmbedding ↔
      ∀ u v : V, D.edist u v = D'.edist (φ u) (φ v) := .rfl

/-- Every directed totally geodesic embedding is a strong totally geodesic embedding. -/
theorem IsDirectedTotallyGeodesicEmbedding.isStrongTotallyGeodesicEmbedding
    {φ : DigraphMorphism D D'} (hφ : φ.IsDirectedTotallyGeodesicEmbedding) :
    φ.IsStrongTotallyGeodesicEmbedding := fun u v ↦ by
  rw [symmEdist_def, hφ u v, hφ v u, symmEdist_def]

/-- Every directed totally geodesic embedding is injective on vertices. -/
theorem IsDirectedTotallyGeodesicEmbedding.injective {φ : DigraphMorphism D D'}
    (hφ : φ.IsDirectedTotallyGeodesicEmbedding) : Injective φ :=
  hφ.isStrongTotallyGeodesicEmbedding.injective

/-- On a symmetric domain digraph `D`, directed and symmetric strong totally geodesic embeddings
coincide. -/
theorem isDirectedTotallyGeodesicEmbedding_iff_of_isSymmetric (hD : D.IsSymmetric)
    (φ : DigraphMorphism D D') :
    φ.IsDirectedTotallyGeodesicEmbedding ↔ φ.IsStrongTotallyGeodesicEmbedding := by
  refine ⟨IsDirectedTotallyGeodesicEmbedding.isStrongTotallyGeodesicEmbedding, fun hφ u v ↦
    le_antisymm ?_ (φ.edist_map_le u v)⟩
  rw [← symmEdist_eq_edist_of_isSymmetric hD u v, hφ u v]
  exact symmEdist_le_edist_left D' (φ u) (φ v)

/-- A reflexive digraph morphism `φ` is a directed geodesic immersion of radius `n / 2` if on every
pair with `symmEdist D u v ≤ n`, the `n`-truncated directed distance `min (edist · ·) n` is
preserved in both directions. -/
def IsDirectedGeodesicImmersion (φ : DigraphMorphism D D') (n : ℕ) : Prop :=
  ∀ u v : V, symmEdist D u v ≤ n → min (D'.edist (φ u) (φ v)) n = min (D.edist u v) n
lemma isDirectedGeodesicImmersion_def (φ : DigraphMorphism D D') (n : ℕ) :
    φ.IsDirectedGeodesicImmersion n =
      ∀ u v : V, symmEdist D u v ≤ n → min (D'.edist (φ u) (φ v)) n = min (D.edist u v) n := rfl
@[simp, grind =] theorem isDirectedGeodesicImmersion_iff {φ : DigraphMorphism D D'} {n : ℕ} :
    φ.IsDirectedGeodesicImmersion n ↔
      ∀ u v : V, symmEdist D u v ≤ n → min (D'.edist (φ u) (φ v)) n = min (D.edist u v) n := .rfl

theorem IsDirectedTotallyGeodesicEmbedding.isDirectedGeodesicImmersion {φ : DigraphMorphism D D'}
    (hφ : φ.IsDirectedTotallyGeodesicEmbedding) (n : ℕ) :
    φ.IsDirectedGeodesicImmersion n := fun u v _ ↦ by rw [hφ u v]

theorem IsDirectedGeodesicImmersion.of_le {φ : DigraphMorphism D D'} {m n : ℕ}
    (hmn : m ≤ n) (hφ : φ.IsDirectedGeodesicImmersion n) :
    φ.IsDirectedGeodesicImmersion m := by
  intro u v huv
  have hmn' : (m : ℕ∞) ≤ n := Nat.cast_le.mpr hmn
  have h1 : min (min (D'.edist (φ u) (φ v)) n) m = min (min (D.edist u v) n) m := by
    rw [hφ u v (huv.trans hmn')]
  simpa only [min_assoc, min_eq_right hmn'] using h1

private lemma min_min_min_right {α : Type*} [LinearOrder α] (a b c : α) :
    min (min a c) (min b c) = min (min a b) c := by
  rw [min_assoc, ← min_assoc c b c, min_comm c b, min_assoc b c c, min_self, ← min_assoc]

/-- Every directed geodesic immersion of radius `n / 2` is a strong totally geodesic immersion of
radius `n / 2`. -/
theorem IsDirectedGeodesicImmersion.isStrongTotallyGeodesicImmersion {φ : DigraphMorphism D D'}
    {n : ℕ} (hφ : φ.IsDirectedGeodesicImmersion n) :
    φ.IsStrongTotallyGeodesicImmersion n := by
  intro u v huv
  have hmin : min (min (D'.edist (φ u) (φ v)) n) (min (D'.edist (φ v) (φ u)) n) =
      min (min (D.edist u v) n) (min (D.edist v u) n) := by
    rw [hφ u v huv, hφ v u (by rwa [symmEdist_comm])]
  rw [min_min_min_right, min_min_min_right, ← symmEdist_def, ← symmEdist_def,
    min_eq_left ((φ.symmEdist_map_le u v).trans huv), min_eq_left huv] at hmin
  exact hmin.symm

/-- When the domain digraph `D` is symmetric, `IsDirectedGeodesicImmersion φ n` is equivalent to
`IsStrongTotallyGeodesicImmersion φ n`. -/
theorem isDirectedGeodesicImmersion_iff_of_isSymmetric (hD : D.IsSymmetric)
    (φ : DigraphMorphism D D') (n : ℕ) :
    φ.IsDirectedGeodesicImmersion n ↔ φ.IsStrongTotallyGeodesicImmersion n := by
  refine ⟨IsDirectedGeodesicImmersion.isStrongTotallyGeodesicImmersion, fun hφ u v huv ↦ ?_⟩
  have heq : D'.edist (φ u) (φ v) = D.edist u v := le_antisymm (φ.edist_map_le u v) <| by
    rw [← symmEdist_eq_edist_of_isSymmetric hD u v, hφ u v huv]
    exact symmEdist_le_edist_left D' (φ u) (φ v)
  rw [heq]

end DigraphMorphism

namespace GraphMorphism
variable {G : SimpleGraph V} {G' : SimpleGraph V'} {G'' : SimpleGraph V''}

/-- A reflexive graph morphism `ψ` is a strong totally geodesic embedding if it preserves
`SimpleGraph.edist` globally across all pairs of vertices. -/
def IsStrongTotallyGeodesicEmbedding (ψ : GraphMorphism G G') : Prop :=
  ∀ u v : V, G.edist u v = G'.edist (ψ u) (ψ v)
lemma isStrongTotallyGeodesicEmbedding_def (ψ : GraphMorphism G G') :
    ψ.IsStrongTotallyGeodesicEmbedding = ∀ u v : V, G.edist u v = G'.edist (ψ u) (ψ v) := rfl
@[simp, grind =] theorem isStrongTotallyGeodesicEmbedding_iff {ψ : GraphMorphism G G'} :
    ψ.IsStrongTotallyGeodesicEmbedding ↔ ∀ u v : V, G.edist u v = G'.edist (ψ u) (ψ v) := .rfl

/-- Every strong totally geodesic embedding of simple graphs is injective on vertices. -/
theorem IsStrongTotallyGeodesicEmbedding.injective {ψ : GraphMorphism G G'}
    (hψ : ψ.IsStrongTotallyGeodesicEmbedding) : Injective ψ := fun u v heq ↦ by
  have h := hψ u v; rwa [heq, SimpleGraph.edist_self, SimpleGraph.edist_eq_zero_iff] at h

theorem isStrongTotallyGeodesicEmbedding_id (G : SimpleGraph V) :
    (GraphMorphism.id G).IsStrongTotallyGeodesicEmbedding := fun _ _ ↦ rfl

theorem IsStrongTotallyGeodesicEmbedding.comp {χ : GraphMorphism G' G''} {ψ : GraphMorphism G G'}
    (hχ : χ.IsStrongTotallyGeodesicEmbedding) (hψ : ψ.IsStrongTotallyGeodesicEmbedding) :
    (χ.comp ψ).IsStrongTotallyGeodesicEmbedding := fun u v ↦ (hψ u v).trans (hχ (ψ u) (ψ v))

/-- A reflexive graph morphism `ψ` is a strong totally geodesic immersion of radius `n / 2` if it
preserves `SimpleGraph.edist` on every pair of vertices with `G.edist u v ≤ n`. -/
def IsStrongTotallyGeodesicImmersion (ψ : GraphMorphism G G') (n : ℕ) : Prop :=
  ∀ u v : V, G.edist u v ≤ n → G.edist u v = G'.edist (ψ u) (ψ v)
lemma isStrongTotallyGeodesicImmersion_def (ψ : GraphMorphism G G') (n : ℕ) :
    ψ.IsStrongTotallyGeodesicImmersion n =
      ∀ u v : V, G.edist u v ≤ n → G.edist u v = G'.edist (ψ u) (ψ v) := rfl
@[simp, grind =] theorem isStrongTotallyGeodesicImmersion_iff {ψ : GraphMorphism G G'} {n : ℕ} :
    ψ.IsStrongTotallyGeodesicImmersion n ↔
      ∀ u v : V, G.edist u v ≤ n → G.edist u v = G'.edist (ψ u) (ψ v) := .rfl

theorem IsStrongTotallyGeodesicEmbedding.isStrongTotallyGeodesicImmersion {ψ : GraphMorphism G G'}
    (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (n : ℕ) :
    ψ.IsStrongTotallyGeodesicImmersion n := fun u v _ ↦ hψ u v

/-- Every reflexive graph morphism is a strong totally geodesic immersion of radius `0`. -/
theorem isStrongTotallyGeodesicImmersion_zero (ψ : GraphMorphism G G') :
    ψ.IsStrongTotallyGeodesicImmersion 0 := fun u v hle ↦ by
  rcases SimpleGraph.edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hle) with rfl; simp

theorem IsStrongTotallyGeodesicImmersion.of_le {ψ : GraphMorphism G G'} {m n : ℕ}
    (hmn : m ≤ n) (hψ : ψ.IsStrongTotallyGeodesicImmersion n) :
    ψ.IsStrongTotallyGeodesicImmersion m :=
  fun u v huv ↦ hψ u v (huv.trans (Nat.cast_le.mpr hmn))

theorem IsStrongTotallyGeodesicImmersion.injOn {ψ : GraphMorphism G G'} {n : ℕ} {S : Set V}
    (hψ : ψ.IsStrongTotallyGeodesicImmersion n) (hS : ∀ u ∈ S, ∀ v ∈ S, G.edist u v ≤ n) :
    Set.InjOn ψ S := fun u hu v hv heq ↦ by
  have h := hψ u v (hS u hu v hv)
  rwa [heq, SimpleGraph.edist_self, SimpleGraph.edist_eq_zero_iff] at h

end GraphMorphism

/-- Every digraph automorphism induces a directed strong totally geodesic embedding. -/
theorem DigraphAut.isDirectedTotallyGeodesicEmbedding {D : Digraph V} (φ : DigraphAut D) :
    (DigraphMorphism.ofIso φ).IsDirectedTotallyGeodesicEmbedding := fun u v ↦ (φ.edist_eq u v).symm

/-- Every digraph automorphism induces a strong totally geodesic embedding with respect to
`symmEdist`. -/
theorem DigraphAut.isStrongTotallyGeodesicEmbedding {D : Digraph V} (φ : DigraphAut D) :
    (DigraphMorphism.ofIso φ).IsStrongTotallyGeodesicEmbedding :=
  (DigraphAut.isDirectedTotallyGeodesicEmbedding φ).isStrongTotallyGeodesicEmbedding

/-- Every graph automorphism induces a strong totally geodesic embedding with respect to
`SimpleGraph.edist`. -/
theorem graphAut_isStrongTotallyGeodesicEmbedding {G : SimpleGraph V} (ψ : G.Aut) :
    (GraphMorphism.ofIso ψ).IsStrongTotallyGeodesicEmbedding := fun u v ↦ (ψ.edist_eq u v).symm

/-- Extended half-diameter `r(\vec G) = \frac{1}{2} \sup_{u, v} d_{\vec G}(u, v)` of a digraph `D`
in `ENNReal`. -/
noncomputable def digraphHalfDiam (D : Digraph V) : ENNReal :=
  (⨆ u : V, ⨆ v : V, (symmEdist D u v : ENNReal)) / 2
lemma digraphHalfDiam_def (D : Digraph V) :
    digraphHalfDiam D = (⨆ u : V, ⨆ v : V, (symmEdist D u v : ENNReal)) / 2 := rfl

/-- Extended half-diameter `r(G) = \frac{1}{2} \sup_{u, v} d_G(u, v)` of a simple graph `G` in
`ENNReal`. -/
noncomputable def graphHalfDiam (G : SimpleGraph V) : ENNReal :=
  (⨆ u : V, ⨆ v : V, (G.edist u v : ENNReal)) / 2
lemma graphHalfDiam_def (G : SimpleGraph V) :
    graphHalfDiam G = (⨆ u : V, ⨆ v : V, (G.edist u v : ENNReal)) / 2 := rfl

/-- A strong totally geodesic immersion of digraphs whose radius `n / 2` is at least
`digraphHalfDiam D` is a global strong totally geodesic embedding. -/
theorem DigraphMorphism.isStrongTotallyGeodesicEmbedding_of_halfDiam_le
    {D : Digraph V} {D' : Digraph V'} {φ : DigraphMorphism D D'} {n : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion n) (hr : digraphHalfDiam D ≤ (n : ENNReal) / 2) :
    φ.IsStrongTotallyGeodesicEmbedding := by
  have hsup : (⨆ u : V, ⨆ v : V, (symmEdist D u v : ENNReal)) ≤ (n : ENNReal) := by
    have hmul : digraphHalfDiam D * 2 ≤ (n : ENNReal) / 2 * 2 := by gcongr
    rwa [digraphHalfDiam_def, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hmul
  exact fun u v ↦ hφ u v <| ENat.toENNReal_le_natCast.mp <|
    (le_iSup₂ (f := fun u v : V ↦ (symmEdist D u v : ENNReal)) u v).trans hsup

/-- A strong totally geodesic immersion of simple graphs whose radius `n / 2` is at least
`graphHalfDiam G` is a global strong totally geodesic embedding. -/
theorem GraphMorphism.isStrongTotallyGeodesicEmbedding_of_halfDiam_le
    {G : SimpleGraph V} {G' : SimpleGraph V'} {ψ : GraphMorphism G G'} {n : ℕ}
    (hψ : ψ.IsStrongTotallyGeodesicImmersion n) (hr : graphHalfDiam G ≤ (n : ENNReal) / 2) :
    ψ.IsStrongTotallyGeodesicEmbedding := by
  have hsup : (⨆ u : V, ⨆ v : V, (G.edist u v : ENNReal)) ≤ (n : ENNReal) := by
    have hmul : graphHalfDiam G * 2 ≤ (n : ENNReal) / 2 * 2 := by gcongr
    rwa [graphHalfDiam_def, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hmul
  exact fun u v ↦ hψ u v <| ENat.toENNReal_le_natCast.mp <|
    (le_iSup₂ (f := fun u v : V ↦ (G.edist u v : ENNReal)) u v).trans hsup

/-- A digraph `D` is path-connected in the GLMY sense if `symmEdist D u v` is finite for all
vertices `u, v : V`. -/
def IsDigraphPathConnected (D : Digraph V) : Prop := ∀ u v : V, symmEdist D u v ≠ ⊤
lemma isDigraphPathConnected_def (D : Digraph V) :
    IsDigraphPathConnected D = ∀ u v : V, symmEdist D u v ≠ ⊤ := rfl
@[simp, grind =] theorem isDigraphPathConnected_iff {D : Digraph V} :
    IsDigraphPathConnected D ↔ ∀ u v : V, symmEdist D u v ≠ ⊤ := .rfl

/-- `IsDigraphPathConnected D` holds if and only if every pair of vertices is joined in at least
one direction by an allowed elementary path on `D`. -/
theorem isDigraphPathConnected_iff_exists_allowedElemPath {D : Digraph V} :
    IsDigraphPathConnected D ↔
      ∀ u v : V, ∃ (n : ℕ) (γ : ElementaryPath V n), IsAllowedElemPath D γ ∧
        ((γ 0 = u ∧ γ (Fin.last n) = v) ∨ (γ 0 = v ∧ γ (Fin.last n) = u)) := by
  refine forall₂_congr fun u v ↦ ?_
  rw [symmEdist_eq_iInf_allowedElemPath]
  simp only [ne_eq, iInf_eq_top, ENat.natCast_ne_top, imp_false, not_forall, not_not]

/-- `IsDigraphPathConnected D` holds if and only if every pair of vertices is comparable under
directed reachability `Relation.ReflTransGen D.Adj`. -/
theorem isDigraphPathConnected_iff_reflTransGen {D : Digraph V} :
    IsDigraphPathConnected D ↔ ∀ u v : V, ReflTransGen D.Adj u v ∨ ReflTransGen D.Adj v u := by
  refine forall₂_congr fun u v ↦ ?_
  rw [symmEdist_def, ne_eq, min_eq_top, not_and_or, ← ne_eq, ← ne_eq,
    Digraph.edist_ne_top_iff_reflTransGen, Digraph.edist_ne_top_iff_reflTransGen]

/-- Every strongly connected digraph is path-connected in the GLMY sense. -/
theorem isDigraphPathConnected_of_isStronglyConnected {D : Digraph V}
    (hD : D.IsStronglyConnected) : IsDigraphPathConnected D :=
  isDigraphPathConnected_iff_reflTransGen.mpr fun u v ↦ .inl (hD u v)

/-- Digraph path-connectedness implies preconnectedness of the inclusive underlying simple graph.
-/
theorem IsDigraphPathConnected.preconnected_toSimpleGraphInclusive {D : Digraph V}
    (hD : IsDigraphPathConnected D) : D.toSimpleGraphInclusive.Preconnected := fun u v ↦
  SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (hD u v) (edist_toSimpleGraphInclusive_le_symmEdist D u v))

/-- A simple graph `G` is preconnected if and only if `G.edist u v ≠ ⊤` for all `u, v`. -/
theorem graph_preconnected_iff_edist_ne_top {G : SimpleGraph V} :
    G.Preconnected ↔ ∀ u v : V, G.edist u v ≠ ⊤ := by
  simp only [SimpleGraph.Preconnected, SimpleGraph.edist_ne_top_iff_reachable]

/-- Explicit 3-vertex out-fork `0 ← 1 → 2` on `Fin 3` witnessing that preconnectedness of the
inclusive underlying simple graph does not imply `IsDigraphPathConnected`. -/
def outForkFinThree : Digraph (Fin 3) where Adj u v := u = 1 ∧ (v = 0 ∨ v = 2)
lemma outForkFinThree_def :
    outForkFinThree = ⟨fun u v : Fin 3 ↦ u = 1 ∧ (v = 0 ∨ v = 2)⟩ := rfl
@[simp] theorem outForkFinThree_adj (u v : Fin 3) :
    outForkFinThree.Adj u v ↔ u = 1 ∧ (v = 0 ∨ v = 2) := .rfl

/-- `outForkFinThree` (`0 ← 1 → 2`) is loopless and its inclusive underlying simple graph is
preconnected, yet `outForkFinThree` is not digraph-path-connected (`symmEdist 0 2 = ⊤`). -/
theorem outForkFinThree_preconnected_and_not_pathConnected :
    outForkFinThree.IsLoopless ∧
      outForkFinThree.toSimpleGraphInclusive.Preconnected ∧
      symmEdist outForkFinThree 0 2 = ⊤ ∧
      ¬ IsDigraphPathConnected outForkFinThree := by
  have hloop : outForkFinThree.IsLoopless := by intro v; fin_cases v <;> simp
  have hreach1 : ∀ v : Fin 3, outForkFinThree.toSimpleGraphInclusive.Reachable 1 v := by
    intro v; fin_cases v
    · exact SimpleGraph.Adj.reachable ⟨by decide, .inl ⟨rfl, .inl rfl⟩⟩
    · exact .refl _
    · exact SimpleGraph.Adj.reachable ⟨by decide, .inl ⟨rfl, .inr rfl⟩⟩
  have hsink : ∀ {a b : Fin 3}, a ≠ 1 → ReflTransGen outForkFinThree.Adj a b → b = a := by
    intro a b ha hab; induction hab with
    | refl => rfl
    | @tail x y _ hxy ih => subst ih; exact (ha hxy.1).elim
  have h02 : outForkFinThree.edist 0 2 = ⊤ := Digraph.edist_eq_top_iff_not_reflTransGen.mpr
    fun h ↦ absurd (hsink (by decide) h) (by decide)
  have h20 : outForkFinThree.edist 2 0 = ⊤ := Digraph.edist_eq_top_iff_not_reflTransGen.mpr
    fun h ↦ absurd (hsink (by decide) h) (by decide)
  have hsymm : symmEdist outForkFinThree 0 2 = ⊤ := by simp [symmEdist_def, h02, h20]
  exact ⟨hloop, fun u v ↦ (hreach1 u).symm.trans (hreach1 v), hsymm, fun hc ↦ hc 0 2 hsymm⟩

/-- On a path-connected digraph `D`, a reflexive morphism that is a strong totally geodesic
immersion of radius `n / 2` for every `n : ℕ` is a strong totally geodesic embedding. -/
theorem DigraphMorphism.isStrongTotallyGeodesicEmbedding_of_forall_immersion
    {D : Digraph V} {D' : Digraph V'} (hD : IsDigraphPathConnected D)
    {φ : DigraphMorphism D D'} (hφ : ∀ n : ℕ, φ.IsStrongTotallyGeodesicImmersion n) :
    φ.IsStrongTotallyGeodesicEmbedding := fun u v ↦
  let ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hD u v); hφ n u v hn.symm.le

/-- On a preconnected simple graph `G`, a reflexive graph morphism that is a strong totally
geodesic immersion of radius `n / 2` for every `n : ℕ` is a strong totally geodesic embedding. -/
theorem GraphMorphism.isStrongTotallyGeodesicEmbedding_of_forall_immersion
    {G : SimpleGraph V} {G' : SimpleGraph V'} (hG : G.Preconnected)
    {ψ : GraphMorphism G G'} (hψ : ∀ n : ℕ, ψ.IsStrongTotallyGeodesicImmersion n) :
    ψ.IsStrongTotallyGeodesicEmbedding := fun u v ↦
  let ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (SimpleGraph.edist_ne_top_iff_reachable.mpr (hG u v))
  hψ n u v hn.symm.le

end GeodesicImmersionsAndConnectedness

/-! ### 5. Canonical `k`-Fold Product Extended Distances on Vertex Tuples -/

section ProductTupleDistances
variable {V : Type*} {k : ℕ}

/-- Canonical `k`-fold product extended distance `(d_{\vec G})^k` on `Fin k → V`, defined as the
supremum of coordinatewise symmetric distances `symmEdist D (u i) (v i)`. -/
noncomputable def digraphTupleEdist (D : Digraph V) (u v : Fin k → V) : ℕ∞ :=
  ⨆ i : Fin k, symmEdist D (u i) (v i)
lemma digraphTupleEdist_def (D : Digraph V) (u v : Fin k → V) :
    digraphTupleEdist D u v = ⨆ i : Fin k, symmEdist D (u i) (v i) := rfl

@[simp] theorem digraphTupleEdist_self (D : Digraph V) (u : Fin k → V) :
    digraphTupleEdist D u u = 0 := by simp [digraphTupleEdist_def]

theorem digraphTupleEdist_comm (D : Digraph V) (u v : Fin k → V) :
    digraphTupleEdist D u v = digraphTupleEdist D v u := by
  simp only [digraphTupleEdist_def, symmEdist_comm]

@[simp] theorem digraphTupleEdist_eq_zero_iff {D : Digraph V} {u v : Fin k → V} :
    digraphTupleEdist D u v = 0 ↔ u = v := by
  rw [digraphTupleEdist_def, ← nonpos_iff_eq_zero, iSup_le_iff]
  simp [nonpos_iff_eq_zero, funext_iff]

@[simp] theorem digraphTupleEdist_comp_equiv (D : Digraph V) {l : ℕ} (e : Fin l ≃ Fin k)
    (u v : Fin k → V) :
    digraphTupleEdist D (u ∘ e) (v ∘ e) = digraphTupleEdist D u v :=
  e.iSup_comp (g := fun i ↦ symmEdist D (u i) (v i))

@[simp] theorem digraphTupleEdist_comp_rev (D : Digraph V) (u v : Fin k → V) :
    digraphTupleEdist D (u ∘ Fin.rev) (v ∘ Fin.rev) = digraphTupleEdist D u v :=
  digraphTupleEdist_comp_equiv D Fin.revPerm u v

/-- Canonical `k`-fold product extended distance `(d_G)^k` on `Fin k → V` for a simple graph `G`,
defined as the supremum of coordinatewise extended distances `G.edist (u i) (v i)`. -/
noncomputable def graphTupleEdist (G : SimpleGraph V) (u v : Fin k → V) : ℕ∞ :=
  ⨆ i : Fin k, G.edist (u i) (v i)
lemma graphTupleEdist_def (G : SimpleGraph V) (u v : Fin k → V) :
    graphTupleEdist G u v = ⨆ i : Fin k, G.edist (u i) (v i) := rfl

@[simp] theorem graphTupleEdist_toDigraph (G : SimpleGraph V) (u v : Fin k → V) :
    digraphTupleEdist G.toDigraph u v = graphTupleEdist G u v := by
  simp [digraphTupleEdist_def, graphTupleEdist_def]

@[simp] theorem graphTupleEdist_self (G : SimpleGraph V) (u : Fin k → V) :
    graphTupleEdist G u u = 0 := by simp [graphTupleEdist_def]

theorem graphTupleEdist_comm (G : SimpleGraph V) (u v : Fin k → V) :
    graphTupleEdist G u v = graphTupleEdist G v u := by
  simp only [graphTupleEdist_def, SimpleGraph.edist_comm]

theorem graphTupleEdist_triangle (G : SimpleGraph V) (u v w : Fin k → V) :
    graphTupleEdist G u w ≤ graphTupleEdist G u v + graphTupleEdist G v w := by
  rw [graphTupleEdist_def]
  refine iSup_le fun i ↦ ?_
  have htr : G.edist (u i) (w i) ≤ G.edist (u i) (v i) + G.edist (v i) (w i) :=
    SimpleGraph.edist_triangle
  exact htr.trans (add_le_add (le_iSup (fun j : Fin k ↦ G.edist (u j) (v j)) i)
    (le_iSup (fun j : Fin k ↦ G.edist (v j) (w j)) i))

@[simp] theorem graphTupleEdist_eq_zero_iff {G : SimpleGraph V} {u v : Fin k → V} :
    graphTupleEdist G u v = 0 ↔ u = v := by
  rw [← graphTupleEdist_toDigraph, digraphTupleEdist_eq_zero_iff]

@[simp] theorem graphTupleEdist_comp_equiv (G : SimpleGraph V) {l : ℕ} (e : Fin l ≃ Fin k)
    (u v : Fin k → V) :
    graphTupleEdist G (u ∘ e) (v ∘ e) = graphTupleEdist G u v :=
  e.iSup_comp (g := fun i ↦ G.edist (u i) (v i))

@[simp] theorem graphTupleEdist_comp_rev (G : SimpleGraph V) (u v : Fin k → V) :
    graphTupleEdist G (u ∘ Fin.rev) (v ∘ Fin.rev) = graphTupleEdist G u v :=
  graphTupleEdist_comp_equiv G Fin.revPerm u v

/-- Underlying simple-graph `k`-tuple distance is bounded above by `digraphTupleEdist`. -/
theorem graphTupleEdist_toSimpleGraphInclusive_le (D : Digraph V) (u v : Fin k → V) :
    graphTupleEdist D.toSimpleGraphInclusive u v ≤ digraphTupleEdist D u v :=
  iSup_mono fun i ↦ edist_toSimpleGraphInclusive_le_symmEdist D (u i) (v i)

end ProductTupleDistances

end Papers.arxiv_2504_15126
