module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter van Melkebeek, "From Dynamic
   Programs to Greedy Algorithms", arXiv:2508.00776, https://arxiv.org/abs/2508.00776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Shortest Paths, Distances, Simple Paths, and Bellman Equations

This file formalizes the definitions, simple-path/prefix-optimality properties, and Bellman
equations from Section 4 (and Section 4.1, `sec:sssp:dp`) of Dieter van Melkebeek, *From
Dynamic Programs to Greedy Algorithms* (`arXiv:2508.00776`,
`main.tex`, lines 420–456):

- Directed walks on canonical `Mathlib.Combinatorics.Digraph` via `Quiver.Path`, edge-summed
  walk length $\ell(P) = \sum_{e \in P} \ell(e)$ (`Quiver.Path.addWeight`), and simple walks
  (`(walkVertices p).Nodup`).
- **Definition 1** (`distance`, `main.tex:424-432`): extended-real distance `dist G ℓ s t : EReal`
  together with the exact 3-case characterization on finite digraphs (`dist_eq_top_iff`,
  `dist_eq_bot_iff`, `dist_eq_coe_iff`): $+\infty$ if unreachable, $-\infty$ if reachable with
  no shortest walk (equivalently, a negative-weight cycle is reachable along some walk from
  $s$ to $t$), and $\min\{\ell(P) : P : s \rightsquigarrow t\}$ otherwise.
- Existence of simple shortest paths via cycle cutting (`exists_simple_shortestWalk`,
  `main.tex:444`) and the prefix principle of optimality (`isShortestWalk_prefix`,
  `main.tex:444`).
- **Bellman equations** `\eqref{eq:sssp:bellman:d}` (`dist_bellman`, `main.tex:451-454`):
  for every $t \neq s$, $d(s, t) = \inf\{d(s, v) + \ell(v, t) : (v, t) \in E\}$, with minimum
  attained whenever $t$ is reachable from $s$ (`dist_bellman_attained`).

Section 4.2 (recursive Bellman expansion and derivation/correctness of Dijkstra's algorithm
with predecessor shortest-path tree) is formalized in `Dijkstra.lean`.
-/

public section

namespace Papers.arxiv_2508_00776

universe u

/-! ### Digraph walks via `Quiver.Path`, walk lengths, and simple walks -/

/-- Vertex wrapper viewing a `Digraph V` as a `Quiver` whose arrows are `PLift (G.Adj u v)`. -/
@[expose] def DigraphVertex {V : Type u} (_G : Digraph V) : Type u := V

instance instQuiverDigraphVertex {V : Type u} (G : Digraph V) :
    Quiver (DigraphVertex G) where
  Hom u v := PLift (G.Adj u v)

/-- Directed walks in `G : Digraph V` from `u` to `v` (`main.tex:431`). -/
abbrev DigraphWalk {V : Type u} (G : Digraph V) (u v : V) : Type u :=
  Quiver.Path (V := DigraphVertex G) u v

/-- The empty walk from `u` to `u`. -/
def DigraphWalk.nil {V : Type u} {G : Digraph V} (u : V) : DigraphWalk G u u :=
  Quiver.Path.nil

/-- Extend a walk `p : u ⇝ v` by a single edge `h : G.Adj v w`. -/
def DigraphWalk.snoc {V : Type u} {G : Digraph V} {u v w : V}
    (p : DigraphWalk G u v) (h : G.Adj v w) : DigraphWalk G u w :=
  Quiver.Path.cons (V := DigraphVertex G) p ⟨h⟩

/-- A single-edge walk `u ⟶ v`. -/
def DigraphWalk.single {V : Type u} {G : Digraph V} {u v : V} (h : G.Adj u v) :
    DigraphWalk G u v :=
  (DigraphWalk.nil u).snoc h

/-- Concatenate walks `p : u ⇝ v` and `q : v ⇝ w`. -/
def DigraphWalk.comp {V : Type u} {G : Digraph V} {u v w : V}
    (p : DigraphWalk G u v) (q : DigraphWalk G v w) : DigraphWalk G u w :=
  Quiver.Path.comp (V := DigraphVertex G) p q

/-- Number of edges in a walk `p : u ⇝ v`. -/
def DigraphWalk.edgeCount {V : Type u} {G : Digraph V} {u v : V}
    (p : DigraphWalk G u v) : ℕ :=
  Quiver.Path.length (V := DigraphVertex G) p

/-- Induction principle for `DigraphWalk` keeping vertices typed in `V`. -/
theorem DigraphWalk.induction {V : Type u} {G : Digraph V} {u : V}
    {motive : ∀ v : V, DigraphWalk G u v → Prop}
    (nil : motive u (DigraphWalk.nil u))
    (snoc : ∀ {v w : V} (p : DigraphWalk G u v) (h : G.Adj v w),
      motive v p → motive w (p.snoc h))
    {v : V} (p : DigraphWalk G u v) : motive v p := by
  induction p with
  | nil => exact nil
  | cons p e ih => exact snoc p e.down ih

/-- Case analysis on a `DigraphWalk G u v`: either `u = v` and `p = nil`, or `p = p'.snoc h`. -/
theorem DigraphWalk.eq_nil_or_snoc {V : Type u} {G : Digraph V} {u v : V}
    (p : DigraphWalk G u v) :
    (∃ h : u = v, p = h.rec (motive := fun x _ ↦ DigraphWalk G u x) (DigraphWalk.nil u)) ∨
      ∃ (w : V) (p' : DigraphWalk G u w) (h : G.Adj w v), p = p'.snoc h := by
  induction p using DigraphWalk.induction with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | snoc p h _ => exact Or.inr ⟨_, p, h, rfl⟩

/-- The list of vertices visited by a walk `p : u ⇝ v`, in order (`main.tex:444`). -/
def walkVertices {V : Type u} {G : Digraph V} {u v : V} (p : DigraphWalk G u v) : List V :=
  Quiver.Path.vertices (V := DigraphVertex G) p

/-- A walk is *simple* if it has no repeated vertices (`main.tex:444`). -/
def IsSimpleWalk {V : Type u} {G : Digraph V} {u v : V} (p : DigraphWalk G u v) : Prop :=
  (walkVertices p).Nodup

/-- Length $\ell(P) = \sum_{e \in P} \ell(e)$ of a walk `P` (`main.tex:431`). -/
def walkLength {V : Type u} {G : Digraph V} (ℓ : V → V → ℝ) {u v : V}
    (p : DigraphWalk G u v) : ℝ :=
  Quiver.Path.addWeight (V := DigraphVertex G) (fun {a b} _ ↦ ℓ a b) p

@[simp]
theorem DigraphWalk.edgeCount_nil {V : Type u} {G : Digraph V} (u : V) :
    (DigraphWalk.nil (G := G) u).edgeCount = 0 := by
  unfold DigraphWalk.edgeCount DigraphWalk.nil; rfl

@[simp]
theorem DigraphWalk.edgeCount_snoc {V : Type u} {G : Digraph V} {u v w : V}
    (p : DigraphWalk G u v) (h : G.Adj v w) :
    (p.snoc h).edgeCount = p.edgeCount + 1 := by
  unfold DigraphWalk.edgeCount DigraphWalk.snoc; rfl

@[simp]
theorem DigraphWalk.edgeCount_single {V : Type u} {G : Digraph V} {u v : V} (h : G.Adj u v) :
    (DigraphWalk.single h).edgeCount = 1 := by
  unfold DigraphWalk.single
  rw [DigraphWalk.edgeCount_snoc, DigraphWalk.edgeCount_nil]

@[simp]
theorem DigraphWalk.edgeCount_comp {V : Type u} {G : Digraph V} {u v w : V}
    (p : DigraphWalk G u v) (q : DigraphWalk G v w) :
    (p.comp q).edgeCount = p.edgeCount + q.edgeCount := by
  unfold DigraphWalk.edgeCount DigraphWalk.comp
  exact Quiver.Path.length_comp p q

@[simp]
theorem DigraphWalk.comp_nil {V : Type u} {G : Digraph V} {u v : V}
    (p : DigraphWalk G u v) : p.comp (DigraphWalk.nil v) = p := by
  unfold DigraphWalk.comp DigraphWalk.nil
  exact Quiver.Path.comp_nil p

@[simp]
theorem DigraphWalk.nil_comp {V : Type u} {G : Digraph V} {u v : V}
    (p : DigraphWalk G u v) : (DigraphWalk.nil u).comp p = p := by
  unfold DigraphWalk.comp DigraphWalk.nil
  exact Quiver.Path.nil_comp p

theorem DigraphWalk.comp_snoc {V : Type u} {G : Digraph V} {u v w x : V}
    (p : DigraphWalk G u v) (q : DigraphWalk G v w) (h : G.Adj w x) :
    p.comp (q.snoc h) = (p.comp q).snoc h := by
  unfold DigraphWalk.comp DigraphWalk.snoc
  rfl

theorem DigraphWalk.comp_assoc {V : Type u} {G : Digraph V} {a b c d : V}
    (p : DigraphWalk G a b) (q : DigraphWalk G b c) (r : DigraphWalk G c d) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  unfold DigraphWalk.comp
  exact Quiver.Path.comp_assoc p q r

@[simp]
theorem walkVertices_nil {V : Type u} {G : Digraph V} (u : V) :
    walkVertices (DigraphWalk.nil (G := G) u) = [u] := by
  unfold walkVertices DigraphWalk.nil; rfl

@[simp]
theorem walkVertices_snoc {V : Type u} {G : Digraph V} {u v w : V}
    (p : DigraphWalk G u v) (h : G.Adj v w) :
    walkVertices (p.snoc h) = (walkVertices p).concat w := by
  unfold walkVertices DigraphWalk.snoc
  exact Quiver.Path.vertices_cons (V := DigraphVertex G) p ⟨h⟩

@[simp]
theorem walkVertices_single {V : Type u} {G : Digraph V} {u v : V} (h : G.Adj u v) :
    walkVertices (DigraphWalk.single h) = [u, v] := by
  unfold DigraphWalk.single
  rw [walkVertices_snoc, walkVertices_nil]
  rfl

theorem walkVertices_comp {V : Type u} {G : Digraph V} {u v w : V}
    (p : DigraphWalk G u v) (q : DigraphWalk G v w) :
    walkVertices (p.comp q) = (walkVertices p).dropLast ++ walkVertices q := by
  unfold walkVertices DigraphWalk.comp
  exact Quiver.Path.vertices_comp p q

theorem walkVertices_length {V : Type u} {G : Digraph V} {u v : V}
    (p : DigraphWalk G u v) : (walkVertices p).length = p.edgeCount + 1 := by
  unfold walkVertices DigraphWalk.edgeCount
  exact Quiver.Path.vertices_length p

theorem start_mem_walkVertices {V : Type u} {G : Digraph V} {u v : V}
    (p : DigraphWalk G u v) : u ∈ walkVertices p :=
  Quiver.Path.start_mem_vertices p

theorem end_mem_walkVertices {V : Type u} {G : Digraph V} {u v : V}
    (p : DigraphWalk G u v) : v ∈ walkVertices p :=
  Quiver.Path.end_mem_vertices p

theorem exists_eq_comp_of_mem_walkVertices {V : Type u} {G : Digraph V} {u v x : V}
    (p : DigraphWalk G u v) (hx : x ∈ walkVertices p) :
    ∃ (p₁ : DigraphWalk G u x) (p₂ : DigraphWalk G x v), p = p₁.comp p₂ :=
  Quiver.Path.exists_eq_comp_of_mem_vertices (V := DigraphVertex G) p hx

@[simp]
theorem walkLength_nil {V : Type u} {G : Digraph V} (ℓ : V → V → ℝ) (u : V) :
    walkLength ℓ (DigraphWalk.nil (G := G) u) = 0 := by
  unfold walkLength DigraphWalk.nil
  exact Quiver.Path.addWeight_nil (V := DigraphVertex G) (R := ℝ) (fun {a b} _ ↦ ℓ a b) u

@[simp]
theorem walkLength_snoc {V : Type u} {G : Digraph V} (ℓ : V → V → ℝ) {u v w : V}
    (p : DigraphWalk G u v) (h : G.Adj v w) :
    walkLength ℓ (p.snoc h) = walkLength ℓ p + ℓ v w := by
  unfold walkLength DigraphWalk.snoc
  exact Quiver.Path.addWeight_cons (V := DigraphVertex G) (R := ℝ) (fun {a b} _ ↦ ℓ a b) p ⟨h⟩

@[simp]
theorem walkLength_single {V : Type u} {G : Digraph V} (ℓ : V → V → ℝ) {u v : V}
    (h : G.Adj u v) : walkLength ℓ (DigraphWalk.single h) = ℓ u v := by
  unfold DigraphWalk.single
  rw [walkLength_snoc, walkLength_nil, zero_add]

@[simp]
theorem walkLength_comp {V : Type u} {G : Digraph V} (ℓ : V → V → ℝ) {u v w : V}
    (p : DigraphWalk G u v) (q : DigraphWalk G v w) :
    walkLength ℓ (p.comp q) = walkLength ℓ p + walkLength ℓ q := by
  unfold walkLength DigraphWalk.comp
  exact Quiver.Path.addWeight_comp (V := DigraphVertex G) (R := ℝ) (fun {a b} _ ↦ ℓ a b) p q

theorem walkLength_nonneg {V : Type u} {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) {u v : V} (p : DigraphWalk G u v) :
    0 ≤ walkLength ℓ p := by
  induction p using DigraphWalk.induction with
  | nil => simp
  | snoc p h ih =>
    rw [walkLength_snoc]
    linarith [hℓ h]

theorem isSimpleWalk_nil {V : Type u} {G : Digraph V} (u : V) :
    IsSimpleWalk (DigraphWalk.nil (G := G) u) := by
  unfold IsSimpleWalk
  rw [walkVertices_nil]
  exact List.nodup_singleton u

theorem isSimpleWalk_snoc {V : Type u} {G : Digraph V} {u v w : V}
    {p : DigraphWalk G u v} {h : G.Adj v w}
    (hp : IsSimpleWalk p) (hw : w ∉ walkVertices p) :
    IsSimpleWalk (p.snoc h) := by
  unfold IsSimpleWalk at hp ⊢
  rw [walkVertices_snoc, List.concat_eq_append, List.nodup_append]
  refine ⟨hp, List.nodup_singleton w, fun x hx y hy hxy ↦ ?_⟩
  rw [List.mem_singleton.mp hy] at hxy
  exact hw (hxy ▸ hx)

theorem isSimpleWalk_of_comp_right {V : Type u} {G : Digraph V} {u v w : V}
    {p : DigraphWalk G u v} {q : DigraphWalk G v w}
    (hpq : IsSimpleWalk (p.comp q)) : IsSimpleWalk q := by
  unfold IsSimpleWalk at hpq ⊢
  rw [walkVertices_comp] at hpq
  exact (List.nodup_append.mp hpq).2.1

theorem walk_edgeCount_lt_card_of_simple {V : Type u} [Fintype V] {G : Digraph V}
    {u v : V} {p : DigraphWalk G u v} (hp : IsSimpleWalk p) :
    p.edgeCount < Fintype.card V := by
  classical
  have hsub : (walkVertices p).toFinset.card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have hlen : (walkVertices p).length = (walkVertices p).toFinset.card :=
    (List.toFinset_card_of_nodup hp).symm
  rw [walkVertices_length] at hlen
  omega

/-- Pigeonhole on walks inside a finite subset `S ⊆ V`: any walk whose vertices lie in `S`
and whose edge count is at least `S.card` is not simple (contains a repeated vertex). -/
theorem not_isSimpleWalk_of_subset_of_card_le {V : Type u} {G : Digraph V}
    {S : Finset V} {u v : V} {p : DigraphWalk G u v}
    (hsub : ∀ x ∈ walkVertices p, x ∈ S) (hlen : S.card ≤ p.edgeCount) :
    ¬ IsSimpleWalk p := by
  classical
  intro hp
  have hcard : (walkVertices p).toFinset ⊆ S := by
    intro x hx
    exact hsub x (List.mem_toFinset.mp hx)
  have hle : (walkVertices p).toFinset.card ≤ S.card := Finset.card_le_card hcard
  have heq : (walkVertices p).length = (walkVertices p).toFinset.card :=
    (List.toFinset_card_of_nodup hp).symm
  rw [walkVertices_length] at heq
  omega

/-- A walk `p : s ⇝ t` is a *shortest walk* if its length is at most that of every other
walk from `s` to `t` (`main.tex:428, 444`). -/
def IsShortestWalk {V : Type u} (G : Digraph V) (ℓ : V → V → ℝ) {s t : V}
    (p : DigraphWalk G s t) : Prop :=
  ∀ q : DigraphWalk G s t, walkLength ℓ p ≤ walkLength ℓ q

/-- **Definition 1** (`distance`, `main.tex:424-432`): the distance `d(s, t) ∈ EReal` from `s`
to `t` in a weighted digraph `(G, ℓ)`. On finite digraphs, this equals the 3-case definition
`+∞` / `-∞` / `min {ℓ(P)}` (`dist_eq_top_iff`, `dist_eq_bot_iff`, `dist_eq_coe_iff`). -/
noncomputable def dist {V : Type u} (G : Digraph V) (ℓ : V → V → ℝ) (s t : V) : EReal :=
  sInf (Set.range fun p : DigraphWalk G s t ↦ (walkLength ℓ p : EReal))

theorem dist_le_walkLength {V : Type u} (G : Digraph V) (ℓ : V → V → ℝ)
    {s t : V} (p : DigraphWalk G s t) :
    dist G ℓ s t ≤ (walkLength ℓ p : EReal) :=
  sInf_le ⟨p, rfl⟩

/-- Any walk whose length achieves `dist G ℓ s t` is a shortest walk. -/
theorem isShortestWalk_of_eq_dist {V : Type u} {G : Digraph V} {ℓ : V → V → ℝ}
    {s t : V} {p : DigraphWalk G s t}
    (h : (walkLength ℓ p : EReal) = dist G ℓ s t) :
    IsShortestWalk G ℓ p := fun q ↦ by
  rw [← EReal.coe_le_coe_iff, h]
  exact dist_le_walkLength G ℓ q

theorem le_dist_iff {V : Type u} {G : Digraph V} {ℓ : V → V → ℝ} {s t : V} {x : EReal} :
    x ≤ dist G ℓ s t ↔ ∀ p : DigraphWalk G s t, x ≤ (walkLength ℓ p : EReal) := by
  unfold dist
  rw [le_sInf_iff]
  constructor
  · intro h p; exact h _ ⟨p, rfl⟩
  · rintro h _ ⟨p, rfl⟩; exact h p

/-- Case 1 of Definition 1 (`main.tex:426`): `d(s, t) = +∞` iff there is no walk `s ⇝ t`. -/
theorem dist_eq_top_iff {V : Type u} {G : Digraph V} {ℓ : V → V → ℝ} {s t : V} :
    dist G ℓ s t = ⊤ ↔ IsEmpty (DigraphWalk G s t) := by
  constructor
  · intro h
    refine ⟨fun p ↦ ?_⟩
    have hle := dist_le_walkLength G ℓ p
    rw [h] at hle
    exact EReal.coe_ne_top (walkLength ℓ p) (top_unique hle)
  · intro h
    unfold dist
    have hemp : Set.range (fun p : DigraphWalk G s t ↦ (walkLength ℓ p : EReal)) = ∅ := by
      ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro p; exact h.elim p
    rw [hemp, sInf_empty]

theorem dist_ne_top_iff {V : Type u} {G : Digraph V} {ℓ : V → V → ℝ} {s t : V} :
    dist G ℓ s t ≠ ⊤ ↔ Nonempty (DigraphWalk G s t) := by
  rw [ne_eq, dist_eq_top_iff, not_isEmpty_iff]

/-- Triangle inequality for edges: for any edge `(v, t) ∈ E`,
`d(s, t) ≤ d(s, v) + ℓ(v, t)`. -/
theorem dist_le_dist_add_edge {V : Type u} (G : Digraph V) (ℓ : V → V → ℝ)
    {s v t : V} (h : G.Adj v t) :
    dist G ℓ s t ≤ dist G ℓ s v + (ℓ v t : EReal) := by
  by_cases hbot : dist G ℓ s v = ⊥
  · rw [hbot, EReal.bot_add]
    apply le_of_forall_gt_imp_ge_of_dense
    intro x hx
    induction x using EReal.rec with
    | bot => exact absurd hx (lt_irrefl _)
    | top => exact le_top
    | coe r =>
      have hnot : ¬ ((r - ℓ v t : ℝ) : EReal) ≤ dist G ℓ s v := by
        rw [hbot]; exact not_le_of_gt (EReal.bot_lt_coe _)
      rw [le_dist_iff] at hnot
      push Not at hnot
      obtain ⟨p, hp⟩ := hnot
      have hp' : walkLength ℓ p < r - ℓ v t := EReal.coe_lt_coe_iff.mp hp
      refine le_trans (dist_le_walkLength G ℓ (p.snoc h)) ?_
      rw [walkLength_snoc, EReal.coe_le_coe_iff]
      linarith
  · by_cases htop : dist G ℓ s v = ⊤
    · rw [htop, EReal.top_add_coe]; exact le_top
    · set d := (dist G ℓ s v).toReal
      have hd : dist G ℓ s v = (d : EReal) := (EReal.coe_toReal htop hbot).symm
      rw [hd, ← EReal.coe_add]
      apply le_of_forall_gt_imp_ge_of_dense
      intro x hx
      induction x using EReal.rec with
      | bot => exact absurd hx (not_lt_of_ge bot_le)
      | top => exact le_top
      | coe r =>
        have hr : d + ℓ v t < r := EReal.coe_lt_coe_iff.mp hx
        have hnot : ¬ ((r - ℓ v t : ℝ) : EReal) ≤ dist G ℓ s v := by
          rw [hd, EReal.coe_le_coe_iff]; linarith
        rw [le_dist_iff] at hnot
        push Not at hnot
        obtain ⟨p, hp⟩ := hnot
        have hp' : walkLength ℓ p < r - ℓ v t := EReal.coe_lt_coe_iff.mp hp
        refine le_trans (dist_le_walkLength G ℓ (p.snoc h)) ?_
        rw [walkLength_snoc, EReal.coe_le_coe_iff]
        linarith

/-- Triangle inequality along any walk `q : u ⇝ t`:
`d(s, t) ≤ d(s, u) + ℓ(q)`. -/
theorem dist_le_dist_add_walk {V : Type u} (G : Digraph V) (ℓ : V → V → ℝ)
    {s u t : V} (q : DigraphWalk G u t) :
    dist G ℓ s t ≤ dist G ℓ s u + (walkLength ℓ q : EReal) := by
  induction q using DigraphWalk.induction with
  | nil => simp
  | snoc q h ih =>
    rw [walkLength_snoc, EReal.coe_add, ← add_assoc]
    exact le_trans (dist_le_dist_add_edge G ℓ h) (add_le_add ih (le_refl _))

/-! ### Cycle cutting, negative cycles, and 3-case finite-graph characterization -/

/-- Decomposing a non-simple walk: any walk whose vertex list is not `Nodup` contains a
nontrivial closed subwalk (cycle) `c : w ⇝ w` with `0 < c.edgeCount`. -/
theorem exists_cycle_of_not_simple {V : Type u} {G : Digraph V} {u v : V}
    (p : DigraphWalk G u v) (hns : ¬ IsSimpleWalk p) :
    ∃ (w : V) (p₁ : DigraphWalk G u w) (c : DigraphWalk G w w) (p₂ : DigraphWalk G w v),
      0 < c.edgeCount ∧ p = (p₁.comp c).comp p₂ := by
  induction p using DigraphWalk.induction with
  | nil => exact absurd (isSimpleWalk_nil u) hns
  | @snoc b d p h ih =>
    by_cases hp : IsSimpleWalk p
    · have hd_mem : d ∈ walkVertices p := by
        by_contra hnot
        apply hns
        unfold IsSimpleWalk
        rw [walkVertices_snoc, List.concat_eq_append, List.nodup_append]
        refine ⟨hp, List.nodup_singleton d, ?_⟩
        intro x hx y hy
        rw [List.mem_singleton.mp hy]
        intro hxd; subst hxd; exact hnot hx
      obtain ⟨p₁, p₂, hp_eq⟩ := exists_eq_comp_of_mem_walkVertices p hd_mem
      refine ⟨d, p₁, p₂.snoc h, DigraphWalk.nil d, by simp, ?_⟩
      rw [DigraphWalk.comp_nil, DigraphWalk.comp_snoc, ← hp_eq]
    · obtain ⟨w, p₁, c, p₂, hc_pos, hp_eq⟩ := ih hp
      refine ⟨w, p₁, c, p₂.snoc h, hc_pos, ?_⟩
      rw [DigraphWalk.comp_snoc, hp_eq]

/-- Iterated repetition `c^k` of a closed walk `c : w ⇝ w`. -/
def repeatCycle {V : Type u} {G : Digraph V} {w : V} (c : DigraphWalk G w w) :
    ℕ → DigraphWalk G w w
  | 0 => DigraphWalk.nil w
  | k + 1 => (repeatCycle c k).comp c

theorem walkLength_repeatCycle {V : Type u} {G : Digraph V} (ℓ : V → V → ℝ) {w : V}
    (c : DigraphWalk G w w) (k : ℕ) :
    walkLength ℓ (repeatCycle c k) = (k : ℝ) * walkLength ℓ c := by
  induction k with
  | zero => simp [repeatCycle]
  | succ k ih =>
    rw [repeatCycle, walkLength_comp, ih, Nat.cast_succ]
    ring

/-- If a walk `p : s ⇝ t` passes through a negative-weight cycle, then `d(s, t) = -∞`. -/
theorem dist_eq_bot_of_neg_cycle {V : Type u} {G : Digraph V} {ℓ : V → V → ℝ} {s t w : V}
    (p₁ : DigraphWalk G s w) (c : DigraphWalk G w w) (p₂ : DigraphWalk G w t)
    (hc : walkLength ℓ c < 0) :
    dist G ℓ s t = ⊥ := by
  rw [eq_bot_iff]
  apply le_of_forall_gt_imp_ge_of_dense
  intro x hx
  induction x using EReal.rec with
  | bot => exact absurd hx (lt_irrefl _)
  | top => exact le_top
  | coe r =>
    have hpos : 0 < -walkLength ℓ c := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((walkLength ℓ p₁ + walkLength ℓ p₂ - r) / (-walkLength ℓ c))
    set q : DigraphWalk G s t := (p₁.comp (repeatCycle c k)).comp p₂
    refine le_trans (dist_le_walkLength G ℓ q) ?_
    rw [EReal.coe_le_coe_iff]
    have hlen : walkLength ℓ q =
        walkLength ℓ p₁ + (k : ℝ) * walkLength ℓ c + walkLength ℓ p₂ := by
      simp [q, walkLength_repeatCycle]
    have hk' : walkLength ℓ p₁ + walkLength ℓ p₂ - r < (k : ℝ) * (-walkLength ℓ c) :=
      (div_lt_iff₀ hpos).mp hk
    linarith

/-- Cutting out nonnegative cycles (`main.tex:444`): whenever `d(s, t) ≠ -∞`, every walk
`p : s ⇝ t` can be shortened to a **simple** walk `q : s ⇝ t` with `ℓ(q) ≤ ℓ(p)`. -/
theorem exists_simple_walk_le {V : Type u} {G : Digraph V} {ℓ : V → V → ℝ} {s t : V}
    (hnb : dist G ℓ s t ≠ ⊥) (p : DigraphWalk G s t) :
    ∃ q : DigraphWalk G s t, IsSimpleWalk q ∧ walkLength ℓ q ≤ walkLength ℓ p := by
  induction hn : p.edgeCount using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    by_cases hs : IsSimpleWalk p
    · exact ⟨p, hs, le_refl _⟩
    · obtain ⟨w, p₁, c, p₂, hc_pos, hp_eq⟩ := exists_cycle_of_not_simple p hs
      have hc_nonneg : 0 ≤ walkLength ℓ c := by
        by_contra hlt
        exact hnb (dist_eq_bot_of_neg_cycle p₁ c p₂ (not_le.mp hlt))
      set p' : DigraphWalk G s t := p₁.comp p₂
      have hp'_len : p'.edgeCount < k := by
        have hlen : p.edgeCount = p₁.edgeCount + c.edgeCount + p₂.edgeCount := by
          rw [hp_eq, DigraphWalk.edgeCount_comp, DigraphWalk.edgeCount_comp]
        have hlen' : p'.edgeCount = p₁.edgeCount + p₂.edgeCount :=
          DigraphWalk.edgeCount_comp p₁ p₂
        omega
      have hp'_wt : walkLength ℓ p' ≤ walkLength ℓ p := by
        rw [hp_eq]
        have h1 : walkLength ℓ ((p₁.comp c).comp p₂) =
            walkLength ℓ p₁ + walkLength ℓ c + walkLength ℓ p₂ := by
          rw [walkLength_comp, walkLength_comp]
        have h2 : walkLength ℓ p' = walkLength ℓ p₁ + walkLength ℓ p₂ := walkLength_comp ℓ p₁ p₂
        linarith
      obtain ⟨q, hqs, hq_le⟩ := ih p'.edgeCount hp'_len p' rfl
      exact ⟨q, hqs, le_trans hq_le hp'_wt⟩

private theorem walkVertices_getLast? {V : Type u} {G : Digraph V} {u v : V}
    (p : DigraphWalk G u v) : (walkVertices p).getLast? = some v := by
  induction p using DigraphWalk.induction with
  | nil => simp
  | snoc p h _ => simp [List.concat_eq_append]

/-- Two walks in a `Digraph` with the same vertex list are equal (since `G.Adj u v : Prop`). -/
theorem digraphWalk_eq_of_walkVertices_eq {V : Type u} {G : Digraph V} {u v : V}
    {p q : DigraphWalk G u v} (h : walkVertices p = walkVertices q) : p = q := by
  induction p using DigraphWalk.induction with
  | nil =>
    rcases DigraphWalk.eq_nil_or_snoc q with ⟨hq, rfl⟩ | ⟨w, q', h', rfl⟩
    · rfl
    · have hlen := congrArg List.length h
      rw [walkVertices_length, walkVertices_length, DigraphWalk.edgeCount_nil,
        DigraphWalk.edgeCount_snoc] at hlen
      omega
  | @snoc b d p' hp ih =>
    rcases DigraphWalk.eq_nil_or_snoc q with ⟨rfl, rfl⟩ | ⟨b', q', hq, rfl⟩
    · have hlen := congrArg List.length h
      rw [walkVertices_length, walkVertices_length, DigraphWalk.edgeCount_snoc,
        DigraphWalk.edgeCount_nil] at hlen
      omega
    · rw [walkVertices_snoc, walkVertices_snoc, List.concat_eq_append, List.concat_eq_append] at h
      have hdrop : walkVertices p' = walkVertices q' := List.append_cancel_right h
      have hb : b = b' := by
        have hlast := congrArg List.getLast? hdrop
        rw [walkVertices_getLast?, walkVertices_getLast?] at hlast
        exact Option.some.inj hlast
      subst hb
      rw [ih hdrop]

private theorem simple_walks_finite {V : Type u} [Finite V] (G : Digraph V) (ℓ : V → V → ℝ)
    (s t : V) :
    Set.Finite
      (Set.range fun p : {p : DigraphWalk G s t // IsSimpleWalk p} ↦ walkLength ℓ p.1) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let inj : {p : DigraphWalk G s t // IsSimpleWalk p} →
      {l : List V // l.length ≤ Fintype.card V} := fun p ↦
    ⟨walkVertices p.1, by
      rw [walkVertices_length]
      exact walk_edgeCount_lt_card_of_simple p.2⟩
  have hinj : Function.Injective inj := by
    intro a b hab
    apply Subtype.ext
    exact digraphWalk_eq_of_walkVertices_eq (congrArg Subtype.val hab)
  have hfin_lists : Finite {l : List V // l.length ≤ Fintype.card V} := by
    let toF : {l : List V // l.length ≤ Fintype.card V} →
        Σ k : Fin (Fintype.card V + 1), Fin k.val → V :=
      fun ⟨l, hl⟩ ↦ ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i ↦ l[i.val]'(i.isLt)⟩
    have htoF_inj : Function.Injective toF := by
      intro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ h
      apply Subtype.ext
      have hlen : l₁.length = l₂.length := congrArg (fun x ↦ x.1.val) h
      apply List.ext_getElem hlen
      intro n h₁ h₂
      have h1 : (toF ⟨l₁, hl₁⟩).1 = (toF ⟨l₂, hl₂⟩).1 := congrArg Sigma.fst h
      have h2 : HEq (toF ⟨l₁, hl₁⟩).2 (toF ⟨l₂, hl₂⟩).2 := (Sigma.ext_iff.mp h).2
      have hfun : ∀ (a b : Fin (Fintype.card V + 1)) (hab : a = b)
          (f₁ : Fin a.val → V) (f₂ : Fin b.val → V), HEq f₁ f₂ →
          ∀ (m : ℕ) (hm₁ : m < a.val) (hm₂ : m < b.val), f₁ ⟨m, hm₁⟩ = f₂ ⟨m, hm₂⟩ := by
        rintro a _ rfl f₁ f₂ hf m hm₁ _
        rw [eq_of_heq hf]
      exact hfun _ _ h1 _ _ h2 n h₁ h₂
    exact Finite.of_injective toF htoF_inj
  have _ : Finite {p : DigraphWalk G s t // IsSimpleWalk p} := Finite.of_injective inj hinj
  exact Set.finite_range _

/-- Existence of a **simple** shortest walk (`main.tex:444`): on a finite digraph, whenever
`d(s, t)` is finite (neither `+∞` nor `-∞`), there exists a simple shortest walk `p : s ⇝ t`
with `(walkLength ℓ p : EReal) = dist G ℓ s t`. -/
theorem exists_simple_shortestWalk {V : Type u} [Finite V] {G : Digraph V} {ℓ : V → V → ℝ}
    {s t : V} (hnt : dist G ℓ s t ≠ ⊤) (hnb : dist G ℓ s t ≠ ⊥) :
    ∃ p : DigraphWalk G s t,
      IsSimpleWalk p ∧ IsShortestWalk G ℓ p ∧ (walkLength ℓ p : EReal) = dist G ℓ s t := by
  classical
  obtain ⟨p₀⟩ := dist_ne_top_iff.mp hnt
  obtain ⟨q₀, hq₀s, _⟩ := exists_simple_walk_le hnb p₀
  let S : Set ℝ := Set.range fun p : {p : DigraphWalk G s t // IsSimpleWalk p} ↦ walkLength ℓ p.1
  have hS_fin : S.Finite := simple_walks_finite G ℓ s t
  let F : Finset ℝ := hS_fin.toFinset
  have hF_ne : F.Nonempty := ⟨walkLength ℓ q₀, hS_fin.mem_toFinset.mpr ⟨⟨q₀, hq₀s⟩, rfl⟩⟩
  set r := F.min' hF_ne
  have hr_mem : r ∈ S := hS_fin.mem_toFinset.mp (Finset.min'_mem F hF_ne)
  obtain ⟨⟨p, hps⟩, hp_len⟩ := hr_mem
  have hshort : IsShortestWalk G ℓ p := by
    intro q
    obtain ⟨q', hq's, hq'_le⟩ := exists_simple_walk_le hnb q
    have hq'_mem : walkLength ℓ q' ∈ F := hS_fin.mem_toFinset.mpr ⟨⟨q', hq's⟩, rfl⟩
    have hr_le : r ≤ walkLength ℓ q' := Finset.min'_le F _ hq'_mem
    linarith
  refine ⟨p, hps, hshort, le_antisymm ?_ (dist_le_walkLength G ℓ p)⟩
  rw [le_dist_iff]
  intro q
  exact EReal.coe_le_coe_iff.mpr (hshort q)

/-- Case 2 of Definition 1 (`main.tex:427`): on a finite digraph, `d(s, t) = -∞` iff there is
a walk from `s` to `t` but no shortest walk. -/
theorem dist_eq_bot_iff {V : Type u} [Finite V] {G : Digraph V} {ℓ : V → V → ℝ} {s t : V} :
    dist G ℓ s t = ⊥ ↔
      Nonempty (DigraphWalk G s t) ∧ ¬ ∃ p : DigraphWalk G s t, IsShortestWalk G ℓ p := by
  constructor
  · intro hbot
    refine ⟨dist_ne_top_iff.mp (by rw [hbot]; exact bot_ne_top), ?_⟩
    rintro ⟨p, hp⟩
    have hle : (walkLength ℓ p : EReal) ≤ dist G ℓ s t := by
      rw [le_dist_iff]; intro q; exact EReal.coe_le_coe_iff.mpr (hp q)
    rw [hbot] at hle
    exact EReal.coe_ne_bot (walkLength ℓ p) (bot_unique hle)
  · rintro ⟨hne, hno⟩
    by_contra hnb
    have hnt : dist G ℓ s t ≠ ⊤ := dist_ne_top_iff.mpr hne
    obtain ⟨p, _, hp, _⟩ := exists_simple_shortestWalk hnt hnb
    exact hno ⟨p, hp⟩

/-- Case 3 of Definition 1 (`main.tex:428`): on a finite digraph, `d(s, t) = r` for finite
`r : ℝ` iff there exists a shortest walk `p : s ⇝ t` of length `r`. -/
theorem dist_eq_coe_iff {V : Type u} [Finite V] {G : Digraph V} {ℓ : V → V → ℝ}
    {s t : V} {r : ℝ} :
    dist G ℓ s t = (r : EReal) ↔
      ∃ p : DigraphWalk G s t, IsShortestWalk G ℓ p ∧ walkLength ℓ p = r := by
  constructor
  · intro h
    have hnt : dist G ℓ s t ≠ ⊤ := by rw [h]; exact EReal.coe_ne_top r
    have hnb : dist G ℓ s t ≠ ⊥ := by rw [h]; exact EReal.coe_ne_bot r
    obtain ⟨p, _, hp, hlen⟩ := exists_simple_shortestWalk hnt hnb
    rw [h, EReal.coe_eq_coe_iff] at hlen
    exact ⟨p, hp, hlen⟩
  · rintro ⟨p, hp, rfl⟩
    apply le_antisymm (dist_le_walkLength G ℓ p)
    rw [le_dist_iff]
    intro q
    exact EReal.coe_le_coe_iff.mpr (hp q)

/-- Principle of optimality for prefixes (`main.tex:444`): any prefix (and any suffix) of a
shortest walk is itself a shortest walk. -/
theorem isShortestWalk_prefix {V : Type u} {G : Digraph V} {ℓ : V → V → ℝ} {s v t : V}
    {p₁ : DigraphWalk G s v} {p₂ : DigraphWalk G v t}
    (h : IsShortestWalk G ℓ (p₁.comp p₂)) :
    IsShortestWalk G ℓ p₁ ∧ IsShortestWalk G ℓ p₂ := by
  constructor
  · intro q₁
    have hle := h (q₁.comp p₂)
    rw [walkLength_comp, walkLength_comp] at hle
    linarith
  · intro q₂
    have hle := h (p₁.comp q₂)
    rw [walkLength_comp, walkLength_comp] at hle
    linarith

/-! ### Section 4.1: Bellman equations (`eq:sssp:bellman:d`, `main.tex:448-456`) -/

/-- Bellman equations (`eq:sssp:bellman:d`, `main.tex:451-454`): on a finite digraph, for every
vertex `t ≠ s`,
$$d(s, t) = \inf \{ d(s, v) + \ell(v, t) : (v, t) \in E \}.$$ -/
theorem dist_bellman {V : Type u} [Finite V] (G : Digraph V) (ℓ : V → V → ℝ)
    {s t : V} (hts : t ≠ s) :
    dist G ℓ s t = ⨅ (v : V) (_ : G.Adj v t), dist G ℓ s v + (ℓ v t : EReal) := by
  have _ : Fintype V := Fintype.ofFinite V
  apply le_antisymm
  · exact le_iInf fun v ↦ le_iInf fun h ↦ dist_le_dist_add_edge G ℓ h
  · by_cases htop : dist G ℓ s t = ⊤
    · rw [htop]; exact le_top
    · by_cases hbot : dist G ℓ s t = ⊥
      · rw [hbot]
        by_contra hgt
        have hpos : (⊥ : EReal) < ⨅ (v : V) (_ : G.Adj v t), dist G ℓ s v + (ℓ v t : EReal) :=
          bot_lt_iff_ne_bot.mpr (fun h ↦ hgt (by rw [h]))
        have hne_bot : ∀ v : V, G.Adj v t → dist G ℓ s v ≠ ⊥ := by
          intro v hvt hvbot
          have hle : (⨅ (u : V) (_ : G.Adj u t), dist G ℓ s u + (ℓ u t : EReal)) ≤ ⊥ := by
            calc
              (⨅ (u : V) (_ : G.Adj u t), dist G ℓ s u + (ℓ u t : EReal))
                ≤ dist G ℓ s v + (ℓ v t : EReal) := iInf₂_le v hvt
              _ = ⊥ := by rw [hvbot, EReal.bot_add]
          exact not_lt_of_ge hle hpos
        classical
        let B : ℝ := (Finset.univ : Finset V).sum fun v ↦
          |((dist G ℓ s v).toReal)| + |ℓ v t|
        have hbound : ∀ p : DigraphWalk G s t, ((-B : ℝ) : EReal) ≤ (walkLength ℓ p : EReal) := by
          intro p
          rcases DigraphWalk.eq_nil_or_snoc p with ⟨heq, _⟩ | ⟨v, p', hvt, rfl⟩
          · exact absurd heq.symm hts
          · have hv_ne_top : dist G ℓ s v ≠ ⊤ := dist_ne_top_iff.mpr ⟨p'⟩
            have hv_ne_bot : dist G ℓ s v ≠ ⊥ := hne_bot v hvt
            have hv_eq : dist G ℓ s v = ((dist G ℓ s v).toReal : EReal) :=
              (EReal.coe_toReal hv_ne_top hv_ne_bot).symm
            have hp'_ge : (dist G ℓ s v).toReal ≤ walkLength ℓ p' := by
              have := dist_le_walkLength G ℓ p'
              rw [hv_eq, EReal.coe_le_coe_iff] at this
              exact this
            have hv_le_B : |(dist G ℓ s v).toReal| + |ℓ v t| ≤ B :=
              Finset.single_le_sum (f := fun u ↦ |(dist G ℓ s u).toReal| + |ℓ u t|)
                (fun u _ ↦ by positivity) (Finset.mem_univ v)
            rw [walkLength_snoc, EReal.coe_le_coe_iff]
            have h1 : -(dist G ℓ s v).toReal ≤ |(dist G ℓ s v).toReal| := neg_le_abs _
            have h2 : -ℓ v t ≤ |ℓ v t| := neg_le_abs _
            linarith
        have hdist_ge : ((-B : ℝ) : EReal) ≤ dist G ℓ s t := le_dist_iff.mpr hbound
        rw [hbot] at hdist_ge
        exact EReal.coe_ne_bot (-B) (bot_unique hdist_ge)
      · obtain ⟨p, _, _, hp_len⟩ := exists_simple_shortestWalk htop hbot
        rcases DigraphWalk.eq_nil_or_snoc p with ⟨heq, _⟩ | ⟨v, p', hvt, rfl⟩
        · exact absurd heq.symm hts
        · have hle : (⨅ (u : V) (_ : G.Adj u t), dist G ℓ s u + (ℓ u t : EReal)) ≤
              dist G ℓ s v + (ℓ v t : EReal) := iInf₂_le v hvt
          refine le_trans hle ?_
          rw [← hp_len, walkLength_snoc, EReal.coe_add]
          exact add_le_add (dist_le_walkLength G ℓ p') (le_refl _)

/-- Attainment of the minimum in the Bellman equation `\eqref{eq:sssp:bellman:d}`
(`main.tex:451-454`): for every vertex `t ≠ s` reachable from `s`, there exists an incoming
edge `(v, t) ∈ E` achieving `d(s, t) = d(s, v) + ℓ(v, t)`. -/
theorem dist_bellman_attained {V : Type u} [Finite V] (G : Digraph V) (ℓ : V → V → ℝ)
    {s t : V} (hts : t ≠ s) (hreach : Nonempty (DigraphWalk G s t)) :
    ∃ v : V, G.Adj v t ∧ dist G ℓ s t = dist G ℓ s v + (ℓ v t : EReal) := by
  have _ : Fintype V := Fintype.ofFinite V
  have hnt : dist G ℓ s t ≠ ⊤ := dist_ne_top_iff.mpr hreach
  by_cases hbot : dist G ℓ s t = ⊥
  · by_contra hnone
    push Not at hnone
    have hne_bot : ∀ v : V, G.Adj v t → dist G ℓ s v ≠ ⊥ := by
      intro v hvt hvbot
      apply hnone v hvt
      rw [hbot, hvbot, EReal.bot_add]
    have hbell := dist_bellman G ℓ hts
    rw [hbot] at hbell
    classical
    let B : ℝ := (Finset.univ : Finset V).sum fun v ↦
      |((dist G ℓ s v).toReal)| + |ℓ v t|
    have hge : ((-B : ℝ) : EReal) ≤ ⨅ (v : V) (_ : G.Adj v t), dist G ℓ s v + (ℓ v t : EReal) := by
      refine le_iInf fun v ↦ le_iInf fun hvt ↦ ?_
      by_cases hvt_top : dist G ℓ s v = ⊤
      · rw [hvt_top, EReal.top_add_coe]; exact le_top
      · have hv_eq : dist G ℓ s v = ((dist G ℓ s v).toReal : EReal) :=
          (EReal.coe_toReal hvt_top (hne_bot v hvt)).symm
        rw [hv_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hv_le_B : |(dist G ℓ s v).toReal| + |ℓ v t| ≤ B :=
          Finset.single_le_sum (f := fun u ↦ |(dist G ℓ s u).toReal| + |ℓ u t|)
            (fun u _ ↦ by positivity) (Finset.mem_univ v)
        have h1 : -(dist G ℓ s v).toReal ≤ |(dist G ℓ s v).toReal| := neg_le_abs _
        have h2 : -ℓ v t ≤ |ℓ v t| := neg_le_abs _
        linarith
    rw [← hbell] at hge
    exact EReal.coe_ne_bot (-B) (bot_unique hge)
  · obtain ⟨p, _, _, hp_len⟩ := exists_simple_shortestWalk hnt hbot
    rcases DigraphWalk.eq_nil_or_snoc p with ⟨heq, _⟩ | ⟨v, p', hvt, rfl⟩
    · exact absurd heq.symm hts
    · refine ⟨v, hvt, le_antisymm (dist_le_dist_add_edge G ℓ hvt) ?_⟩
      rw [← hp_len, walkLength_snoc, EReal.coe_add]
      exact add_le_add (dist_le_walkLength G ℓ p') (le_refl _)

/-! ### Nonnegative edge lengths basic lemmas (`main.tex:460, 471`) -/

/-- Under nonnegative edge lengths, every distance is nonnegative (and never `-∞`,
`main.tex:460`). -/
theorem dist_nonneg {V : Type u} {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) (s t : V) :
    0 ≤ dist G ℓ s t := by
  rw [le_dist_iff]
  intro p
  exact_mod_cast walkLength_nonneg hℓ p

theorem dist_ne_bot_of_nonneg {V : Type u} {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) (s t : V) :
    dist G ℓ s t ≠ ⊥ := by
  intro hbot
  have h := dist_nonneg hℓ s t
  rw [hbot] at h
  exact EReal.coe_ne_bot (0 : ℝ) (bot_unique h)

/-- Under nonnegative edge lengths, the empty walk witnesses `d(s, s) = 0` (`main.tex:471`). -/
theorem dist_self_of_nonneg {V : Type u} {G : Digraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ ℓ a b) (s : V) :
    dist G ℓ s s = 0 := by
  apply le_antisymm
  · simpa using dist_le_walkLength G ℓ (DigraphWalk.nil (G := G) s)
  · exact dist_nonneg hℓ s s

end Papers.arxiv_2508_00776
