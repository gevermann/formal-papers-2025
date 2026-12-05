module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Ceragioli, Giuseppe Primiero, "A
   Proof System with Causal Labels (Part I): checking Individual Fairness and
   Intersectionality", arXiv:2507.14650, https://arxiv.org/abs/2507.14650. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Basic

import Mathlib.Logic.Relation

/-!
# Causal Graphs, Elementary Triples, and d-Separation

Formalization of Definition 3.2 (Causal Graph, `main.tex:366-368`), Figure 1 (`fig:causal`,
`main.tex:383-441`), and Pearl's d-separation criterion (`main.tex:376-381`) for
Leonardo Ceragioli and Giuseppe Primiero, *"A Proof System with Causal Labels (Part I): checking
Individual Fairness and Intersectionality"* (`arXiv:2507.14650`).

## Main definitions

* `CausalGraph`: acyclic directed graph (`Digraph V` with `Relation.Acyclic graph.Adj`,
  Definition 3.2, `main.tex:366-368`).
* `CausalGraph.ImmediateCause`, `CausalGraph.IsDescendant`, `CausalGraph.underlying`: immediate
  causal edges (`▷`), reflexive-transitive mediate causality (`main.tex:371-372`), and underlying
  undirected `SimpleGraph`.
* `CausalGraph.IsChain`, `CausalGraph.IsRevChain`, `CausalGraph.IsFork`, `CausalGraph.IsCollider`,
  `CausalGraph.TripleBlocked`: the elementary three-node causal configurations of Figure 1
  (`fig:causal`, `main.tex:383-441`).
* `CausalGraph.WalkBlocked` and `CausalGraph.DSeparated`: blocked paths and Pearl's d-separation
  (`main.tex:376-381`).

## Main results

* `CausalGraph.dSeparated_iff_all_walks_blocked`: in any causal graph (DAG), d-separation over
  simple paths is equivalent to blocking all undirected walks (allowing arbitrary vertex repeats).
* `chainGraph_dSeparated_iff`, `forkGraph_dSeparated_iff`, `colliderGraph_dSeparated_iff`: exact
  formalizations of the three elementary conditional-independence criteria in Figure 1
  (`fig:causal`, `main.tex:383-441`).
-/

public section

namespace Papers.arxiv_2507_14650

/-- A causal graph (Definition 3.2, `main.tex:366-368`): an acyclic directed graph whose vertices
represent variables/events and whose directed edges represent immediate causal relations. -/
@[ext]
structure CausalGraph (V : Type*) where
  /-- The underlying directed graph of immediate causal edges (`vᵢ ▷ vⱼ`). -/
  graph : Digraph V
  /-- Acyclicity: no vertex is a proper causal descendant of itself. -/
  acyclic : Relation.Acyclic graph.Adj

namespace CausalGraph

variable {V : Type*} (G : CausalGraph V)

/-- Immediate causal relation `u ▷ v` (`main.tex:448`). -/
def ImmediateCause (u v : V) : Prop := G.graph.Adj u v

/-- Reflexive-transitive closure of immediate causality (`main.tex:371-372`): `v` is `u` or a
mediate effect (descendant) of `u`. -/
def IsDescendant (u v : V) : Prop := Relation.ReflTransGen G.graph.Adj u v

/-- Proper descendant relation (transitive closure of immediate causality). -/
def IsProperDescendant (u v : V) : Prop := Relation.TransGen G.graph.Adj u v

/-- The underlying undirected `SimpleGraph` of a causal graph (`Digraph.toSimpleGraphInclusive`).
-/
def underlying : SimpleGraph V := G.graph.toSimpleGraphInclusive

lemma irrefl (u : V) : ¬ G.ImmediateCause u u :=
  fun h ↦ G.acyclic.irrefl u (Relation.TransGen.single h)

lemma asymm {u v : V} (h : G.ImmediateCause u v) : ¬ G.ImmediateCause v u :=
  fun hvu ↦ G.acyclic.irrefl u (Relation.TransGen.head h (Relation.TransGen.single hvu))

lemma ne_of_immediateCause {u v : V} (h : G.ImmediateCause u v) : u ≠ v :=
  fun heq ↦ G.irrefl u (heq ▸ h)

lemma isDescendant_refl (u : V) : G.IsDescendant u u :=
  Relation.ReflTransGen.refl

lemma isDescendant_iff {u v : V} :
    G.IsDescendant u v ↔ Relation.ReflTransGen G.ImmediateCause u v := Iff.rfl

lemma isDescendant_of_immediateCause {u v : V} (h : G.ImmediateCause u v) : G.IsDescendant u v :=
  Relation.ReflTransGen.single h

lemma isDescendant_trans {u v w : V} (h1 : G.IsDescendant u v) (h2 : G.IsDescendant v w) :
    G.IsDescendant u w :=
  Relation.ReflTransGen.trans h1 h2

lemma isProperDescendant_irrefl (u : V) : ¬ G.IsProperDescendant u u :=
  G.acyclic.irrefl u

lemma isProperDescendant_of_descendant_step {u v w : V}
    (h1 : G.IsDescendant u v) (h2 : G.ImmediateCause v w) : G.IsProperDescendant u w :=
  Relation.TransGen.tail' h1 h2

lemma isDescendant_antisymm {u v : V} (h1 : G.IsDescendant u v) (h2 : G.IsDescendant v u) :
    u = v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with rfl | h1'
  · rfl
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with rfl | h2'
    · rfl
    · exact absurd (Relation.TransGen.trans h1' h2') (G.acyclic.irrefl u)

lemma underlying_adj_iff {u v : V} :
    G.underlying.Adj u v ↔ G.ImmediateCause u v ∨ G.ImmediateCause v u := by
  change (u ≠ v ∧ (G.graph.Adj u v ∨ G.graph.Adj v u)) ↔
    G.ImmediateCause u v ∨ G.ImmediateCause v u
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rcases h with huv | hvu
    · exact G.ne_of_immediateCause huv
    · exact (G.ne_of_immediateCause hvu).symm

/-- Forward chain configuration `u → v → w` (Figure 1a, `main.tex:393-401`). -/
def IsChain (u v w : V) : Prop := G.ImmediateCause u v ∧ G.ImmediateCause v w

/-- Reverse chain configuration `u ← v ← w`. -/
def IsRevChain (u v w : V) : Prop := G.ImmediateCause w v ∧ G.ImmediateCause v u

/-- Fork configuration `u ← v → w` (Figure 1b, `main.tex:411-419`). -/
def IsFork (u v w : V) : Prop := G.ImmediateCause v u ∧ G.ImmediateCause v w

/-- Collider configuration `u → v ← w` (Figure 1c, `main.tex:429-437`). -/
def IsCollider (u v w : V) : Prop := G.ImmediateCause u v ∧ G.ImmediateCause w v

/-- Non-collider configuration: chain, reverse chain, or fork. -/
def IsNonCollider (u v w : V) : Prop :=
  G.IsChain u v w ∨ G.IsRevChain u v w ∨ G.IsFork u v w

lemma isChain_iff {u v w : V} :
    G.IsChain u v w ↔ G.ImmediateCause u v ∧ G.ImmediateCause v w := Iff.rfl

lemma isRevChain_iff {u v w : V} :
    G.IsRevChain u v w ↔ G.ImmediateCause w v ∧ G.ImmediateCause v u := Iff.rfl

lemma isFork_iff {u v w : V} :
    G.IsFork u v w ↔ G.ImmediateCause v u ∧ G.ImmediateCause v w := Iff.rfl

lemma isCollider_iff {u v w : V} :
    G.IsCollider u v w ↔ G.ImmediateCause u v ∧ G.ImmediateCause w v := Iff.rfl

lemma isNonCollider_iff {u v w : V} :
    G.IsNonCollider u v w ↔ G.IsChain u v w ∨ G.IsRevChain u v w ∨ G.IsFork u v w := Iff.rfl

lemma isNonCollider_of_immediateCause_right {u v w : V}
    (h1 : G.underlying.Adj u v) (h2 : G.ImmediateCause v w) : G.IsNonCollider u v w := by
  rcases G.underlying_adj_iff.mp h1 with huv | hvu
  · exact Or.inl ⟨huv, h2⟩
  · exact Or.inr (Or.inr ⟨hvu, h2⟩)

lemma not_isNonCollider_of_isCollider {u v w : V} (h : G.IsCollider u v w) :
    ¬ G.IsNonCollider u v w := by
  rintro (⟨_, hvw⟩ | ⟨_, hvu⟩ | ⟨hvu, _⟩)
  · exact G.asymm h.2 hvw
  · exact G.asymm h.1 hvu
  · exact G.asymm h.1 hvu

lemma not_isCollider_of_isNonCollider {u v w : V} (h : G.IsNonCollider u v w) :
    ¬ G.IsCollider u v w :=
  fun hc ↦ G.not_isNonCollider_of_isCollider hc h

lemma isCollider_or_isNonCollider {u v w : V}
    (h1 : G.underlying.Adj u v) (h2 : G.underlying.Adj v w) :
    G.IsCollider u v w ∨ G.IsNonCollider u v w := by
  rw [G.underlying_adj_iff] at h1 h2
  rcases h1 with huv | hvu <;> rcases h2 with hvw | hwv
  · exact Or.inr (Or.inl ⟨huv, hvw⟩)
  · exact Or.inl ⟨huv, hwv⟩
  · exact Or.inr (Or.inr (Or.inr ⟨hvu, hvw⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hwv, hvu⟩))

lemma isCollider_symm {u v w : V} : G.IsCollider u v w ↔ G.IsCollider w v u :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

lemma isNonCollider_symm {u v w : V} : G.IsNonCollider u v w ↔ G.IsNonCollider w v u := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)

/-- `v` is in `Z` or has a descendant in `Z` (`v ∈ Anc(Z)`). -/
def IsAncestorOfSet (Z : Set V) (v : V) : Prop :=
  ∃ z ∈ Z, G.IsDescendant v z

lemma isAncestorOfSet_iff {Z : Set V} {v : V} :
    G.IsAncestorOfSet Z v ↔ ∃ z ∈ Z, G.IsDescendant v z := Iff.rfl

lemma isAncestorOfSet_of_mem {Z : Set V} {v : V} (hv : v ∈ Z) : G.IsAncestorOfSet Z v :=
  ⟨v, hv, G.isDescendant_refl v⟩

lemma isAncestorOfSet_of_descendant {Z : Set V} {u v : V}
    (huv : G.IsDescendant u v) (hv : G.IsAncestorOfSet Z v) : G.IsAncestorOfSet Z u := by
  obtain ⟨z, hz, hvz⟩ := hv
  exact ⟨z, hz, G.isDescendant_trans huv hvz⟩

/-- Blocking condition for a consecutive triple `(u, v, w)` given conditioning set `Z`
(Figure 1, `main.tex:383-441`): a collider is blocked iff neither `v` nor any descendant of `v`
lies in `Z`; a non-collider (chain, reverse chain, or fork) is blocked iff `v ∈ Z`. -/
def TripleBlocked (Z : Set V) (u v w : V) : Prop :=
  (G.IsCollider u v w → ¬ G.IsAncestorOfSet Z v) ∧
  (G.IsNonCollider u v w → v ∈ Z)

lemma tripleBlocked_symm {Z : Set V} {u v w : V} :
    G.TripleBlocked Z u v w ↔ G.TripleBlocked Z w v u := by
  simp only [TripleBlocked, G.isCollider_symm, G.isNonCollider_symm]

lemma tripleBlocked_of_collider_iff {Z : Set V} {u v w : V} (hc : G.IsCollider u v w) :
    G.TripleBlocked Z u v w ↔ ¬ G.IsAncestorOfSet Z v := by
  simp [TripleBlocked, hc, G.not_isNonCollider_of_isCollider hc]

lemma tripleBlocked_of_nonCollider_iff {Z : Set V} {u v w : V} (hn : G.IsNonCollider u v w) :
    G.TripleBlocked Z u v w ↔ v ∈ Z := by
  simp [TripleBlocked, hn, G.not_isCollider_of_isNonCollider hn]

lemma not_tripleBlocked_of_ancestor_not_mem {Z : Set V} {u v w : V}
    (h1 : G.underlying.Adj u v) (h2 : G.underlying.Adj v w)
    (hanc : G.IsAncestorOfSet Z v) (hnot : v ∉ Z) :
    ¬ G.TripleBlocked Z u v w := by
  intro hb
  rcases G.isCollider_or_isNonCollider h1 h2 with hc | hn
  · exact hb.1 hc hanc
  · exact hnot (hb.2 hn)

/-- A walk `w` in `G.underlying` is blocked by `Z` iff at least one consecutive interior triple of
`w` is blocked by `Z` (`main.tex:379`). Walks of length `0` or `1` have no interior vertices and
are never blocked (`main.tex:376`). -/
def WalkBlocked (Z : Set V) : ∀ {u v : V}, G.underlying.Walk u v → Prop
  | _, _, .nil => False
  | _, _, .cons _ .nil => False
  | _, _, .cons (u := x) (v := y) _ (.cons (v := z) h rest) =>
    G.TripleBlocked Z x y z ∨ WalkBlocked Z (.cons h rest)

@[simp]
lemma walkBlocked_nil (Z : Set V) (u : V) :
    G.WalkBlocked Z (SimpleGraph.Walk.nil (u := u)) ↔ False := Iff.rfl

@[simp]
lemma walkBlocked_cons_nil (Z : Set V) {u v : V} (h : G.underlying.Adj u v) :
    G.WalkBlocked Z (SimpleGraph.Walk.cons h .nil) ↔ False := Iff.rfl

@[simp]
lemma walkBlocked_cons_cons (Z : Set V) {x y z w : V}
    (h1 : G.underlying.Adj x y) (h2 : G.underlying.Adj y z) (rest : G.underlying.Walk z w) :
    G.WalkBlocked Z (.cons h1 (.cons h2 rest)) ↔
      G.TripleBlocked Z x y z ∨ G.WalkBlocked Z (.cons h2 rest) := Iff.rfl

/-- Blocking characterization for `p.append q` when `p` and `q` are both nonempty walks. -/
lemma walkBlocked_append_cons_iff (Z : Set V) {u v w z : V}
    (p : G.underlying.Walk u v) (hp : ¬ p.Nil)
    (h : G.underlying.Adj v w) (q : G.underlying.Walk w z) :
    G.WalkBlocked Z (p.append (.cons h q)) ↔
      G.WalkBlocked Z p ∨ G.TripleBlocked Z p.penultimate v w ∨ G.WalkBlocked Z (.cons h q) := by
  induction p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hp
  | @cons a b c hab rest ih =>
    cases rest with
    | nil =>
      simp [SimpleGraph.Walk.penultimate]
    | cons hbd rest' =>
      have hne : ¬ (SimpleGraph.Walk.cons hbd rest').Nil := by simp
      have hpen : (SimpleGraph.Walk.cons hab (.cons hbd rest')).penultimate =
          (SimpleGraph.Walk.cons hbd rest').penultimate := by
        simp [SimpleGraph.Walk.penultimate]
      rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons_append, walkBlocked_cons_cons,
        walkBlocked_cons_cons, ← SimpleGraph.Walk.cons_append, ih hne h, hpen, or_assoc]

/-- Blocking along a walk is invariant under reversing the walk. -/
lemma walkBlocked_reverse_iff (Z : Set V) {u v : V} (p : G.underlying.Walk u v) :
    G.WalkBlocked Z p.reverse ↔ G.WalkBlocked Z p := by
  induction p with
  | nil => simp
  | @cons a b c hab rest ih =>
    rw [SimpleGraph.Walk.reverse_cons]
    cases rest with
    | nil => simp
    | cons hbd rest' =>
      rename_i d
      have hne : ¬ (SimpleGraph.Walk.cons hbd rest').reverse.Nil := by
        intro hnil
        have hlen := SimpleGraph.Walk.Nil.length_eq_zero hnil
        simp at hlen
      rw [G.walkBlocked_append_cons_iff Z _ hne hab.symm .nil]
      simp only [walkBlocked_cons_nil, or_false, walkBlocked_cons_cons, ih]
      have hpen : (SimpleGraph.Walk.cons hbd rest').reverse.penultimate = d := by
        rw [SimpleGraph.Walk.reverse_cons, ← SimpleGraph.Walk.concat_eq_append]
        exact SimpleGraph.Walk.penultimate_concat _ _
      rw [hpen, G.tripleBlocked_symm, or_comm]

/-- Blocking of a prefix follows from blocking of an append. -/
lemma not_walkBlocked_append_left {Z : Set V} {u v w : V}
    {p : G.underlying.Walk u v} {q : G.underlying.Walk v w}
    (h : ¬ G.WalkBlocked Z (p.append q)) : ¬ G.WalkBlocked Z p := by
  cases q with
  | nil => simpa using h
  | cons hq rest =>
    cases p with
    | nil => simp
    | cons hp tail =>
      have hne : ¬ (SimpleGraph.Walk.cons hp tail).Nil := by simp
      rw [G.walkBlocked_append_cons_iff Z _ hne] at h
      exact fun hb ↦ h (Or.inl hb)

/-- Blocking of a suffix follows from blocking of an append. -/
lemma not_walkBlocked_append_right {Z : Set V} {u v w : V}
    {p : G.underlying.Walk u v} {q : G.underlying.Walk v w}
    (h : ¬ G.WalkBlocked Z (p.append q)) : ¬ G.WalkBlocked Z q := by
  cases p with
  | nil => simpa using h
  | cons hp tail =>
    cases q with
    | nil => simp
    | cons hq rest =>
      have hne : ¬ (SimpleGraph.Walk.cons hp tail).Nil := by simp
      rw [G.walkBlocked_append_cons_iff Z _ hne] at h
      exact fun hb ↦ h (Or.inr (Or.inr hb))

/-- Pearl's d-separation (`main.tex:376-381`): distinct vertices `a` and `t` are d-separated by `Z`
iff every simple path between `a` and `t` in the causal graph `G` is blocked by `Z`. -/
def DSeparated (Z : Set V) (a t : V) : Prop :=
  a ≠ t ∧ ∀ p : G.underlying.Walk a t, p.IsPath → G.WalkBlocked Z p

lemma dSeparated_iff {Z : Set V} {a t : V} :
    G.DSeparated Z a t ↔ a ≠ t ∧ ∀ p : G.underlying.Walk a t, p.IsPath → G.WalkBlocked Z p :=
  Iff.rfl

lemma dSeparated_symm {Z : Set V} {a t : V} :
    G.DSeparated Z a t ↔ G.DSeparated Z t a := by
  constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨hne.symm, fun p hp ↦ ?_⟩
  · rw [← G.walkBlocked_reverse_iff]
    exact h p.reverse hp.reverse
  · rw [← G.walkBlocked_reverse_iff]
    exact h p.reverse hp.reverse

lemma not_dSeparated_of_immediateCause {Z : Set V} {a t : V} (h : G.ImmediateCause a t) :
    ¬ G.DSeparated Z a t := by
  intro ⟨_, hd⟩
  have hadj : G.underlying.Adj a t := G.underlying_adj_iff.mpr (Or.inl h)
  have hpath : (SimpleGraph.Walk.cons hadj .nil).IsPath := by
    simp [SimpleGraph.Walk.isPath_def, G.ne_of_immediateCause h]
  exact hd (.cons hadj .nil) hpath

lemma not_dSeparated_of_immediateCause_symm {Z : Set V} {a t : V} (h : G.ImmediateCause t a) :
    ¬ G.DSeparated Z a t :=
  fun hd ↦ G.not_dSeparated_of_immediateCause h (G.dSeparated_symm.mp hd)

/-- Key DAG acyclicity lemma: if an unblocked walk starts with a forward edge `x → y` where `x`
is a descendant of `u` and eventually returns to `u`, then `u ∈ Anc(Z)`. -/
private lemma isAncestorOfSet_of_forward_return {Z : Set V} {u : V} :
    ∀ {x y : V}, G.IsDescendant u x → (hxy : G.ImmediateCause x y) →
      (rest : G.underlying.Walk y u) →
      ¬ G.WalkBlocked Z (.cons (G.underlying_adj_iff.mpr (Or.inl hxy)) rest) →
      G.IsAncestorOfSet Z u := by
  intro x y hux hxy rest
  induction rest generalizing x with
  | nil =>
    intro _
    exact absurd (G.isProperDescendant_of_descendant_step hux hxy) (G.isProperDescendant_irrefl _)
  | @cons a b c hab rest' ih =>
    intro hunb
    rw [walkBlocked_cons_cons] at hunb
    push Not at hunb
    rcases hunb with ⟨htrip, hrest⟩
    rcases G.underlying_adj_iff.mp hab with hab' | hba'
    · exact ih (G.isDescendant_trans hux (G.isDescendant_of_immediateCause hxy)) hab' hrest
    · have hcoll : G.IsCollider x a b := ⟨hxy, hba'⟩
      have hanc : G.IsAncestorOfSet Z a := by
        by_contra hnot
        exact htrip ⟨fun _ ↦ hnot, fun hn ↦ absurd hcoll (G.not_isCollider_of_isNonCollider hn)⟩
      exact G.isAncestorOfSet_of_descendant
        (G.isDescendant_trans hux (G.isDescendant_of_immediateCause hxy)) hanc

/-- Splitting lemma: if a walk `w : Walk a t` is not a simple path, it factors as
`w₁ ++ w₂ ++ w₃` with `w₂ : Walk u u` of positive length. -/
private lemma exists_loop_split_of_not_isPath {a t : V} (w : G.underlying.Walk a t)
    (hnp : ¬ w.IsPath) :
    ∃ (u : V) (w₁ : G.underlying.Walk a u) (w₂ : G.underlying.Walk u u)
      (w₃ : G.underlying.Walk u t),
      w = w₁.append (w₂.append w₃) ∧ 0 < w₂.length := by
  classical
  induction w with
  | nil =>
    exact absurd SimpleGraph.Walk.IsPath.nil hnp
  | @cons x y z hxy rest ih =>
    by_cases hmem : x ∈ rest.support
    · let w₂' := rest.takeUntil x hmem
      let w₃ := rest.dropUntil x hmem
      refine ⟨x, .nil, .cons hxy w₂', w₃, ?_, by simp⟩
      simp only [SimpleGraph.Walk.nil_append, SimpleGraph.Walk.cons_append]
      congr 1
      exact (SimpleGraph.Walk.take_spec rest hmem).symm
    · have hnp_rest : ¬ rest.IsPath := fun hp ↦ hnp (SimpleGraph.Walk.IsPath.cons hp hmem)
      obtain ⟨u, w₁, w₂, w₃, heq, hpos⟩ := ih hnp_rest
      refine ⟨u, .cons hxy w₁, w₂, w₃, ?_, hpos⟩
      simp [heq]

/-- In any causal graph (DAG), d-separation over simple paths is equivalent to every undirected
walk between `a` and `t` being blocked by `Z`. -/
theorem dSeparated_iff_all_walks_blocked {Z : Set V} {a t : V} :
    G.DSeparated Z a t ↔ a ≠ t ∧ ∀ w : G.underlying.Walk a t, G.WalkBlocked Z w := by
  constructor
  · rintro ⟨hne, hpaths⟩
    refine ⟨hne, ?_⟩
    -- Strong induction on walk length: any shortest unblocked walk must be a simple path.
    suffices h : ∀ n (w : G.underlying.Walk a t), w.length ≤ n → G.WalkBlocked Z w by
      intro w
      exact h w.length w le_rfl
    intro n
    induction n with
    | zero =>
      intro w hlen
      cases w with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro w hlen
      by_contra hunb
      by_cases hp : w.IsPath
      · exact hunb (hpaths w hp)
      · obtain ⟨u, w₁, w₂, w₃, heq, hpos⟩ := G.exists_loop_split_of_not_isPath w hp
        subst heq
        have hshort : (w₁.append w₃).length ≤ n := by
          simp only [SimpleGraph.Walk.length_append] at hlen ⊢
          omega
        have hblock_short : G.WalkBlocked Z (w₁.append w₃) := ih (w₁.append w₃) hshort
        have hunb1 : ¬ G.WalkBlocked Z w₁ := G.not_walkBlocked_append_left hunb
        have hunb23 : ¬ G.WalkBlocked Z (w₂.append w₃) := G.not_walkBlocked_append_right hunb
        have hunb2 : ¬ G.WalkBlocked Z w₂ := G.not_walkBlocked_append_left hunb23
        have hunb3 : ¬ G.WalkBlocked Z w₃ := G.not_walkBlocked_append_right hunb23
        cases w₁ with
        | nil => exact hunb3 (by simpa using hblock_short)
        | cons hab' rest₁ =>
          cases w₃ with
          | nil => exact hunb1 (by simpa using hblock_short)
          | cons huc' rest₃ =>
            rename_i c'
            let p₁ : G.underlying.Walk a u := .cons hab' rest₁
            let p₃ : G.underlying.Walk u t := .cons huc' rest₃
            have hp₁_ne : ¬ p₁.Nil := by simp [p₁]
            rw [G.walkBlocked_append_cons_iff Z p₁ hp₁_ne huc' rest₃] at hblock_short
            have htrip_short : G.TripleBlocked Z p₁.penultimate u c' := by
              rcases hblock_short with h1 | ht | h3
              · exact absurd h1 hunb1
              · exact ht
              · exact absurd h3 hunb3
            cases w₂ with
            | nil => simp at hpos
            | cons huy₁ rest₂ =>
              rename_i y₁
              have hunb_p1_w2 : ¬ G.WalkBlocked Z (p₁.append (.cons huy₁ rest₂)) := by
                have heq' : p₁.append ((SimpleGraph.Walk.cons huy₁ rest₂).append p₃) =
                    (p₁.append (.cons huy₁ rest₂)).append p₃ :=
                  SimpleGraph.Walk.append_assoc p₁ (.cons huy₁ rest₂) p₃
                rw [heq'] at hunb
                exact G.not_walkBlocked_append_left hunb
              rw [G.walkBlocked_append_cons_iff Z p₁ hp₁_ne huy₁ rest₂] at hunb_p1_w2
              have hunb_j1 : ¬ G.TripleBlocked Z p₁.penultimate u y₁ :=
                fun h ↦ hunb_p1_w2 (Or.inr (Or.inl h))
              have hw2_ne : ¬ (SimpleGraph.Walk.cons huy₁ rest₂).Nil := by simp
              rw [G.walkBlocked_append_cons_iff Z (.cons huy₁ rest₂) hw2_ne huc' rest₃] at hunb23
              have hunb_j2 : ¬ G.TripleBlocked Z
                  (SimpleGraph.Walk.cons huy₁ rest₂).penultimate u c' :=
                fun h ↦ hunb23 (Or.inr (Or.inl h))
              have hpen_adj : G.underlying.Adj p₁.penultimate u :=
                SimpleGraph.Walk.adj_penultimate hp₁_ne
              have hpen2_adj : G.underlying.Adj (SimpleGraph.Walk.cons huy₁ rest₂).penultimate u :=
                SimpleGraph.Walk.adj_penultimate hw2_ne
              by_cases huZ : u ∈ Z
              · -- Since u ∈ Z, unblocked triples at u must both be colliders, forcing a collider
                -- at u in p₁ ++ p₃, which is open because u ∈ Z.
                have hcol1 : G.IsCollider p₁.penultimate u y₁ := by
                  rcases G.isCollider_or_isNonCollider hpen_adj huy₁ with hc | hn
                  · exact hc
                  · exact absurd ((G.tripleBlocked_of_nonCollider_iff hn).mpr huZ) hunb_j1
                have hcol2 : G.IsCollider
                    (SimpleGraph.Walk.cons huy₁ rest₂).penultimate u c' := by
                  rcases G.isCollider_or_isNonCollider hpen2_adj huc' with hc | hn
                  · exact hc
                  · exact absurd ((G.tripleBlocked_of_nonCollider_iff hn).mpr huZ) hunb_j2
                have hcol_short : G.IsCollider p₁.penultimate u c' := ⟨hcol1.1, hcol2.2⟩
                exact htrip_short.1 hcol_short (G.isAncestorOfSet_of_mem huZ)
              · -- Since u ∉ Z, blocked triple (p₁.penultimate, u, c') must be a collider with
                -- u ∉ Anc(Z); then u → y₁ is forward, so w₂ returns to u and forces u ∈ Anc(Z).
                have hcol_short : G.IsCollider p₁.penultimate u c' := by
                  rcases G.isCollider_or_isNonCollider hpen_adj huc' with hc | hn
                  · exact hc
                  · exact absurd (htrip_short.2 hn) huZ
                have hnotanc : ¬ G.IsAncestorOfSet Z u := htrip_short.1 hcol_short
                have hnotcol1 : ¬ G.IsCollider p₁.penultimate u y₁ :=
                  fun hc ↦ hunb_j1 ((G.tripleBlocked_of_collider_iff hc).mpr hnotanc)
                have hfwd : G.ImmediateCause u y₁ := by
                  rcases G.underlying_adj_iff.mp huy₁ with h | h
                  · exact h
                  · exact absurd ⟨hcol_short.1, h⟩ hnotcol1
                exact hnotanc (G.isAncestorOfSet_of_forward_return (G.isDescendant_refl u) hfwd
                  rest₂ hunb2)
  · rintro ⟨hne, hwalks⟩
    exact ⟨hne, fun p _ ↦ hwalks p⟩

end CausalGraph

section Figure1Examples

/-- Three-node vertex type `{i, j, k}` for the elementary structures of Figure 1 (`fig:causal`,
`main.tex:383-441`). -/
inductive TriadNode
  /-- Left endpoint `i`. -/
  | i
  /-- Middle vertex `j`. -/
  | j
  /-- Right endpoint `k`. -/
  | k
  deriving DecidableEq

instance instFintypeTriadNode : Fintype TriadNode where
  elems := {.i, .j, .k}
  complete u := by cases u <;> simp

/-- Utility constructor: any directed graph admitting a strictly increasing `ℕ`-valued
topological rank function is acyclic (`CausalGraph`). -/
def CausalGraph.ofRank {V : Type*} (adj : V → V → Prop) (rank : V → ℕ)
    (hstep : ∀ u v, adj u v → rank u < rank v) : CausalGraph V where
  graph := ⟨adj⟩
  acyclic := ⟨by
    intro x hx
    have hlt : ∀ u v, Relation.TransGen adj u v → rank u < rank v := by
      intro u v huv
      induction huv with
      | single h => exact hstep _ _ h
      | tail _ h ih => exact Nat.lt_trans ih (hstep _ _ h)
    exact Nat.lt_irrefl (rank x) (hlt x x hx)⟩

lemma CausalGraph.ofRank_immediateCause_iff {V : Type*} {adj : V → V → Prop} {rank : V → ℕ}
    {hstep : ∀ u v, adj u v → rank u < rank v} {u v : V} :
    (CausalGraph.ofRank adj rank hstep).ImmediateCause u v ↔ adj u v := Iff.rfl

/-- Figure 1a (`main.tex:393-401`): the 3-node chain `i → j → k`. -/
def chainGraph : CausalGraph TriadNode :=
  CausalGraph.ofRank (fun u v ↦ (u = .i ∧ v = .j) ∨ (u = .j ∧ v = .k))
    (fun u ↦ match u with | .i => 0 | .j => 1 | .k => 2)
    (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

lemma chainGraph_immediateCause_iff {u v : TriadNode} :
    chainGraph.ImmediateCause u v ↔ (u = .i ∧ v = .j) ∨ (u = .j ∧ v = .k) := Iff.rfl

/-- Figure 1b (`main.tex:411-419`): the 3-node fork `i ← j → k`. -/
def forkGraph : CausalGraph TriadNode :=
  CausalGraph.ofRank (fun u v ↦ (u = .j ∧ v = .i) ∨ (u = .j ∧ v = .k))
    (fun u ↦ match u with | .j => 0 | .i => 1 | .k => 1)
    (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- Figure 1c (`main.tex:429-437`): the 3-node collider `i → j ← k`. -/
def colliderGraph : CausalGraph TriadNode :=
  CausalGraph.ofRank (fun u v ↦ (u = .i ∧ v = .j) ∨ (u = .k ∧ v = .j))
    (fun u ↦ match u with | .i => 0 | .k => 0 | .j => 1)
    (by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

private lemma triad_only_path {G : CausalGraph TriadNode}
    (hni : ¬ G.underlying.Adj .i .k)
    (hij : G.underlying.Adj .i .j) (hjk : G.underlying.Adj .j .k)
    (p : G.underlying.Walk .i .k) (hp : p.IsPath) :
    p = .cons hij (.cons hjk .nil) := by
  cases p with
  | cons h1 rest =>
    rename_i b
    cases b with
    | i => exact absurd h1 (G.underlying.loopless.irrefl .i)
    | k => exact absurd h1 hni
    | j =>
      cases rest with
      | cons h2 rest' =>
        rename_i c
        cases c with
        | i =>
          have hdup : TriadNode.i ∈ (SimpleGraph.Walk.cons h2 rest').support := by simp
          exact absurd hdup (List.nodup_cons.mp hp.support_nodup).1
        | j => exact absurd h2 (G.underlying.loopless.irrefl .j)
        | k =>
          cases rest' with
          | nil => rfl
          | cons h3 rest'' =>
            rename_i d
            have hnodup := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
              not_or] at hnodup
            cases d with
            | i => exact absurd (SimpleGraph.Walk.start_mem_support rest'') hnodup.1.2.2
            | j => exact absurd (SimpleGraph.Walk.start_mem_support rest'') hnodup.2.1.2
            | k => exact absurd h3 (G.underlying.loopless.irrefl .k)

/-- Figure 1a (`main.tex:401`): in the chain `i → j → k`, nodes `i` and `k` are d-separated by `Z`
iff `j ∈ Z`. -/
theorem chainGraph_dSeparated_iff (Z : Set TriadNode) :
    chainGraph.DSeparated Z .i .k ↔ .j ∈ Z := by
  have hij : chainGraph.underlying.Adj .i .j :=
    chainGraph.underlying_adj_iff.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have hjk : chainGraph.underlying.Adj .j .k :=
    chainGraph.underlying_adj_iff.mpr (Or.inl (Or.inr ⟨rfl, rfl⟩))
  have hni : ¬ chainGraph.underlying.Adj .i .k := by
    rw [chainGraph.underlying_adj_iff]
    rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> cases h
  have hnoncol : chainGraph.IsNonCollider .i .j .k :=
    Or.inl ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  constructor
  · intro ⟨_, hd⟩
    have hp : (SimpleGraph.Walk.cons hij (.cons hjk .nil)).IsPath := by
      simp [SimpleGraph.Walk.isPath_def]
    have hb := hd _ hp
    simp only [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_nil, or_false] at hb
    exact (chainGraph.tripleBlocked_of_nonCollider_iff hnoncol).mp hb
  · intro hj
    refine ⟨by decide, fun p hp ↦ ?_⟩
    rw [triad_only_path hni hij hjk p hp]
    simp only [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_nil, or_false]
    exact (chainGraph.tripleBlocked_of_nonCollider_iff hnoncol).mpr hj

/-- Figure 1b (`main.tex:419`): in the fork `i ← j → k`, nodes `i` and `k` are d-separated by `Z`
iff `j ∈ Z`. -/
theorem forkGraph_dSeparated_iff (Z : Set TriadNode) :
    forkGraph.DSeparated Z .i .k ↔ .j ∈ Z := by
  have hij : forkGraph.underlying.Adj .i .j :=
    forkGraph.underlying_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hjk : forkGraph.underlying.Adj .j .k :=
    forkGraph.underlying_adj_iff.mpr (Or.inl (Or.inr ⟨rfl, rfl⟩))
  have hni : ¬ forkGraph.underlying.Adj .i .k := by
    rw [forkGraph.underlying_adj_iff]
    rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> cases h
  have hnoncol : forkGraph.IsNonCollider .i .j .k :=
    Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩)
  constructor
  · intro ⟨_, hd⟩
    have hp : (SimpleGraph.Walk.cons hij (.cons hjk .nil)).IsPath := by
      simp [SimpleGraph.Walk.isPath_def]
    have hb := hd _ hp
    simp only [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_nil, or_false] at hb
    exact (forkGraph.tripleBlocked_of_nonCollider_iff hnoncol).mp hb
  · intro hj
    refine ⟨by decide, fun p hp ↦ ?_⟩
    rw [triad_only_path hni hij hjk p hp]
    simp only [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_nil, or_false]
    exact (forkGraph.tripleBlocked_of_nonCollider_iff hnoncol).mpr hj

/-- Figure 1c (`main.tex:437`): in the collider `i → j ← k`, nodes `i` and `k` are d-separated by
`Z` iff `j ∉ Z` (equivalently `¬ colliderGraph.IsAncestorOfSet Z .j`). -/
theorem colliderGraph_dSeparated_iff (Z : Set TriadNode) :
    colliderGraph.DSeparated Z .i .k ↔ .j ∉ Z := by
  have hij : colliderGraph.underlying.Adj .i .j :=
    colliderGraph.underlying_adj_iff.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have hjk : colliderGraph.underlying.Adj .j .k :=
    colliderGraph.underlying_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hni : ¬ colliderGraph.underlying.Adj .i .k := by
    rw [colliderGraph.underlying_adj_iff]
    rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)) <;> cases h
  have hcol : colliderGraph.IsCollider .i .j .k :=
    ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hdesc_j : ∀ v, colliderGraph.IsDescendant .j v ↔ v = .j := by
    intro v
    constructor
    · intro h
      cases h using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hstep _ _ =>
        rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rintro rfl
      exact colliderGraph.isDescendant_refl .j
  have hanc_iff : colliderGraph.IsAncestorOfSet Z .j ↔ .j ∈ Z := by
    simp [CausalGraph.IsAncestorOfSet, hdesc_j]
  constructor
  · intro ⟨_, hd⟩
    have hp : (SimpleGraph.Walk.cons hij (.cons hjk .nil)).IsPath := by
      simp [SimpleGraph.Walk.isPath_def]
    have hb := hd _ hp
    simp only [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_nil, or_false] at hb
    exact mt hanc_iff.mpr ((colliderGraph.tripleBlocked_of_collider_iff hcol).mp hb)
  · intro hj
    refine ⟨by decide, fun p hp ↦ ?_⟩
    rw [triad_only_path hni hij hjk p hp]
    simp only [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_nil, or_false]
    exact (colliderGraph.tripleBlocked_of_collider_iff hcol).mpr (mt hanc_iff.mp hj)

end Figure1Examples

end Papers.arxiv_2507_14650
