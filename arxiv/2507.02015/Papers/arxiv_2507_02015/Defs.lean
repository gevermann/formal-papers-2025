module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, "Marcello's completion of
   graphs", arXiv:2507.02015, https://arxiv.org/abs/2507.02015. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Core Definitions and Single-Step API for Marcello's Completion

This module formalizes Definition 1 of Johan Kok, *Marcello's completion of
graphs* (`arXiv:2507.02015`, `Rev5-Marcello_s_completion_of_Graph_Revised.tex`), defining active
vertices, star-edge additions, global Marcello iterations (`MarcelloGlobalFrom`,
`MarcelloGlobalStep`), edge-budget extraction and realization lemmas, strict progress for
non-complete non-null graphs, and single-step spanning-subgraph monotonicity.

## Main declarations

* `nonNeighbors`: vertices distinct from and non-adjacent to `v`.
* `activeVertices`: vertices `v` satisfying `0 < deg_G(v) < n - 1`.
* `addStarEdges`: graph obtained by adding Marcello edges from `v` to `S`.
* `symmEdgesGraph`: symmetric graph determined by an edge-budget map `f : V → Set V`.
* `MarcelloGlobalFrom`, `MarcelloGlobalStep`: one completed global iteration of Definition 1.
* `MarcelloGlobalStep.exists_edgeMap`, `exists_marcelloGlobalStep_of_edgeMap`: edge-budget
  extraction and realization lemmas for global iterations.
* `MarcelloGlobalStep.lt_of_ne_top_of_ne_bot`, `exists_marcelloGlobalStep_of_le`: strict edge
  gain and spanning-subgraph monotonicity.

## Source correspondence

* `def1` (L57--67): `activeVertices`, `addStarEdges`, `MarcelloGlobalFrom`, `MarcelloGlobalStep`.

## Formalization Notes

None in this core definitions module.
-/

public section

namespace Papers.arxiv_2507_02015

open SimpleGraph

section BasicDefs

variable {V : Type*}

/-- The set of non-neighbors of `v` in `H` (vertices `w ≠ v` not adjacent to `v` in `H`). -/
@[expose] def nonNeighbors (H : SimpleGraph V) (v : V) : Set V :=
  {w | w ≠ v ∧ ¬H.Adj v w}

/-- Definitional unfolding of `nonNeighbors`. -/
theorem nonNeighbors_def (H : SimpleGraph V) (v : V) :
    nonNeighbors H v = {w | w ≠ v ∧ ¬H.Adj v w} := rfl

@[simp]
theorem mem_nonNeighbors_iff {H : SimpleGraph V} {v w : V} :
    w ∈ nonNeighbors H v ↔ w ≠ v ∧ ¬H.Adj v w := Iff.rfl

/-- `nonNeighbors H v` is empty if and only if `v` is universal in `H`. -/
@[simp]
theorem nonNeighbors_eq_empty_iff {H : SimpleGraph V} {v : V} :
    nonNeighbors H v = ∅ ↔ H.IsUniversal v := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_nonNeighbors_iff, IsUniversal, not_and,
    not_not]
  exact ⟨fun h w hvw ↦ h w hvw.symm, fun h w hwv ↦ h hwv.symm⟩

/-- Non-neighbors decrease monotonically when edges are added to `H`. -/
theorem nonNeighbors_anti {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) (v : V) :
    nonNeighbors H₂ v ⊆ nonNeighbors H₁ v :=
  fun _ ⟨hne, hna⟩ ↦ ⟨hne, fun h ↦ hna (hle h)⟩

/-- `nonNeighbors` in the complete graph is empty. -/
@[simp]
theorem nonNeighbors_top (v : V) : nonNeighbors (⊤ : SimpleGraph V) v = ∅ := by
  simp

/-- The set of active vertices of `G` in Definition 1: vertices `v` with
`0 < deg_G(v) < |V| - 1`. -/
@[expose] noncomputable def activeVertices (G : SimpleGraph V) : Set V :=
  {v | 0 < (G.neighborSet v).ncard ∧ (G.neighborSet v).ncard < Nat.card V - 1}

/-- Definitional unfolding of `activeVertices`. -/
theorem activeVertices_def (G : SimpleGraph V) :
    activeVertices G =
      {v | 0 < (G.neighborSet v).ncard ∧ (G.neighborSet v).ncard < Nat.card V - 1} := rfl

@[simp]
theorem mem_activeVertices_iff {G : SimpleGraph V} {v : V} :
    v ∈ activeVertices G ↔
      0 < (G.neighborSet v).ncard ∧ (G.neighborSet v).ncard < Nat.card V - 1 := Iff.rfl

/-- A finite simple graph with `[Fintype V]` and decidable adjacency has active vertices iff
`0 < G.degree v < Fintype.card V - 1`. -/
theorem mem_activeVertices_iff_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : v ∈ activeVertices G ↔ 0 < G.degree v ∧ G.degree v < Fintype.card V - 1 := by
  rw [mem_activeVertices_iff, SimpleGraph.ncard_neighborSet, Nat.card_eq_fintype_card]

/-- Graph obtained from `H` by adding edges between `v` and every vertex in `S`. -/
@[expose] def addStarEdges (H : SimpleGraph V) (v : V) (S : Set V) : SimpleGraph V where
  Adj x y := H.Adj x y ∨ x ≠ y ∧ ((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S))
  symm.symm _ _ h := by
    rcases h with h | ⟨hne, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩
    · exact Or.inl (H.adj_symm h)
    · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, hy⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, hx⟩⟩
  loopless.irrefl _ h := by
    rcases h with h | ⟨hne, _⟩
    · exact H.loopless.irrefl _ h
    · exact hne rfl

/-- Adjacency characterization for `addStarEdges`. -/
@[simp]
theorem addStarEdges_adj {H : SimpleGraph V} {v : V} {S : Set V} {x y : V} :
    (addStarEdges H v S).Adj x y ↔
      H.Adj x y ∨ x ≠ y ∧ ((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S)) := Iff.rfl

/-- Adding star edges produces a supergraph of `H`. -/
theorem le_addStarEdges (H : SimpleGraph V) (v : V) (S : Set V) :
    H ≤ addStarEdges H v S :=
  fun _ _ h ↦ Or.inl h

/-- Adding empty star edges leaves `H` unchanged. -/
@[simp]
theorem addStarEdges_empty (H : SimpleGraph V) (v : V) :
    addStarEdges H v ∅ = H := by
  ext x y
  simp

/-- Symmetric graph induced by a set-valued map `f : V → Set V` specifying edges incident to
each vertex `v`. -/
@[expose] def symmEdgesGraph (f : V → Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (y ∈ f x ∨ x ∈ f y)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency characterization for `symmEdgesGraph`. -/
@[simp]
theorem symmEdgesGraph_adj {f : V → Set V} {x y : V} :
    (symmEdgesGraph f).Adj x y ↔ x ≠ y ∧ (y ∈ f x ∨ x ∈ f y) := Iff.rfl

/-- Adding no edges yields the empty graph `⊥`. -/
@[simp]
theorem symmEdgesGraph_empty : symmEdgesGraph (fun _ : V ↦ (∅ : Set V)) = ⊥ := by
  ext x y
  simp

end BasicDefs

section FiniteDefs

variable {V : Type*} [Finite V]

private theorem ncard_compl_singleton (v : V) : ({v}ᶜ : Set V).ncard = Nat.card V - 1 := by
  have h1 := Set.ncard_sdiff_singleton_add_one (a := v) (s := (Set.univ : Set V)) (by simp)
    (Set.toFinite _)
  have h2 : (Set.univ : Set V) \ {v} = {v}ᶜ := by ext x; simp
  rw [h2, Set.ncard_univ] at h1
  omega

/-- A vertex `v` is universal in `H` iff `(H.neighborSet v).ncard = Nat.card V - 1`. -/
theorem isUniversal_iff_ncard_neighborSet (H : SimpleGraph V) (v : V) :
    H.IsUniversal v ↔ (H.neighborSet v).ncard = Nat.card V - 1 := by
  have hsub : H.neighborSet v ⊆ {v}ᶜ := fun _ hw ↦ (H.ne_of_adj hw).symm
  constructor
  · intro hv; rw [hv.neighborSet_eq, ncard_compl_singleton]
  · intro hcard
    rw [← SimpleGraph.neighborSet_eq_compl_singleton]
    exact Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, ncard_compl_singleton])
      (Set.toFinite _)

/-- Membership in `nonNeighbors H v` and `H.neighborSet v` partition `{v}ᶜ`. -/
theorem ncard_nonNeighbors_add_neighborSet (H : SimpleGraph V) (v : V) :
    (nonNeighbors H v).ncard + (H.neighborSet v).ncard = Nat.card V - 1 := by
  have hpart : nonNeighbors H v ∪ H.neighborSet v = {v}ᶜ := by
    ext w
    simp only [Set.mem_union, mem_nonNeighbors_iff, SimpleGraph.mem_neighborSet,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    by_cases hadj : H.Adj v w
    · simp [hadj, hadj.ne.symm]
    · simp [hadj, ne_comm]
  have hdisj : Disjoint (nonNeighbors H v) (H.neighborSet v) := by
    rw [Set.disjoint_left]
    intro _ ⟨_, hna⟩ ha
    exact hna ha
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hpart,
    ncard_compl_singleton]

/-- A vertex `v` is universal in `H` iff `(H.neighborSet v).ncard ≥ Nat.card V - 1`. -/
theorem isUniversal_iff_card_sub_one_le (H : SimpleGraph V) (v : V) :
    H.IsUniversal v ↔ Nat.card V - 1 ≤ (H.neighborSet v).ncard := by
  have hle : (H.neighborSet v).ncard ≤ Nat.card V - 1 := by
    have := ncard_nonNeighbors_add_neighborSet H v; omega
  rw [isUniversal_iff_ncard_neighborSet]
  omega

/-- Active vertices are precisely the non-isolated, non-universal vertices of `G`. -/
theorem mem_activeVertices_iff_not_isIsolated_not_isUniversal (G : SimpleGraph V) (v : V) :
    v ∈ activeVertices G ↔ ¬G.IsIsolated v ∧ ¬G.IsUniversal v := by
  rw [mem_activeVertices_iff, Set.ncard_pos (Set.toFinite _), SimpleGraph.neighborSet_nonempty,
    isUniversal_iff_card_sub_one_le, not_le]

/-- The complete graph has no active vertices. -/
@[simp]
theorem activeVertices_top : activeVertices (⊤ : SimpleGraph V) = ∅ := by
  ext v
  simp only [mem_activeVertices_iff_not_isIsolated_not_isUniversal, IsUniversal.top,
    not_true_eq_false, and_false, Set.mem_empty_iff_false]

/-- The null (edgeless) graph has no active vertices. -/
@[simp]
theorem activeVertices_bot : activeVertices (⊥ : SimpleGraph V) = ∅ := by
  ext v
  simp only [mem_activeVertices_iff_not_isIsolated_not_isUniversal, IsIsolated.bot,
    not_true_eq_false, false_and, Set.mem_empty_iff_false]

/-- A non-complete, non-null finite simple graph has at least one active vertex. -/
theorem activeVertices_nonempty_of_ne_top_of_ne_bot {G : SimpleGraph V}
    (htop : G ≠ ⊤) (hbot : G ≠ ⊥) : (activeVertices G).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hall : ∀ v, G.IsIsolated v ∨ G.IsUniversal v := by
    intro v
    have hv : v ∉ activeVertices G := by simp [h]
    rw [mem_activeVertices_iff_not_isIsolated_not_isUniversal] at hv
    tauto
  have hnontriv : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact htop (Subsingleton.elim _ _)
  have he : ∃ u, ¬G.IsIsolated u := by
    by_contra hbot'
    push Not at hbot'
    exact hbot ((SimpleGraph.eq_bot_iff_isIsolated G).mpr hbot')
  obtain ⟨u, hu⟩ := he
  have huniv : G.IsUniversal u := (hall u).resolve_left hu
  exact htop (SimpleGraph.eq_top_iff_forall_isUniversal.mpr fun w ↦ by
    rcases hall w with hiso | hw
    · exact absurd hiso (huniv.not_isIsolated w)
    · exact hw)

end FiniteDefs

section GlobalStep

variable {V : Type*}

/-- One global iteration of Definition 1 starting from remaining active vertices `X` and
current graph `H` (with degree budgets taken from `G`), resulting in `H'`. -/
inductive MarcelloGlobalFrom (G : SimpleGraph V) : Set V → SimpleGraph V → SimpleGraph V → Prop
  | done {X : Set V} {H : SimpleGraph V}
      (h : H = ⊤ ∨ X = ∅ ∨ ∀ q ∈ X, H.IsUniversal q) : MarcelloGlobalFrom G X H H
  | step {X : Set V} {H H' : SimpleGraph V} (v : V) (hv : v ∈ X)
      (hnot : ∃ q ∈ X, ¬H.IsUniversal q) (S : Set V) (hS_sub : S ⊆ nonNeighbors H v)
      (hS_card : S.ncard = min (G.neighborSet v).ncard (nonNeighbors H v).ncard)
      (hrest : MarcelloGlobalFrom G (X \ {v}) (addStarEdges H v S) H') :
      MarcelloGlobalFrom G X H H'

/-- One completed global iteration of Marcello's completion from `G` to `G'`. -/
@[expose] def MarcelloGlobalStep (G G' : SimpleGraph V) : Prop :=
  MarcelloGlobalFrom G (activeVertices G) G G'

/-- Definitional unfolding of `MarcelloGlobalStep`. -/
theorem marcelloGlobalStep_def (G G' : SimpleGraph V) :
    MarcelloGlobalStep G G' ↔ MarcelloGlobalFrom G (activeVertices G) G G' := Iff.rfl

/-- A global iteration only adds edges (`H ≤ H'`). -/
theorem MarcelloGlobalFrom.le {G : SimpleGraph V} {X : Set V} {H H' : SimpleGraph V}
    (h : MarcelloGlobalFrom G X H H') : H ≤ H' := by
  induction h with
  | done _ => exact le_rfl
  | step _ _ _ _ _ _ _ ih => exact (le_addStarEdges _ _ _).trans ih

/-- Every global iteration yields a spanning supergraph (`G ≤ G'`). -/
theorem MarcelloGlobalStep.le {G G' : SimpleGraph V} (h : MarcelloGlobalStep G G') :
    G ≤ G' :=
  MarcelloGlobalFrom.le h

/-- On the complete graph, the unique global step result is `⊤`. -/
@[simp]
theorem marcelloGlobalStep_top_iff {G' : SimpleGraph V} :
    MarcelloGlobalStep (⊤ : SimpleGraph V) G' ↔ G' = ⊤ := by
  constructor
  · intro h; exact top_le_iff.mp h.le
  · rintro rfl; exact MarcelloGlobalFrom.done (Or.inl rfl)

/-- Every `MarcelloGlobalFrom G X H H'` execution can be witnessed by an explicit edge-budget
map `f : V → Set V` supported on `X`. -/
theorem MarcelloGlobalFrom.exists_edgeMap {G : SimpleGraph V} {X : Set V}
    {H H' : SimpleGraph V} (h : MarcelloGlobalFrom G X H H') :
    ∃ f : V → Set V, (∀ v, (f v).Nonempty → v ∈ X) ∧
      (∀ v, (f v).ncard ≤ (G.neighborSet v).ncard) ∧
      (∀ v w, w ∈ f v → w ≠ v ∧ ¬H.Adj v w) ∧
      H' = H ⊔ symmEdgesGraph f := by
  classical
  induction h with
  | done _ =>
    refine ⟨fun _ ↦ ∅, fun _ ⟨_, hw⟩ ↦ by simp at hw, fun _ ↦ by simp,
      fun _ _ hw ↦ by simp at hw, by simp⟩
  | @step X H H' v hv _ S hS_sub hS_card _ ih =>
    obtain ⟨f₀, hf₀_mem, hf₀_card, hf₀_nonadj, hH'⟩ := ih
    refine ⟨fun u ↦ if u = v then S else f₀ u, ?_, ?_, ?_, ?_⟩
    · intro u hu
      by_cases huv : u = v
      · subst huv; exact hv
      · simp only [huv, ↓reduceIte] at hu; exact (hf₀_mem u hu).1
    · intro u
      by_cases huv : u = v
      · subst huv; simp [hS_card]
      · simp [huv, hf₀_card u]
    · intro u w hw
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte] at hw; exact hS_sub hw
      · simp only [huv, ↓reduceIte] at hw
        have h1 := hf₀_nonadj u w hw
        exact ⟨h1.1, fun hadj ↦ h1.2 ((le_addStarEdges H v S) hadj)⟩
    · rw [hH']
      ext x y
      simp only [SimpleGraph.sup_adj, symmEdgesGraph_adj, addStarEdges_adj]
      constructor
      · rintro ((hxy | ⟨hne, ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩) | ⟨hne, hy | hx⟩)
        · exact Or.inl hxy
        · exact Or.inr ⟨hne, Or.inl (by simp [hy])⟩
        · exact Or.inr ⟨hne, Or.inr (by simp [hx])⟩
        · have hx_ne : x ≠ v := fun hxv ↦ by subst hxv; exact (hf₀_mem x ⟨y, hy⟩).2 rfl
          exact Or.inr ⟨hne, Or.inl (by simp [hx_ne, hy])⟩
        · have hy_ne : y ≠ v := fun hyv ↦ by subst hyv; exact (hf₀_mem y ⟨x, hx⟩).2 rfl
          exact Or.inr ⟨hne, Or.inr (by simp [hy_ne, hx])⟩
      · rintro (hxy | ⟨hne, hy | hx⟩)
        · exact Or.inl (Or.inl hxy)
        · by_cases hxv : x = v
          · subst hxv; simp only [↓reduceIte] at hy
            exact Or.inl (Or.inr ⟨hne, Or.inl ⟨rfl, hy⟩⟩)
          · simp only [hxv, ↓reduceIte] at hy; exact Or.inr ⟨hne, Or.inl hy⟩
        · by_cases hyv : y = v
          · subst hyv; simp only [↓reduceIte] at hx
            exact Or.inl (Or.inr ⟨hne, Or.inr ⟨rfl, hx⟩⟩)
          · simp only [hyv, ↓reduceIte] at hx; exact Or.inr ⟨hne, Or.inr hx⟩

/-- Every global iteration `G → G'` is witnessed by an edge-budget map `f : V → Set V`
supported on `activeVertices G`. -/
theorem MarcelloGlobalStep.exists_edgeMap {G G' : SimpleGraph V}
    (h : MarcelloGlobalStep G G') :
    ∃ f : V → Set V, (∀ v, (f v).Nonempty → v ∈ activeVertices G) ∧
      (∀ v, (f v).ncard ≤ (G.neighborSet v).ncard) ∧
      (∀ v w, w ∈ f v → w ≠ v ∧ ¬G.Adj v w) ∧
      G' = G ⊔ symmEdgesGraph f :=
  MarcelloGlobalFrom.exists_edgeMap h

/-- Multi-step Marcello reachability: `G` can reach `H` in `k` global iterations. -/
inductive MarcelloReachable : SimpleGraph V → ℕ → SimpleGraph V → Prop
  | zero {G : SimpleGraph V} : MarcelloReachable G 0 G
  | succ {k : ℕ} {G G₁ G₂ : SimpleGraph V} (hstep : MarcelloGlobalStep G G₁)
      (hrest : MarcelloReachable G₁ k G₂) : MarcelloReachable G (k + 1) G₂

/-- A Marcello sequence of length `k` completing `G` to `⊤` (`G_0 = G, G_1, ..., G_k = ⊤`). -/
@[expose] def IsMarcelloSequence (G : SimpleGraph V) {k : ℕ}
    (seq : Fin (k + 1) → SimpleGraph V) : Prop :=
  seq 0 = G ∧ (∀ i : Fin k, MarcelloGlobalStep (seq i.castSucc) (seq i.succ)) ∧
    seq (Fin.last k) = ⊤

/-- Unfolding lemma for `IsMarcelloSequence`. -/
theorem isMarcelloSequence_iff {G : SimpleGraph V} {k : ℕ}
    {seq : Fin (k + 1) → SimpleGraph V} :
    IsMarcelloSequence G seq ↔ seq 0 = G ∧
      (∀ i : Fin k, MarcelloGlobalStep (seq i.castSucc) (seq i.succ)) ∧
      seq (Fin.last k) = ⊤ := Iff.rfl

/-- The Marcello number `\varpi(G)`: the minimum number of global iterations
needed to complete `G` to `K_n`, or `⊤` (`∞`) when `G` cannot be completed. -/
@[expose] noncomputable def marcelloNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n : {n : ℕ // MarcelloReachable G n ⊤}, (n.1 : ℕ∞)

/-- Definitional unfolding of `marcelloNumber` as an infimum over reachable completion counts. -/
theorem marcelloNumber_eq_iInf (G : SimpleGraph V) :
    marcelloNumber G = ⨅ n : {n : ℕ // MarcelloReachable G n ⊤}, (n.1 : ℕ∞) := rfl

end GlobalStep

section FiniteStep

variable {V : Type*} [Finite V]

/-- On the null (edgeless) graph, the unique global step result is `⊥`. -/
@[simp]
theorem marcelloGlobalStep_bot_iff {G' : SimpleGraph V} :
    MarcelloGlobalStep (⊥ : SimpleGraph V) G' ↔ G' = ⊥ := by
  constructor
  · intro h
    cases h with
    | done _ => rfl
    | step v hv => simp at hv
  · rintro rfl
    exact MarcelloGlobalFrom.done (Or.inr (Or.inl activeVertices_bot))

/-- Realization of any valid edge-budget map `f : V → Set V` supported on `X` as a
`MarcelloGlobalFrom` completion achieving a supergraph of `H ⊔ symmEdgesGraph f`. -/
theorem exists_marcelloGlobalFrom_of_edgeMap (G : SimpleGraph V) (X : Set V)
    (H : SimpleGraph V) (f : V → Set V) (hf_mem : ∀ v, (f v).Nonempty → v ∈ X)
    (hf_card : ∀ v, (f v).ncard ≤ (G.neighborSet v).ncard) :
    ∃ H', MarcelloGlobalFrom G X H H' ∧ H ⊔ symmEdgesGraph f ≤ H' := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ (X : Set V) (H : SimpleGraph V) (f : V → Set V),
      X.ncard = n → (∀ v, (f v).Nonempty → v ∈ X) →
      (∀ v, (f v).ncard ≤ (G.neighborSet v).ncard) →
      ∃ H', MarcelloGlobalFrom G X H H' ∧ H ⊔ symmEdgesGraph f ≤ H' from
    hgen X.ncard X H f rfl hf_mem hf_card
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X H f hXcard hf_mem hf_card
    by_cases hexit : H = ⊤ ∨ X = ∅ ∨ ∀ q ∈ X, H.IsUniversal q
    · refine ⟨H, MarcelloGlobalFrom.done hexit, sup_le le_rfl ?_⟩
      intro x y hxy
      rcases hxy with ⟨hne, hy | hx⟩
      · have hxX : x ∈ X := hf_mem x ⟨y, hy⟩
        rcases hexit with rfl | rfl | huniv
        · exact SimpleGraph.top_adj x y |>.mpr hne
        · exact False.elim hxX
        · exact huniv x hxX hne
      · have hyX : y ∈ X := hf_mem y ⟨x, hx⟩
        rcases hexit with rfl | rfl | huniv
        · exact SimpleGraph.top_adj x y |>.mpr hne
        · exact False.elim hyX
        · exact (huniv y hyX hne.symm).symm
    · have hnot : ∃ q ∈ X, ¬H.IsUniversal q := by
        push Not at hexit; exact hexit.2.2
      obtain ⟨v, hv, hnv⟩ := hnot
      let need : Set V := f v ∩ nonNeighbors H v
      have hneed_sub : need ⊆ nonNeighbors H v := Set.inter_subset_right
      have hneed_le_deg : need.ncard ≤ (G.neighborSet v).ncard :=
        (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans (hf_card v)
      have hneed_le_non : need.ncard ≤ (nonNeighbors H v).ncard :=
        Set.ncard_le_ncard hneed_sub (Set.toFinite _)
      obtain ⟨S, hneed_S, hS_sub, hS_card⟩ :=
        Set.exists_subsuperset_card_eq hneed_sub (le_min hneed_le_deg hneed_le_non)
          (min_le_right _ _)
      let H₁ := addStarEdges H v S
      let f' : V → Set V := fun u ↦ if u = v then ∅ else f u
      have hlt : (X \ {v}).ncard < n := by
        rw [← hXcard]; exact Set.ncard_sdiff_singleton_lt_of_mem hv (Set.toFinite _)
      have hf'_mem : ∀ u, (f' u).Nonempty → u ∈ X \ {v} := by
        intro u hu
        by_cases huv : u = v
        · subst huv; simp [f'] at hu
        · simp only [f', huv, ↓reduceIte] at hu; exact ⟨hf_mem u hu, huv⟩
      have hf'_card : ∀ u, (f' u).ncard ≤ (G.neighborSet u).ncard := by
        intro u
        by_cases huv : u = v
        · subst huv; simp [f']
        · simp [f', huv, hf_card u]
      obtain ⟨H', hrest, hle'⟩ := ih (X \ {v}).ncard hlt (X \ {v}) H₁ f' rfl hf'_mem hf'_card
      refine ⟨H', MarcelloGlobalFrom.step v hv ⟨v, hv, hnv⟩ S hS_sub hS_card hrest, ?_⟩
      refine le_trans ?_ hle'
      refine sup_le (le_sup_left.trans' (le_addStarEdges H v S)) ?_
      intro x y hxy
      rcases hxy with ⟨hne, hy | hx⟩
      · by_cases hxv : x = v
        · subst hxv
          by_cases hadj : H.Adj x y
          · exact Or.inl (Or.inl hadj)
          · exact Or.inl (Or.inr ⟨hne, Or.inl ⟨rfl, hneed_S ⟨hy, hne.symm, hadj⟩⟩⟩)
        · exact Or.inr ⟨hne, Or.inl (by simp [f', hxv, hy])⟩
      · by_cases hyv : y = v
        · subst hyv
          by_cases hadj : H.Adj x y
          · exact Or.inl (Or.inl hadj)
          · exact Or.inl (Or.inr ⟨hne, Or.inr ⟨rfl, hneed_S ⟨hx, hne, fun h ↦ hadj h.symm⟩⟩⟩)
        · exact Or.inr ⟨hne, Or.inr (by simp [f', hyv, hx])⟩

/-- Realization of any valid edge-budget map `f : V → Set V` supported on `activeVertices G`
as a global iteration `MarcelloGlobalStep G G'` with `G ⊔ symmEdgesGraph f ≤ G'`. -/
theorem exists_marcelloGlobalStep_of_edgeMap (G : SimpleGraph V) (f : V → Set V)
    (hf_mem : ∀ v, (f v).Nonempty → v ∈ activeVertices G)
    (hf_card : ∀ v, (f v).ncard ≤ (G.neighborSet v).ncard) :
    ∃ G', MarcelloGlobalStep G G' ∧ G ⊔ symmEdgesGraph f ≤ G' :=
  exists_marcelloGlobalFrom_of_edgeMap G (activeVertices G) G f hf_mem hf_card

/-- Special case when `G ⊔ symmEdgesGraph f = ⊤`: the global step reaches completeness `⊤`. -/
theorem marcelloGlobalStep_top_of_edgeMap (G : SimpleGraph V) (f : V → Set V)
    (hf_mem : ∀ v, (f v).Nonempty → v ∈ activeVertices G)
    (hf_card : ∀ v, (f v).ncard ≤ (G.neighborSet v).ncard)
    (htop : G ⊔ symmEdgesGraph f = ⊤) :
    MarcelloGlobalStep G ⊤ := by
  obtain ⟨G', hstep, hle⟩ := exists_marcelloGlobalStep_of_edgeMap G f hf_mem hf_card
  rw [htop, top_le_iff] at hle
  rwa [← hle]

/-- Every non-complete, non-null graph strictly gains edges in any global iteration. -/
theorem MarcelloGlobalStep.lt_of_ne_top_of_ne_bot {G G' : SimpleGraph V}
    (htop : G ≠ ⊤) (hbot : G ≠ ⊥) (hstep : MarcelloGlobalStep G G') : G < G' := by
  refine lt_of_le_of_ne hstep.le ?_
  intro heq
  subst heq
  obtain ⟨v, hv⟩ := activeVertices_nonempty_of_ne_top_of_ne_bot htop hbot
  cases hstep with
  | done hexit =>
    rcases hexit with rfl | h_emp | huniv
    · exact htop rfl
    · rw [h_emp] at hv; exact hv
    · exact ((mem_activeVertices_iff_not_isIsolated_not_isUniversal G v).mp hv).2 (huniv v hv)
  | step w hw _ S hS_sub hS_card hrest =>
    have hw' := (mem_activeVertices_iff_not_isIsolated_not_isUniversal G w).mp hw
    have hdeg_pos : 0 < (G.neighborSet w).ncard := by
      rw [Set.ncard_pos (Set.toFinite _), SimpleGraph.neighborSet_nonempty]
      exact hw'.1
    have hnon_pos : 0 < (nonNeighbors G w).ncard := by
      rw [Set.ncard_pos (Set.toFinite _), Set.nonempty_iff_ne_empty, ne_eq,
        nonNeighbors_eq_empty_iff]
      exact hw'.2
    obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hS_card ▸ lt_min hdeg_pos hnon_pos)
    have hu' := hS_sub hu
    exact hu'.2 (hrest.le (Or.inr ⟨hu'.1.symm, Or.inl ⟨rfl, hu⟩⟩))

/-- Global Marcello iteration is monotone along spanning subgraphs (`H ≤ G`). -/
theorem exists_marcelloGlobalStep_of_le {H G H' : SimpleGraph V}
    (hle : H ≤ G) (hstep : MarcelloGlobalStep H H') :
    ∃ G', MarcelloGlobalStep G G' ∧ H' ≤ G' := by
  classical
  obtain ⟨f, hf_mem, hf_card, _, hH'⟩ := hstep.exists_edgeMap
  let f' : V → Set V := fun v ↦ if G.IsUniversal v then ∅ else f v
  have hf'_mem : ∀ v, (f' v).Nonempty → v ∈ activeVertices G := by
    intro v hv
    by_cases huniv : G.IsUniversal v
    · simp [f', huniv] at hv
    · simp only [f', huniv, ↓reduceIte] at hv
      have hvH := (mem_activeVertices_iff_not_isIsolated_not_isUniversal H v).mp (hf_mem v hv)
      rw [mem_activeVertices_iff_not_isIsolated_not_isUniversal]
      exact ⟨fun hiso ↦ hvH.1 fun w hw ↦ hiso w (hle hw), huniv⟩
  have hf'_card : ∀ v, (f' v).ncard ≤ (G.neighborSet v).ncard := by
    intro v
    by_cases huniv : G.IsUniversal v
    · simp [f', huniv]
    · simp only [f', huniv, ↓reduceIte]
      exact (hf_card v).trans (Set.ncard_le_ncard (fun _ hw ↦ hle hw) (Set.toFinite _))
  obtain ⟨G', hGstep, hGle⟩ := exists_marcelloGlobalStep_of_edgeMap G f' hf'_mem hf'_card
  refine ⟨G', hGstep, le_trans ?_ hGle⟩
  rw [hH']
  refine sup_le (hle.trans le_sup_left) ?_
  intro x y hxy
  rcases hxy with ⟨hne, hy | hx⟩
  · by_cases huniv : G.IsUniversal x
    · exact Or.inl (huniv hne)
    · exact Or.inr ⟨hne, Or.inl (by simp [f', huniv, hy])⟩
  · by_cases huniv : G.IsUniversal y
    · exact Or.inl (huniv hne.symm).symm
    · exact Or.inr ⟨hne, Or.inr (by simp [f', huniv, hx])⟩

end FiniteStep

end Papers.arxiv_2507_02015
