module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, Miloš Stojaković, "Criticality for Maker-Breaker domination games with
   predomination", arXiv:2503.11907v1, https://arxiv.org/abs/2503.11907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.PositionalGame.HypergraphMakerBreaker

/-!
# Core Definitions for Maker–Breaker Domination Games with Predomination

Foundational game semantics, closed-neighborhood hypergraph equivalence, and criticality predicates
for `arXiv:2503.11907v1` (*Criticality for Maker-Breaker domination games with predomination* by
Csilla Bujtás, Pakanun Dokyeesun, Sandi Klavžar, and Miloš Stojaković), formalized under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».DominatesOutside`, `Papers.«arxiv-2503.11907».StallerWinsFrom`,
  `Papers.«arxiv-2503.11907».DominatorWinsFrom`, `Papers.«arxiv-2503.11907».StallerWins`,
  `Papers.«arxiv-2503.11907».DominatorWins`: graph-level Maker–Breaker domination game on a
  predominated graph `(G, D)` with Staller moving first.
- `Papers.«arxiv-2503.11907».closedNeighborHypergraph`,
  `Papers.«arxiv-2503.11907».stallerWins_iff_makerWins_closedNeighborHypergraph`,
  `Papers.«arxiv-2503.11907».dominatorWins_iff_breakerWins_closedNeighborHypergraph`:
  predominated closed-neighborhood hypergraph `𝒩(G, D)` (with `𝒩(G) = 𝒩(G, ∅)`) and the
  equivalence between the MBD game on `(G, D)` and the Maker–Breaker game on `𝒩(G, D)`.
- `Papers.«arxiv-2503.11907».IsMBDCritical`, `Papers.«arxiv-2503.11907».IsAtomicMBDCritical`,
  `Papers.«arxiv-2503.11907».IsMBDDominatorCritical`,
  `Papers.«arxiv-2503.11907».not_isMBDCritical_of_ssubset`,
  `Papers.«arxiv-2503.11907».not_isMBDCritical_of_ssuperset`,
  `Papers.«arxiv-2503.11907».exists_isMBDCritical_superset_of_stallerWins`: MBD criticality,
  atomic MBD criticality, MBD Dominator-criticality, and subset/superset/extension properties.

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`):
  - Section 1 (`main.tex:154-181`): MBD game with predomination, `IsMBDCritical`, strict
    subset/superset non-criticality and critical extension (`main.tex:158`), `𝒩(G)` and
    `𝒩(G, D)` (`main.tex:179-181`).
  - `\label{obs:closed-neigh-hg-predomination}` (`main.tex:229-231`): equivalence between the
    MBD game on `(G, D)` and the Maker–Breaker game on `𝒩(G, D)`.
  - `\label{def:atomic-MBD}` (`main.tex:252-254`): `IsAtomicMBDCritical`.
  - `\label{def:D-critical}` (`main.tex:1051-1053`): `IsMBDDominatorCritical`.
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph Hypergraph

/-! ### 1. Predominated Graphs, MBD Game Semantics, and `𝒩(G, D)` Correspondence -/

section MBDGame
variable {V W : Type*}

/-- A vertex set `Dom` dominates all vertices of `G` outside the predominated set `D`. -/
def DominatesOutside (G : SimpleGraph V) (D Dom : Set V) : Prop :=
  ∀ v, v ∉ D → (G.closedNeighborSet v ∩ Dom).Nonempty

lemma dominatesOutside_def (G : SimpleGraph V) (D Dom : Set V) :
    DominatesOutside G D Dom ↔ ∀ v, v ∉ D → (G.closedNeighborSet v ∩ Dom).Nonempty := by rfl

@[simp, grind =] theorem dominatesOutside_iff {G : SimpleGraph V} {D Dom : Set V} :
    DominatesOutside G D Dom ↔ ∀ v, v ∉ D → (G.closedNeighborSet v ∩ Dom).Nonempty := by rfl

/-- Staller has a winning strategy from claimed-vertex state `(S, Dom)` in the Maker–Breaker
domination game on `(G, D)` (claiming an entire closed neighborhood `N_G[v]` for some `v ∉ D`). -/
inductive StallerWinsFrom (G : SimpleGraph V) (D : Set V) : Set V → Set V → Prop where
  | done {S Dom : Set V} {v : V} (hv : v ∉ D) (hsub : G.closedNeighborSet v ⊆ S) :
      StallerWinsFrom G D S Dom
  | now {S Dom : Set V} (u : V) (hu : u ∈ Set.univ \ (S ∪ Dom)) {v : V} (hv : v ∉ D)
      (hsub : G.closedNeighborSet v ⊆ insert u S) : StallerWinsFrom G D S Dom
  | step {S Dom : Set V} (u : V) (hu : u ∈ Set.univ \ (S ∪ Dom))
      (hne : (Set.univ \ (insert u S ∪ Dom)).Nonempty)
      (hWins : ∀ w ∈ Set.univ \ (insert u S ∪ Dom),
        StallerWinsFrom G D (insert u S) (insert w Dom)) :
      StallerWinsFrom G D S Dom

/-- Dominator has a winning strategy from claimed-vertex state `(S, Dom)` in the Maker–Breaker
domination game on `(G, D)` (dominating all vertices outside `D` via unclaimed-or-Dominator
replies). -/
inductive DominatorWinsFrom (G : SimpleGraph V) (D : Set V) : Set V → Set V → Prop where
  | done {S Dom : Set V} (hDom : DominatesOutside G D (Dom \ S)) : DominatorWinsFrom G D S Dom
  | step {S Dom : Set V}
      (hSafe : ∀ v, v ∉ D → ¬ G.closedNeighborSet v ⊆ S)
      (hSafeMove : ∀ u ∈ Set.univ \ (S ∪ Dom), ∀ v, v ∉ D →
        ¬ G.closedNeighborSet v ⊆ insert u S)
      (reply : ∀ u ∈ Set.univ \ (S ∪ Dom), (Set.univ \ (insert u S ∪ Dom)).Nonempty → V)
      (hMem : ∀ (u : V) (hu : u ∈ Set.univ \ (S ∪ Dom))
        (hne : (Set.univ \ (insert u S ∪ Dom)).Nonempty),
        reply u hu hne ∈ Set.univ \ (insert u S ∪ Dom))
      (hNext : ∀ (u : V) (hu : u ∈ Set.univ \ (S ∪ Dom))
        (hne : (Set.univ \ (insert u S ∪ Dom)).Nonempty),
        DominatorWinsFrom G D (insert u S) (insert (reply u hu hne) Dom)) :
      DominatorWinsFrom G D S Dom

/-- Staller wins the Staller-start Maker–Breaker domination game on the predominated graph
`(G, D)`. -/
def StallerWins (G : SimpleGraph V) (D : Set V) : Prop :=
  StallerWinsFrom G D ∅ ∅

lemma stallerWins_def (G : SimpleGraph V) (D : Set V) :
    StallerWins G D ↔ StallerWinsFrom G D ∅ ∅ := by rfl

@[grind =] theorem stallerWins_iff {G : SimpleGraph V} {D : Set V} :
    StallerWins G D ↔ StallerWinsFrom G D ∅ ∅ := by rfl

/-- Dominator wins the Staller-start Maker–Breaker domination game on the predominated graph
`(G, D)`. -/
def DominatorWins (G : SimpleGraph V) (D : Set V) : Prop :=
  DominatorWinsFrom G D ∅ ∅

lemma dominatorWins_def (G : SimpleGraph V) (D : Set V) :
    DominatorWins G D ↔ DominatorWinsFrom G D ∅ ∅ := by rfl

@[grind =] theorem dominatorWins_iff {G : SimpleGraph V} {D : Set V} :
    DominatorWins G D ↔ DominatorWinsFrom G D ∅ ∅ := by rfl

/-- The predominated closed-neighborhood hypergraph `𝒩(G, D)` on vertex set `Set.univ` with
hyperedge family `{N_G[v] | v ∉ D}` (reducing to `𝒩(G)` when `D = ∅`). -/
def closedNeighborHypergraph (G : SimpleGraph V) (D : Set V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e | ∃ v, v ∉ D ∧ G.closedNeighborSet v = e}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma closedNeighborHypergraph_def (G : SimpleGraph V) (D : Set V) :
    closedNeighborHypergraph G D =
      ⟨Set.univ, {e | ∃ v, v ∉ D ∧ G.closedNeighborSet v = e}, fun _ _ ↦ Set.subset_univ _⟩ := by
  rfl

@[simp] theorem closedNeighborHypergraph_vertexSet (G : SimpleGraph V) (D : Set V) :
    V(closedNeighborHypergraph G D) = Set.univ := by rfl

@[simp, grind =] theorem mem_closedNeighborHypergraph_edgeSet_iff {G : SimpleGraph V} {D : Set V}
    {e : Set V} :
    e ∈ E(closedNeighborHypergraph G D) ↔ ∃ v, v ∉ D ∧ G.closedNeighborSet v = e := by rfl

/-- The closed neighborhood `N_G[v]` of any non-predominated vertex `v ∉ D` is a hyperedge of
`𝒩(G, D)`. -/
theorem closedNeighborSet_mem_closedNeighborHypergraph {G : SimpleGraph V} {D : Set V} {v : V}
    (hv : v ∉ D) : G.closedNeighborSet v ∈ E(closedNeighborHypergraph G D) :=
  mem_closedNeighborHypergraph_edgeSet_iff.mpr ⟨v, hv, rfl⟩

/-- Every hyperedge of `𝒩(G, D)` is nonempty since `v ∈ N_G[v]`. -/
theorem hasNonemptyEdges_closedNeighborHypergraph (G : SimpleGraph V) (D : Set V) :
    (closedNeighborHypergraph G D).HasNonemptyEdges := by
  intro e he
  rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
  obtain ⟨v, _, rfl⟩ := he
  exact ⟨v, G.self_mem_closedNeighborSet v⟩

/-- When all vertices of `G` are predominated (`D = Set.univ`), `𝒩(G, Set.univ)` has no
hyperedges. -/
@[simp] theorem closedNeighborHypergraph_univ (G : SimpleGraph V) :
    closedNeighborHypergraph G Set.univ = Hypergraph.trivialOn Set.univ := by
  ext x <;> simp

/-- State-level correspondence between `StallerWinsFrom` on `(G, D)` and `MakerWinsFrom` on
`𝒩(G, D)`. -/
theorem stallerWinsFrom_iff_makerWinsFrom {G : SimpleGraph V} {D S Dom : Set V} :
    StallerWinsFrom G D S Dom ↔ (closedNeighborHypergraph G D).MakerWinsFrom S Dom := by
  constructor
  · intro h; induction h with
    | done hv hsub =>
      exact .done (closedNeighborSet_mem_closedNeighborHypergraph hv) hsub
    | now u hu hv hsub =>
      exact .now u (by simpa using hu) (closedNeighborSet_mem_closedNeighborHypergraph hv) hsub
    | step u hu hne _ ih =>
      exact .step u (by simpa using hu) (by simpa using hne) fun w hw ↦ ih w (by simpa using hw)
  · intro h; induction h with
    | done he hsub =>
      rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
      obtain ⟨v, hv, rfl⟩ := he
      exact .done hv hsub
    | now u hu he hsub =>
      rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
      obtain ⟨v, hv, rfl⟩ := he
      exact .now u (by simpa using hu) hv hsub
    | step u hu hne _ ih =>
      exact .step u (by simpa using hu) (by simpa using hne) fun w hw ↦ ih w (by simpa using hw)

/-- State-level correspondence between `DominatorWinsFrom` on `(G, D)` and `BreakerWinsFrom` on
`𝒩(G, D)`. -/
theorem dominatorWinsFrom_iff_breakerWinsFrom {G : SimpleGraph V} {D S Dom : Set V} :
    DominatorWinsFrom G D S Dom ↔ (closedNeighborHypergraph G D).BreakerWinsFrom S Dom := by
  constructor
  · intro h; induction h with
    | @done S Dom hDom =>
      refine .done fun e he hsub ↦ ?_
      rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
      obtain ⟨v, hv, rfl⟩ := he
      obtain ⟨x, hxN, hxDom, hxS⟩ := hDom v hv
      rcases hsub hxN with hxS' | ⟨_, hxNotDom⟩
      · exact hxS hxS'
      · exact hxNotDom hxDom
    | @step S Dom hSafe hSafeMove reply hMem _ ih =>
      refine .step
        (fun e he ↦ by
          rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
          obtain ⟨v, hv, rfl⟩ := he; exact hSafe v hv)
        (fun u hu e he ↦ by
          rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
          obtain ⟨v, hv, rfl⟩ := he
          exact hSafeMove u (by simpa using hu) v hv)
        (fun u hu hne ↦ reply u (by simpa using hu) (by simpa using hne))
        (fun u hu hne ↦ by simpa using hMem u (by simpa using hu) (by simpa using hne))
        (fun u hu hne ↦ ih u (by simpa using hu) (by simpa using hne))
  · intro h; induction h with
    | @done S Dom hBlock =>
      refine .done fun v hv ↦ ?_
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty] at hEmp
      refine hBlock (G.closedNeighborSet v) (closedNeighborSet_mem_closedNeighborHypergraph hv)
        fun x hxN ↦ ?_
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · refine Or.inr ⟨Set.mem_univ x, fun hxDom ↦ ?_⟩
        have hxMem : x ∈ G.closedNeighborSet v ∩ (Dom \ S) := ⟨hxN, hxDom, hxS⟩
        rw [hEmp] at hxMem; exact hxMem
    | @step S Dom hSafe hSafeMove reply hMem _ ih =>
      refine .step
        (fun v hv ↦ hSafe _ (closedNeighborSet_mem_closedNeighborHypergraph hv))
        (fun u hu v hv ↦ hSafeMove u (by simpa using hu) _
          (closedNeighborSet_mem_closedNeighborHypergraph hv))
        (fun u hu hne ↦ reply u (by simpa using hu) (by simpa using hne))
        (fun u hu hne ↦ by simpa using hMem u (by simpa using hu) (by simpa using hne))
        (fun u hu hne ↦ ih u (by simpa using hu) (by simpa using hne))

/-- Full-board characterization of Dominator wins: when `S ∪ Dom = Set.univ` and `Disjoint S Dom`,
Dominator wins from `(S, Dom)` iff `Dom` dominates all vertices outside `D`. -/
theorem dominatorWinsFrom_iff_dominatesOutside_of_union_eq_univ {G : SimpleGraph V}
    {D S Dom : Set V} (hFull : S ∪ Dom = Set.univ) (hDisj : Disjoint S Dom) :
    DominatorWinsFrom G D S Dom ↔ DominatesOutside G D Dom := by
  rw [dominatorWinsFrom_iff_breakerWinsFrom,
    breakerWinsFrom_iff_isVertexCover_of_subset_union (by simp [hFull]) hDisj,
    isVertexCover_iff, dominatesOutside_iff]
  constructor
  · intro h v hv
    exact h (G.closedNeighborSet v) (closedNeighborSet_mem_closedNeighborHypergraph hv)
  · intro h e he
    rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
    obtain ⟨v, hv, rfl⟩ := he
    exact h v hv

/-- **Closed-neighborhood hypergraph correspondence (Staller)**: Staller wins the MBD game on
`(G, D)` if and only if Maker wins the Maker–Breaker game on `𝒩(G, D)`. -/
theorem stallerWins_iff_makerWins_closedNeighborHypergraph {G : SimpleGraph V} {D : Set V} :
    StallerWins G D ↔ (closedNeighborHypergraph G D).MakerWins := by
  rw [stallerWins_iff, makerWins_iff, stallerWinsFrom_iff_makerWinsFrom]

/-- **Closed-neighborhood hypergraph correspondence (Dominator)**: Dominator wins the MBD game on
`(G, D)` if and only if Breaker wins the Maker–Breaker game on `𝒩(G, D)`. -/
theorem dominatorWins_iff_breakerWins_closedNeighborHypergraph {G : SimpleGraph V} {D : Set V} :
    DominatorWins G D ↔ (closedNeighborHypergraph G D).BreakerWins := by
  rw [dominatorWins_iff, breakerWins_iff, dominatorWinsFrom_iff_breakerWinsFrom]

/-- Staller and Dominator cannot both win on `(G, D)`. -/
theorem StallerWins.not_dominatorWins {G : SimpleGraph V} {D : Set V} (h : StallerWins G D) :
    ¬ DominatorWins G D := by
  rw [stallerWins_iff_makerWins_closedNeighborHypergraph] at h
  rw [dominatorWins_iff_breakerWins_closedNeighborHypergraph]
  exact h.not_breakerWins

/-- On a finite graph `G`, Dominator wins on `(G, D)` if and only if Staller does not win on
`(G, D)`. -/
theorem dominatorWins_iff_not_stallerWins [Finite V] {G : SimpleGraph V} {D : Set V} :
    DominatorWins G D ↔ ¬ StallerWins G D := by
  rw [dominatorWins_iff_breakerWins_closedNeighborHypergraph,
    stallerWins_iff_makerWins_closedNeighborHypergraph]
  exact breakerWins_iff_not_makerWins (Set.toFinite _)

/-- On a finite graph `G`, Staller wins on `(G, D)` if and only if Dominator does not win on
`(G, D)`. -/
theorem stallerWins_iff_not_dominatorWins [Finite V] {G : SimpleGraph V} {D : Set V} :
    StallerWins G D ↔ ¬ DominatorWins G D := by
  rw [stallerWins_iff_makerWins_closedNeighborHypergraph,
    dominatorWins_iff_breakerWins_closedNeighborHypergraph]
  exact makerWins_iff_not_breakerWins (Set.toFinite _)

/-- Dominator always wins when every vertex is predominated (`D = Set.univ`). -/
@[simp] theorem dominatorWins_univ (G : SimpleGraph V) : DominatorWins G Set.univ := by
  rw [dominatorWins_iff_breakerWins_closedNeighborHypergraph, closedNeighborHypergraph_univ]
  exact trivialOn_breakerWins Set.univ

/-- Staller never wins when every vertex is predominated (`D = Set.univ`). -/
@[simp] theorem not_stallerWins_univ (G : SimpleGraph V) : ¬ StallerWins G Set.univ :=
  fun h ↦ h.not_dominatorWins (dominatorWins_univ G)

/-- Shrinking the predominated set `D₁ ⊆ D₂` preserves Staller wins (`StallerWins G D₂ →
StallerWins G D₁`). -/
theorem StallerWins.anti_predominated {G : SimpleGraph V} {D₁ D₂ : Set V} (hD : D₁ ⊆ D₂)
    (h : StallerWins G D₂) : StallerWins G D₁ := by
  rw [stallerWins_iff_makerWins_closedNeighborHypergraph] at h ⊢
  refine MakerWins.mono_isSubhypergraph (H' := closedNeighborHypergraph G D₂) ⟨Set.Subset.rfl, ?_⟩ h
  intro e he
  rw [mem_closedNeighborHypergraph_edgeSet_iff] at he ⊢
  obtain ⟨v, hv, rfl⟩ := he
  exact ⟨v, fun hv₁ ↦ hv (hD hv₁), rfl⟩

/-- Enlarging the predominated set `D₁ ⊆ D₂` on a finite graph preserves Dominator wins. -/
theorem DominatorWins.mono_predominated [Finite V] {G : SimpleGraph V} {D₁ D₂ : Set V}
    (hD : D₁ ⊆ D₂) (h : DominatorWins G D₁) : DominatorWins G D₂ := by
  rw [dominatorWins_iff_not_stallerWins] at h ⊢
  exact fun hS ↦ h (hS.anti_predominated hD)

/-- Graph isomorphisms preserve `closedNeighborHypergraph` via hypergraph image. -/
theorem image_closedNeighborHypergraph_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (D : Set V) :
    (closedNeighborHypergraph G D).image e = closedNeighborHypergraph G' (e '' D) := by
  ext x
  · simp [Hypergraph.image_vertexSet, e.surjective.range_eq]
  · simp only [mem_edgeSet_image, mem_closedNeighborHypergraph_edgeSet_iff]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨e v, fun ⟨u, hu, heq⟩ ↦ hv (e.injective heq ▸ hu),
        (e.image_closedNeighborSet v).symm⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨G.closedNeighborSet (e.symm w), ⟨e.symm w, fun hmem ↦ hw ⟨_, hmem, by simp⟩, rfl⟩,
        ?_⟩
      simpa using e.image_closedNeighborSet (e.symm w)

/-- Graph isomorphisms preserve `StallerWins`. -/
theorem stallerWins_iso_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (D : Set V) :
    StallerWins G' (e '' D) ↔ StallerWins G D := by
  rw [stallerWins_iff_makerWins_closedNeighborHypergraph,
    stallerWins_iff_makerWins_closedNeighborHypergraph, ← image_closedNeighborHypergraph_iso e D]
  exact makerWins_image_iff_of_injOn e.injective.injOn

/-- Graph isomorphisms preserve `DominatorWins`. -/
theorem dominatorWins_iso_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (D : Set V) : DominatorWins G' (e '' D) ↔ DominatorWins G D := by
  rw [dominatorWins_iff_breakerWins_closedNeighborHypergraph,
    dominatorWins_iff_breakerWins_closedNeighborHypergraph,
    ← image_closedNeighborHypergraph_iso e D]
  exact breakerWins_image_iff_of_injOn e.injective.injOn

end MBDGame

/-! ### 2. MBD Critical, Atomic MBD Critical, and MBD Dominator-Critical Predominated Graphs -/

section CriticalityPredicates
variable {V W : Type*}

/-- A predominated graph `(G, D)` is *Maker–Breaker domination game critical* (*MBD critical*) if
Staller wins on `(G, D)` and Dominator wins on `(G, D ∪ {v})` for every `v ∉ D`. -/
def IsMBDCritical (G : SimpleGraph V) (D : Set V) : Prop :=
  StallerWins G D ∧ ∀ v, v ∉ D → DominatorWins G (insert v D)

lemma isMBDCritical_def (G : SimpleGraph V) (D : Set V) :
    IsMBDCritical G D ↔ StallerWins G D ∧ ∀ v, v ∉ D → DominatorWins G (insert v D) := by rfl

@[simp, grind =] theorem isMBDCritical_iff {G : SimpleGraph V} {D : Set V} :
    IsMBDCritical G D ↔ StallerWins G D ∧ ∀ v, v ∉ D → DominatorWins G (insert v D) := by rfl

/-- Graph isomorphisms preserve `IsMBDCritical`. -/
theorem isMBDCritical_iso_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (D : Set V) : IsMBDCritical G' (e '' D) ↔ IsMBDCritical G D := by
  rw [isMBDCritical_iff, isMBDCritical_iff, stallerWins_iso_iff e D]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hw : e v ∉ e '' D := fun ⟨u, hu, heq⟩ ↦ hv (e.injective heq ▸ hu)
    have hDom := h (e v) hw
    rw [← Set.image_insert_eq, dominatorWins_iso_iff e] at hDom
    exact hDom
  · have hv : e.symm w ∉ D := fun hv ↦ hw ⟨e.symm w, hv, by simp⟩
    have hDom := (dominatorWins_iso_iff e (insert (e.symm w) D)).mpr (h (e.symm w) hv)
    simpa [Set.image_insert_eq] using hDom

/-- If `(G, D)` is MBD critical and `D' ⊂ D`, then `(G, D')` is not MBD critical. -/
theorem not_isMBDCritical_of_ssubset {G : SimpleGraph V} {D' D : Set V}
    (hCrit : IsMBDCritical G D) (hSub : D' ⊂ D) : ¬ IsMBDCritical G D' := by
  rw [isMBDCritical_iff] at hCrit
  obtain ⟨hSt, _⟩ := hCrit
  obtain ⟨v, hvD, hvD'⟩ := Set.exists_of_ssubset hSub
  intro hCrit'
  rw [isMBDCritical_iff] at hCrit'
  have hSt' : StallerWins G (insert v D') :=
    hSt.anti_predominated (Set.insert_subset hvD hSub.subset)
  exact hSt'.not_dominatorWins (hCrit'.2 v hvD')

/-- If `(G, D)` is MBD critical and `D ⊂ D''`, then `(G, D'')` is not MBD critical. -/
theorem not_isMBDCritical_of_ssuperset [Finite V] {G : SimpleGraph V} {D D'' : Set V}
    (hCrit : IsMBDCritical G D) (hSup : D ⊂ D'') : ¬ IsMBDCritical G D'' := by
  rw [isMBDCritical_iff] at hCrit
  obtain ⟨_, hDom⟩ := hCrit
  obtain ⟨v, hvD'', hvD⟩ := Set.exists_of_ssubset hSup
  intro hCrit''
  rw [isMBDCritical_iff] at hCrit''
  have hDom'' : DominatorWins G D'' :=
    (hDom v hvD).mono_predominated (Set.insert_subset hvD'' hSup.subset)
  exact hCrit''.1.not_dominatorWins hDom''

/-- On a finite graph `G`, if Staller wins on `(G, D)`, then `D` extends to `D' ⊇ D` such that
`(G, D')` is MBD critical. -/
theorem exists_isMBDCritical_superset_of_stallerWins [Finite V] {G : SimpleGraph V} {D : Set V}
    (hSt : StallerWins G D) : ∃ D', D ⊆ D' ∧ IsMBDCritical G D' := by
  have hFin : {S : Set V | D ⊆ S ∧ StallerWins G S}.Finite := Set.toFinite _
  obtain ⟨D', hMax⟩ := hFin.exists_maximal ⟨D, Set.Subset.rfl, hSt⟩
  refine ⟨D', hMax.prop.1, isMBDCritical_iff.mpr ⟨hMax.prop.2, fun v hv ↦ ?_⟩⟩
  rw [dominatorWins_iff_not_stallerWins]
  intro hStIns
  have hEq := hMax.eq_of_subset ⟨hMax.prop.1.trans (Set.subset_insert v D'), hStIns⟩
    (Set.subset_insert v D')
  exact hv (hEq ▸ Set.mem_insert v D')

/-- A predominated graph `(G, D)` is *atomic MBD critical* if `(G, D)` is MBD critical, `D` is an
independent set in `G`, and no vertex in `D` is isolated in `G`. -/
def IsAtomicMBDCritical (G : SimpleGraph V) (D : Set V) : Prop :=
  IsMBDCritical G D ∧ G.IsIndepSet D ∧ ∀ u ∈ D, ¬ G.IsIsolated u

lemma isAtomicMBDCritical_def (G : SimpleGraph V) (D : Set V) :
    IsAtomicMBDCritical G D ↔ IsMBDCritical G D ∧ G.IsIndepSet D ∧ ∀ u ∈ D, ¬ G.IsIsolated u := by
  rfl

@[simp, grind =] theorem isAtomicMBDCritical_iff {G : SimpleGraph V} {D : Set V} :
    IsAtomicMBDCritical G D ↔ IsMBDCritical G D ∧ G.IsIndepSet D ∧ ∀ u ∈ D, ¬ G.IsIsolated u := by
  rfl

/-- Graph isomorphisms preserve `IsAtomicMBDCritical`. -/
theorem isAtomicMBDCritical_iso_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (D : Set V) : IsAtomicMBDCritical G' (e '' D) ↔ IsAtomicMBDCritical G D := by
  rw [isAtomicMBDCritical_iff, isAtomicMBDCritical_iff, isMBDCritical_iso_iff e D]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise]
    constructor
    · intro h u hu v hv huv hadj
      exact h (Set.mem_image_of_mem e hu) (Set.mem_image_of_mem e hv)
        (fun heq ↦ huv (e.injective heq)) (e.map_rel_iff.mpr hadj)
    · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
      exact h hu hv (fun heq ↦ hne (congrArg e heq)) (e.map_rel_iff.mp hadj)
  · constructor
    · intro h u hu hIso
      refine h (e u) (Set.mem_image_of_mem e hu) fun w hadj ↦ ?_
      obtain ⟨v, rfl⟩ := e.surjective w
      exact hIso v (e.map_rel_iff.mp hadj)
    · rintro h _ ⟨u, hu, rfl⟩ hIso
      refine h u hu fun v hadj ↦ ?_
      exact hIso (e v) (e.map_rel_iff.mpr hadj)

/-- A predominated graph `(G, D)` is *MBD Dominator-critical* if `D` is nonempty, Dominator wins
the Staller-start game on `(G, D)`, and Staller wins on `(G, D \ {v})` for every `v ∈ D`. -/
def IsMBDDominatorCritical (G : SimpleGraph V) (D : Set V) : Prop :=
  D.Nonempty ∧ DominatorWins G D ∧ ∀ v ∈ D, StallerWins G (D \ {v})

lemma isMBDDominatorCritical_def (G : SimpleGraph V) (D : Set V) :
    IsMBDDominatorCritical G D ↔
      D.Nonempty ∧ DominatorWins G D ∧ ∀ v ∈ D, StallerWins G (D \ {v}) := by rfl

@[simp, grind =] theorem isMBDDominatorCritical_iff {G : SimpleGraph V} {D : Set V} :
    IsMBDDominatorCritical G D ↔
      D.Nonempty ∧ DominatorWins G D ∧ ∀ v ∈ D, StallerWins G (D \ {v}) := by rfl

end CriticalityPredicates

end Papers.arxiv_2503_11907
