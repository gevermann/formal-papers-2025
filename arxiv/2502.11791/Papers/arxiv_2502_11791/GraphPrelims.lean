module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, Peter F. Stadler,
   "Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs",
   arXiv:2502.11791, https://arxiv.org/abs/2502.11791. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Twin
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle

/-!
# Undirected Forbidden Configurations, Bicliques, and Digraph Conditions for 2qBMGs

Formalizes the undirected and directed graph preliminaries from Sections 1 and 2 of Korchmaros and
Stadler, *Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs*
(`arXiv:2502.11791`), under standard Lean axioms:

1. **Undirected forbidden configurations and $K \oplus S$ decompositions**:
   `IsPathFree`, `IsCycleFree`, `IsChordalBipartite`, `IsBicliqueSet`,
   `HasBicliqueStablePartition`, `IsKPlusSGraph`, and `IsDominatingBiclique`, together with
   embedding/induced-subgraph inheritance and the `(P_6, C_6)`-free bipartite bridge to chordal
   bipartiteness.
2. **Directed graph neighborhoods, `(N1)`–`(N3)`, orientations, and bitournaments**:
   `IsProperTwoColoring`, `HasN1Config`, `IsN1Free`, `IsBiTransitive`, `HasNestedOutNeighbors`,
   `IsDigraphOrientation`, `IsConsistentOrientation`, `HasDisjointSymmetricPairs`, and
   `IsBitournament`, including the acyclicity theorem for bi-transitive oriented bipartite
   digraphs (and bi-transitive bitournaments).

## Main declarations

- `IsPathFree`, `IsCycleFree`, `IsChordalBipartite`, `IsBicliqueSet`,
  `HasBicliqueStablePartition`, `IsKPlusSGraph`, `IsDominatingBiclique`
- `IsProperTwoColoring`, `HasN1Config`, `IsN1Free`, `IsBiTransitive`, `HasNestedOutNeighbors`,
  `IsDigraphOrientation`, `IsConsistentOrientation`, `HasDisjointSymmetricPairs`, `IsBitournament`,
  `IsBiTransitive.isAcyclic_of_isOriented_isBipartite`, `IsBitournament.isAcyclic`

## Source correspondence

- `\label{pro23112025}` (Section 1): `(N1)` (`IsN1Free`), `(N2)` (`IsBiTransitive`), `(N3)`
  (`HasNestedOutNeighbors`).
- Section 2: undirected `P_n`-freeness, `C_n`-freeness, chordal
  bipartite graphs, bicliques, `K ⊕ S` decompositions, dominating sets, digraph orientations,
  consistent orientations, condition `(*)`, and bitournaments.

## Formalization Notes

- In Proposition 1.1, condition `(N1)` prints `$u \notin N^+(v),\,
  u \notin N^+(v)$`, duplicating the first clause where `$u \notin N^+(v),\, v \notin N^+(u)$`
  is intended (as clarified immediately afterwards by `$u, v$ are independent`). Formalized with
  the symmetric independence hypothesis `¬ D.Adj u v ∧ ¬ D.Adj v u`.
-/

@[expose] public section

namespace Papers.arxiv_2502_11791

/-! ### 1. Undirected Graph Concepts (Paths, Cycles, Chordal Bipartite, Bicliques, K ⊕ S) -/

section UndirectedConcepts

variable {V W : Type*}

/-- An undirected graph `G` is **`P_n`-free** if `SimpleGraph.pathGraph n` does not admit an
induced graph embedding into `G`. -/
def IsPathFree (G : SimpleGraph V) (n : ℕ) : Prop :=
  IsEmpty (SimpleGraph.pathGraph n ↪g G)

/-- Definitional unfolding of `IsPathFree`. -/
lemma isPathFree_def (G : SimpleGraph V) (n : ℕ) :
    IsPathFree G n = IsEmpty (SimpleGraph.pathGraph n ↪g G) := rfl

/-- Logical characterization of `IsPathFree`. -/
@[simp, grind =]
theorem isPathFree_iff {G : SimpleGraph V} {n : ℕ} :
    IsPathFree G n ↔ IsEmpty (SimpleGraph.pathGraph n ↪g G) := Iff.rfl

/-- `IsPathFree` pulls back along any induced graph embedding. -/
theorem IsPathFree.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (hH : IsPathFree H n) (f : G ↪g H) : IsPathFree G n :=
  ⟨fun e ↦ hH.false (f.comp e)⟩

/-- Induced subgraphs of a `P_n`-free graph are `P_n`-free. -/
theorem IsPathFree.induce {G : SimpleGraph V} {n : ℕ} (hG : IsPathFree G n) (S : Set V) :
    IsPathFree (G.induce S) n :=
  hG.of_embedding (SimpleGraph.Embedding.induce S)

/-- Graph isomorphisms preserve and reflect `P_n`-freeness. -/
theorem isPathFree_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (n : ℕ) :
    IsPathFree G n ↔ IsPathFree H n :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Canonical induced embedding `pathGraph m ↪g pathGraph n` for `m ≤ n`. -/
def pathGraphEmbeddingOfLe {m n : ℕ} (h : m ≤ n) :
    SimpleGraph.pathGraph m ↪g SimpleGraph.pathGraph n where
  toFun := Fin.castLE h
  inj' := Fin.castLE_injective h
  map_rel_iff' {i j} := by
    change (SimpleGraph.pathGraph n).Adj (Fin.castLE h i) (Fin.castLE h j) ↔
      (SimpleGraph.pathGraph m).Adj i j
    simp only [SimpleGraph.pathGraph_adj, Fin.val_castLE]

/-- If `m ≤ n` and `G` is `P_m`-free, then `G` is `P_n`-free. -/
theorem IsPathFree.mono {G : SimpleGraph V} {m n : ℕ} (hmn : m ≤ n) (hm : IsPathFree G m) :
    IsPathFree G n :=
  ⟨fun e ↦ hm.false (e.comp (pathGraphEmbeddingOfLe hmn))⟩

/-- An undirected graph `G` is **`C_n`-free** if `SimpleGraph.cycleGraph n` does not admit an
induced graph embedding into `G`. -/
def IsCycleFree (G : SimpleGraph V) (n : ℕ) : Prop :=
  IsEmpty (SimpleGraph.cycleGraph n ↪g G)

/-- Definitional unfolding of `IsCycleFree`. -/
lemma isCycleFree_def (G : SimpleGraph V) (n : ℕ) :
    IsCycleFree G n = IsEmpty (SimpleGraph.cycleGraph n ↪g G) := rfl

/-- Logical characterization of `IsCycleFree`. -/
@[simp, grind =]
theorem isCycleFree_iff {G : SimpleGraph V} {n : ℕ} :
    IsCycleFree G n ↔ IsEmpty (SimpleGraph.cycleGraph n ↪g G) := Iff.rfl

/-- `IsCycleFree G n` is equivalent to `¬ G.HasInducedCycle n`. -/
theorem isCycleFree_iff_not_hasInducedCycle {G : SimpleGraph V} {n : ℕ} :
    IsCycleFree G n ↔ ¬ G.HasInducedCycle n := by
  rw [isCycleFree_iff, SimpleGraph.hasInducedCycle_iff, not_nonempty_iff]

/-- `IsCycleFree` pulls back along any induced graph embedding. -/
theorem IsCycleFree.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (hH : IsCycleFree H n) (f : G ↪g H) : IsCycleFree G n :=
  ⟨fun e ↦ hH.false (f.comp e)⟩

/-- Induced subgraphs of a `C_n`-free graph are `C_n`-free. -/
theorem IsCycleFree.induce {G : SimpleGraph V} {n : ℕ} (hG : IsCycleFree G n) (S : Set V) :
    IsCycleFree (G.induce S) n :=
  hG.of_embedding (SimpleGraph.Embedding.induce S)

/-- Graph isomorphisms preserve and reflect `C_n`-freeness. -/
theorem isCycleFree_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (n : ℕ) :
    IsCycleFree G n ↔ IsCycleFree H n :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Canonical induced embedding `pathGraph 6 ↪g cycleGraph l` for `7 ≤ l`. -/
def pathGraphSixEmbeddingCycleGraph {l : ℕ} (hl : 7 ≤ l) :
    SimpleGraph.pathGraph 6 ↪g SimpleGraph.cycleGraph l where
  toFun := Fin.castLE (by omega)
  inj' := Fin.castLE_injective (by omega)
  map_rel_iff' {i j} := by
    change (SimpleGraph.cycleGraph l).Adj (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) ↔
      (SimpleGraph.pathGraph 6).Adj i j
    rw [SimpleGraph.pathGraph_adj, SimpleGraph.cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    let a : Fin l := Fin.castLE (by omega) i
    let b : Fin l := Fin.castLE (by omega) j
    have ha : a.val = i.val := Fin.val_castLE _ _
    have hb : b.val = j.val := Fin.val_castLE _ _
    change (a - b).val = 1 ∨ (b - a).val = 1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
    rw [Fin.val_sub, Fin.val_sub, ha, hb]
    rcases le_or_gt i.val j.val with hij | hji
    · by_cases heq : i.val = j.val
      · have hmod : (l - j.val + j.val) % l = 0 := by
          have : l - j.val + j.val = l := by omega
          rw [this, Nat.mod_self]
        simp [heq, hmod]
      · have : (l - j.val + i.val) % l = l - (j.val - i.val) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have : (l - i.val + j.val) % l = j.val - i.val := by
          have : l - i.val + j.val = l + (j.val - i.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
    · have : (l - j.val + i.val) % l = i.val - j.val := by
        have : l - j.val + i.val = l + (i.val - j.val) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have : (l - i.val + j.val) % l = l - (i.val - j.val) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      omega

/-- Every `P_6`-free graph is `C_l`-free for every `l ≥ 7`. -/
theorem IsPathFree.isCycleFree_of_seven_le {G : SimpleGraph V} (hP6 : IsPathFree G 6)
    {l : ℕ} (hl : 7 ≤ l) : IsCycleFree G l :=
  ⟨fun e ↦ hP6.false (e.comp (pathGraphSixEmbeddingCycleGraph hl))⟩

/-- A simple graph `G` is **chordal bipartite** if it is bipartite and contains no induced cycle
of length at least `6`. -/
def IsChordalBipartite (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∧ ∀ l : ℕ, 6 ≤ l → IsCycleFree G l

/-- Definitional unfolding of `IsChordalBipartite`. -/
lemma isChordalBipartite_def (G : SimpleGraph V) :
    IsChordalBipartite G = (G.IsBipartite ∧ ∀ l : ℕ, 6 ≤ l → IsCycleFree G l) := rfl

/-- Logical characterization of `IsChordalBipartite`. -/
@[simp, grind =]
theorem isChordalBipartite_iff {G : SimpleGraph V} :
    IsChordalBipartite G ↔ G.IsBipartite ∧ ∀ l : ℕ, 6 ≤ l → IsCycleFree G l := Iff.rfl

/-- Chordal bipartiteness pulls back along any induced graph embedding. -/
theorem IsChordalBipartite.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : IsChordalBipartite H) (f : G ↪g H) : IsChordalBipartite G :=
  ⟨hH.1.of_hom f.toHom, fun l hl ↦ (hH.2 l hl).of_embedding f⟩

/-- Induced subgraphs of a chordal bipartite graph are chordal bipartite. -/
theorem IsChordalBipartite.induce {G : SimpleGraph V} (hG : IsChordalBipartite G) (S : Set V) :
    IsChordalBipartite (G.induce S) :=
  hG.of_embedding (SimpleGraph.Embedding.induce S)

/-- Graph isomorphisms preserve and reflect chordal bipartiteness. -/
theorem isChordalBipartite_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsChordalBipartite G ↔ IsChordalBipartite H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Any bipartite `(P_6, C_6)`-free graph is chordal bipartite. -/
theorem isChordalBipartite_of_isBipartite_of_isPathFree_six_of_isCycleFree_six
    {G : SimpleGraph V} (hbip : G.IsBipartite) (hP6 : IsPathFree G 6) (hC6 : IsCycleFree G 6) :
    IsChordalBipartite G := by
  refine ⟨hbip, fun l hl ↦ ?_⟩
  rcases eq_or_lt_of_le hl with rfl | hgt
  · exact hC6
  · exact hP6.isCycleFree_of_seven_le hgt

/-- A subset `K ⊆ V` is a **biclique** in `G` if `K` partitions into two nonempty disjoint parts
`A, B` such that two vertices of `K` are adjacent in `G` iff they belong to opposite parts. -/
def IsBicliqueSet (G : SimpleGraph V) (K : Set V) : Prop :=
  ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = K ∧
    ∀ x ∈ K, ∀ y ∈ K, G.Adj x y ↔ (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)

/-- Definitional unfolding of `IsBicliqueSet`. -/
lemma isBicliqueSet_def (G : SimpleGraph V) (K : Set V) :
    IsBicliqueSet G K =
      (∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = K ∧
        ∀ x ∈ K, ∀ y ∈ K, G.Adj x y ↔ (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) := rfl

/-- Logical characterization of `IsBicliqueSet`. -/
@[simp, grind =]
theorem isBicliqueSet_iff {G : SimpleGraph V} {K : Set V} :
    IsBicliqueSet G K ↔
      ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = K ∧
        ∀ x ∈ K, ∀ y ∈ K, G.Adj x y ↔ (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) := Iff.rfl

/-- Every biclique set is nonempty. -/
theorem IsBicliqueSet.nonempty {G : SimpleGraph V} {K : Set V} (hK : IsBicliqueSet G K) :
    K.Nonempty := by
  rcases hK with ⟨A, _, ⟨a, ha⟩, _, _, rfl, _⟩
  exact ⟨a, .inl ha⟩

/-- Every biclique induces a bipartite subgraph. -/
theorem IsBicliqueSet.isBipartite_induce {G : SimpleGraph V} {K : Set V} (hK : IsBicliqueSet G K) :
    (G.induce K).IsBipartite := by
  rcases hK with ⟨A, B, -, -, hdisj, -, hadj⟩
  refine SimpleGraph.IsBipartiteWith.isBipartite
    ⟨hdisj.preimage Subtype.val, fun u v huv ↦ (hadj u.1 u.2 v.1 v.2).mp huv⟩

/-- Graph isomorphisms preserve and reflect biclique sets under direct image. -/
theorem isBicliqueSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (K : Set V) : IsBicliqueSet H (e '' K) ↔ IsBicliqueSet G K := by
  constructor
  · rintro ⟨A, B, hA, hB, hdisj, hunion, hadj⟩
    refine ⟨e ⁻¹' A, e ⁻¹' B, ?_, ?_, hdisj.preimage e, ?_, fun x hx y hy ↦ ?_⟩
    · obtain ⟨a, ha⟩ := hA
      have haK : a ∈ e '' K := hunion ▸ .inl ha
      obtain ⟨x, _, rfl⟩ := haK
      exact ⟨x, ha⟩
    · obtain ⟨b, hb⟩ := hB
      have hbK : b ∈ e '' K := hunion ▸ .inr hb
      obtain ⟨y, _, rfl⟩ := hbK
      exact ⟨y, hb⟩
    · ext x
      simp only [Set.mem_union, Set.mem_preimage]
      constructor
      · intro hx
        have hex : e x ∈ A ∪ B := hx
        rw [hunion] at hex
        obtain ⟨y, hyK, hy⟩ := hex
        exact e.injective hy ▸ hyK
      · intro hx
        have hex : e x ∈ e '' K := ⟨x, hx, rfl⟩
        rwa [← hunion] at hex
    · rw [← e.map_adj_iff]
      exact hadj (e x) ⟨x, hx, rfl⟩ (e y) ⟨y, hy, rfl⟩
  · rintro ⟨A, B, hA, hB, hdisj, hunion, hadj⟩
    refine ⟨e '' A, e '' B, hA.image e, hB.image e,
      Set.disjoint_image_of_injective e.injective hdisj,
      by rw [← Set.image_union, hunion], fun x hx y hy ↦ ?_⟩
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    rw [e.map_adj_iff, hadj x₀ hx₀ y₀ hy₀]
    simp only [Set.mem_image, e.injective.eq_iff, exists_eq_right]

/-- A `K ⊕ S` decomposition of `G`: a partition of `V` into a biclique `K` and an independent
(stable) set `S`. -/
def HasBicliqueStablePartition (G : SimpleGraph V) (K S : Set V) : Prop :=
  Disjoint K S ∧ K ∪ S = Set.univ ∧ IsBicliqueSet G K ∧ G.IsIndepSet S

/-- Definitional unfolding of `HasBicliqueStablePartition`. -/
lemma hasBicliqueStablePartition_def (G : SimpleGraph V) (K S : Set V) :
    HasBicliqueStablePartition G K S =
      (Disjoint K S ∧ K ∪ S = Set.univ ∧ IsBicliqueSet G K ∧ G.IsIndepSet S) := rfl

/-- Logical characterization of `HasBicliqueStablePartition`. -/
@[simp, grind =]
theorem hasBicliqueStablePartition_iff {G : SimpleGraph V} {K S : Set V} :
    HasBicliqueStablePartition G K S ↔
      Disjoint K S ∧ K ∪ S = Set.univ ∧ IsBicliqueSet G K ∧ G.IsIndepSet S := Iff.rfl

/-- An undirected bipartite graph `G` is of type **`K ⊕ S`** if either `G` contains an isolated
vertex or `V` admits a partition `K ∪ S` into a biclique `K` and a stable set `S`. -/
def IsKPlusSGraph (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∧ ((∃ v : V, G.neighborSet v = ∅) ∨ ∃ K S : Set V, HasBicliqueStablePartition G K S)

/-- Definitional unfolding of `IsKPlusSGraph`. -/
lemma isKPlusSGraph_def (G : SimpleGraph V) :
    IsKPlusSGraph G =
      (G.IsBipartite ∧
        ((∃ v : V, G.neighborSet v = ∅) ∨ ∃ K S : Set V, HasBicliqueStablePartition G K S)) := rfl

/-- Logical characterization of `IsKPlusSGraph`. -/
@[simp, grind =]
theorem isKPlusSGraph_iff {G : SimpleGraph V} :
    IsKPlusSGraph G ↔
      G.IsBipartite ∧
        ((∃ v : V, G.neighborSet v = ∅) ∨ ∃ K S : Set V, HasBicliqueStablePartition G K S) :=
  Iff.rfl

/-- A subset `K ⊆ V` is a **dominating biclique** of `G` if `K` is both a biclique and a
dominating set of `G`. -/
def IsDominatingBiclique (G : SimpleGraph V) (K : Set V) : Prop :=
  IsBicliqueSet G K ∧ G.IsDominatingSet K

/-- Definitional unfolding of `IsDominatingBiclique`. -/
lemma isDominatingBiclique_def (G : SimpleGraph V) (K : Set V) :
    IsDominatingBiclique G K = (IsBicliqueSet G K ∧ G.IsDominatingSet K) := rfl

/-- Logical characterization of `IsDominatingBiclique`. -/
@[simp, grind =]
theorem isDominatingBiclique_iff {G : SimpleGraph V} {K : Set V} :
    IsDominatingBiclique G K ↔ IsBicliqueSet G K ∧ G.IsDominatingSet K := Iff.rfl

end UndirectedConcepts

/-! ### 2. Digraph Neighborhoods, `(N1)`–`(N3)`, Orientations, and Bitournaments -/

section DigraphConditions

variable {V W : Type*}

/-- A Boolean vertex coloring `σ : V → Bool` of a digraph `D` is **proper** if adjacent vertices
receive distinct colors. -/
def IsProperTwoColoring (D : Digraph V) (σ : V → Bool) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → σ u ≠ σ v

/-- Definitional unfolding of `IsProperTwoColoring`. -/
lemma isProperTwoColoring_def (D : Digraph V) (σ : V → Bool) :
    IsProperTwoColoring D σ = ∀ ⦃u v : V⦄, D.Adj u v → σ u ≠ σ v := rfl

/-- Logical characterization of `IsProperTwoColoring`. -/
@[simp, grind =]
theorem isProperTwoColoring_iff {D : Digraph V} {σ : V → Bool} :
    IsProperTwoColoring D σ ↔ ∀ ⦃u v : V⦄, D.Adj u v → σ u ≠ σ v := Iff.rfl

/-- Every digraph admitting a proper two-coloring is loopless. -/
theorem IsProperTwoColoring.isLoopless {D : Digraph V} {σ : V → Bool}
    (hσ : IsProperTwoColoring D σ) : D.IsLoopless :=
  fun _ hvv ↦ hσ hvv rfl

/-- Every digraph admitting a proper two-coloring has bipartite inclusive underlying simple graph.
-/
theorem IsProperTwoColoring.isBipartite {D : Digraph V} {σ : V → Bool}
    (hσ : IsProperTwoColoring D σ) : D.toSimpleGraphInclusive.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if σ v then 1 else 0) fun {u v} huv heq ↦ ?_⟩
  rcases huv with ⟨_, huv | hvu⟩
  · have hne := hσ huv
    cases hu : σ u <;> cases hv : σ v <;> simp_all
  · have hne := hσ hvu
    cases hu : σ u <;> cases hv : σ v <;> simp_all

/-- Induced subdigraphs inherit proper two-colorings. -/
theorem IsProperTwoColoring.induce {D : Digraph V} {σ : V → Bool}
    (hσ : IsProperTwoColoring D σ) (S : Set V) :
    IsProperTwoColoring (D.induce S) (σ ∘ Subtype.val) :=
  fun _ _ huv ↦ hσ (Digraph.induce_adj.mp huv)

/-- A digraph admits a proper two-coloring iff it is loopless and its underlying undirected graph
is bipartite. -/
theorem exists_isProperTwoColoring_iff {D : Digraph V} :
    (∃ σ : V → Bool, IsProperTwoColoring D σ) ↔
      D.IsLoopless ∧ D.toSimpleGraphInclusive.IsBipartite := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨hσ.isLoopless, hσ.isBipartite⟩, fun ⟨hloop, ⟨c⟩⟩ ↦ ?_⟩
  refine ⟨fun v ↦ decide (c v = 0), fun u v huv heq ↦ ?_⟩
  have hne : u ≠ v := hloop.ne_of_adj huv
  have hadj : D.toSimpleGraphInclusive.Adj u v := ⟨hne, .inl huv⟩
  have hc : c u ≠ c v := c.valid hadj
  have h01 : ∀ x : V, c x = 0 ∨ c x = 1 := fun x ↦ by omega
  rcases h01 u with hu | hu <;> rcases h01 v with hv | hv <;> simp_all

/-- An `(N1)`-configuration `[u, t, w, v]` in `D`: four pairwise distinct vertices with `u, v`
independent in `D` and directed arcs `u → t`, `v → w`, and `t → w`. -/
def HasN1Config (D : Digraph V) (u t w v : V) : Prop :=
  [u, t, w, v].Nodup ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u ∧ D.Adj u t ∧ D.Adj v w ∧ D.Adj t w

/-- Definitional unfolding of `HasN1Config`. -/
lemma hasN1Config_def (D : Digraph V) (u t w v : V) :
    HasN1Config D u t w v =
      ([u, t, w, v].Nodup ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u ∧ D.Adj u t ∧ D.Adj v w ∧ D.Adj t w) := rfl

/-- Logical characterization of `HasN1Config`. -/
@[simp, grind =]
theorem hasN1Config_iff {D : Digraph V} {u t w v : V} :
    HasN1Config D u t w v ↔
      [u, t, w, v].Nodup ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u ∧ D.Adj u t ∧ D.Adj v w ∧ D.Adj t w :=
  Iff.rfl

/-- Condition `(N1)`: for any distinct independent vertices `u, v` (`¬ D.Adj u v`, `¬ D.Adj v u`),
`N^+(u) ∩ N^+(N^+(v)) = ∅` and `N^+(v) ∩ N^+(N^+(u)) = ∅`. -/
def IsN1Free (D : Digraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ D.Adj u v → ¬ D.Adj v u →
    Disjoint (D.outNeighborSet u) (⋃ t ∈ D.outNeighborSet v, D.outNeighborSet t) ∧
      Disjoint (D.outNeighborSet v) (⋃ t ∈ D.outNeighborSet u, D.outNeighborSet t)

/-- Definitional unfolding of `IsN1Free`. -/
lemma isN1Free_def (D : Digraph V) :
    IsN1Free D =
      (∀ ⦃u v : V⦄, u ≠ v → ¬ D.Adj u v → ¬ D.Adj v u →
        Disjoint (D.outNeighborSet u) (⋃ t ∈ D.outNeighborSet v, D.outNeighborSet t) ∧
          Disjoint (D.outNeighborSet v) (⋃ t ∈ D.outNeighborSet u, D.outNeighborSet t)) := rfl

/-- Logical characterization of `IsN1Free`. -/
theorem isN1Free_iff {D : Digraph V} :
    IsN1Free D ↔
      ∀ ⦃u v : V⦄, u ≠ v → ¬ D.Adj u v → ¬ D.Adj v u →
        Disjoint (D.outNeighborSet u) (⋃ t ∈ D.outNeighborSet v, D.outNeighborSet t) ∧
          Disjoint (D.outNeighborSet v) (⋃ t ∈ D.outNeighborSet u, D.outNeighborSet t) :=
  Iff.rfl

/-- An `(N1)`-free digraph contains no `(N1)`-configuration `[u, t, w, v]`. -/
theorem IsN1Free.not_hasN1Config {D : Digraph V} (h : IsN1Free D) {u t w v : V} :
    ¬ HasN1Config D u t w v := by
  rintro ⟨hnodup, huv, hvu, hut, hvw, htw⟩
  have huv_ne : u ≠ v := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
    exact hnodup.1.2.2.1
  have hdisj := (h huv_ne huv hvu).2
  refine Set.disjoint_left.mp hdisj hvw ?_
  exact Set.mem_iUnion₂.mpr ⟨t, hut, htw⟩

/-- On a loopless digraph, `(N1)` is equivalent to having no `(N1)`-configuration `[u, t, w, v]`.
-/
theorem isN1Free_iff_not_hasN1Config_of_isLoopless {D : Digraph V} (hloop : D.IsLoopless) :
    IsN1Free D ↔ ∀ u t w v : V, ¬ HasN1Config D u t w v := by
  refine ⟨fun h u t w v ↦ h.not_hasN1Config, fun h u v huv_ne huv hvu ↦ ?_⟩
  have aux : ∀ ⦃a b : V⦄, a ≠ b → ¬ D.Adj a b → ¬ D.Adj b a →
      Disjoint (D.outNeighborSet b) (⋃ t ∈ D.outNeighborSet a, D.outNeighborSet t) := by
    intro a b hab_ne hab hba
    rw [Set.disjoint_left]
    intro w hbw hw2
    simp only [Set.mem_iUnion, Digraph.mem_outNeighborSet_iff] at hw2
    obtain ⟨t, hat, htw⟩ := hw2
    have hnodup : [a, t, w, b].Nodup := by
      have hat_ne : a ≠ t := hloop.ne_of_adj hat
      have htw_ne : t ≠ w := hloop.ne_of_adj htw
      have hbw_ne : b ≠ w := hloop.ne_of_adj hbw
      have haw_ne : a ≠ w := fun heq ↦ hba (heq ▸ hbw)
      have htb_ne : t ≠ b := fun heq ↦ hab (heq ▸ hat)
      simp [hat_ne, haw_ne, hab_ne, htw_ne, htb_ne, hbw_ne.symm]
    exact h a t w b ⟨hnodup, hab, hba, hat, hbw, htw⟩
  exact ⟨aux huv_ne.symm hvu huv, aux huv_ne huv hvu⟩

/-- Induced subdigraphs of an `(N1)`-free digraph are `(N1)`-free. -/
theorem IsN1Free.induce {D : Digraph V} (h : IsN1Free D) (S : Set V) :
    IsN1Free (D.induce S) := by
  intro u v huv_ne huv hvu
  have h1 := h (Subtype.coe_ne_coe.mpr huv_ne)
    (fun hadj ↦ huv (Digraph.induce_adj.mpr hadj))
    (fun hadj ↦ hvu (Digraph.induce_adj.mpr hadj))
  refine ⟨Set.disjoint_left.mpr fun w hw1 hw2 ↦ ?_, Set.disjoint_left.mpr fun w hw1 hw2 ↦ ?_⟩
  · simp only [Set.mem_iUnion, Digraph.mem_outNeighborSet_iff, Digraph.induce_adj] at hw1 hw2
    obtain ⟨t, hvt, htw⟩ := hw2
    exact Set.disjoint_left.mp h1.1 hw1 (Set.mem_iUnion₂.mpr ⟨t.1, hvt, htw⟩)
  · simp only [Set.mem_iUnion, Digraph.mem_outNeighborSet_iff, Digraph.induce_adj] at hw1 hw2
    obtain ⟨t, hut, htw⟩ := hw2
    exact Set.disjoint_left.mp h1.2 hw1 (Set.mem_iUnion₂.mpr ⟨t.1, hut, htw⟩)

private lemma isN1Free_of_iso_imp {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (hD : IsN1Free D) : IsN1Free E := by
  intro u v huv_ne huv hvu
  obtain ⟨u', rfl⟩ := φ.surjective u
  obtain ⟨v', rfl⟩ := φ.surjective v
  have h1 := hD (fun h ↦ huv_ne (congrArg φ h)) (fun h ↦ huv (φ.map_rel_iff.mpr h))
    (fun h ↦ hvu (φ.map_rel_iff.mpr h))
  refine ⟨Set.disjoint_left.mpr fun w hw1 hw2 ↦ ?_, Set.disjoint_left.mpr fun w hw1 hw2 ↦ ?_⟩
  · obtain ⟨w', rfl⟩ := φ.surjective w
    simp only [Set.mem_iUnion, Digraph.mem_outNeighborSet_iff] at hw1 hw2
    obtain ⟨t, hvt, htw⟩ := hw2
    obtain ⟨t', rfl⟩ := φ.surjective t
    exact Set.disjoint_left.mp h1.1 (φ.map_rel_iff.mp hw1)
      (Set.mem_iUnion₂.mpr ⟨t', φ.map_rel_iff.mp hvt, φ.map_rel_iff.mp htw⟩)
  · obtain ⟨w', rfl⟩ := φ.surjective w
    simp only [Set.mem_iUnion, Digraph.mem_outNeighborSet_iff] at hw1 hw2
    obtain ⟨t, hut, htw⟩ := hw2
    obtain ⟨t', rfl⟩ := φ.surjective t
    exact Set.disjoint_left.mp h1.2 (φ.map_rel_iff.mp hw1)
      (Set.mem_iUnion₂.mpr ⟨t', φ.map_rel_iff.mp hut, φ.map_rel_iff.mp htw⟩)

/-- Digraph isomorphisms preserve and reflect condition `(N1)`. -/
theorem isN1Free_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsN1Free D ↔ IsN1Free E :=
  ⟨isN1Free_of_iso_imp φ, isN1Free_of_iso_imp φ.symm⟩

/-- Condition `(N2)` (**bi-transitivity**): `N^+(N^+(N^+(u))) ⊆ N^+(u)` for every vertex `u`. -/
def IsBiTransitive (D : Digraph V) : Prop :=
  ∀ ⦃u : V⦄, (⋃ w ∈ (⋃ v ∈ D.outNeighborSet u, D.outNeighborSet v), D.outNeighborSet w) ⊆
    D.outNeighborSet u

/-- Definitional unfolding of `IsBiTransitive`. -/
lemma isBiTransitive_def (D : Digraph V) :
    IsBiTransitive D =
      (∀ ⦃u : V⦄, (⋃ w ∈ (⋃ v ∈ D.outNeighborSet u, D.outNeighborSet v), D.outNeighborSet w) ⊆
        D.outNeighborSet u) := rfl

/-- Elementwise characterization of `IsBiTransitive`: length-`3` directed walks collapse to a
single arc. -/
theorem isBiTransitive_iff {D : Digraph V} :
    IsBiTransitive D ↔ ∀ ⦃u v w t : V⦄, D.Adj u v → D.Adj v w → D.Adj w t → D.Adj u t := by
  constructor
  · intro h u v w t huv hvw hwt
    exact h (Set.mem_iUnion₂.mpr ⟨w, Set.mem_iUnion₂.mpr ⟨v, huv, hvw⟩, hwt⟩)
  · intro h u t ht
    simp only [Set.mem_iUnion, Digraph.mem_outNeighborSet_iff] at ht
    obtain ⟨w, ⟨v, huv, hvw⟩, hwt⟩ := ht
    exact h huv hvw hwt

/-- Extracting a shortcut arc from a length-`3` directed walk in a bi-transitive digraph. -/
theorem IsBiTransitive.adj_of_path3 {D : Digraph V} (h : IsBiTransitive D) {u v w t : V}
    (huv : D.Adj u v) (hvw : D.Adj v w) (hwt : D.Adj w t) : D.Adj u t :=
  isBiTransitive_iff.mp h huv hvw hwt

/-- Induced subdigraphs of a bi-transitive digraph are bi-transitive. -/
theorem IsBiTransitive.induce {D : Digraph V} (h : IsBiTransitive D) (S : Set V) :
    IsBiTransitive (D.induce S) :=
  isBiTransitive_iff.mpr fun _ _ _ _ huv hvw hwt ↦
    Digraph.induce_adj.mpr
      (h.adj_of_path3 (Digraph.induce_adj.mp huv) (Digraph.induce_adj.mp hvw)
        (Digraph.induce_adj.mp hwt))

/-- Digraph isomorphisms preserve and reflect bi-transitivity. -/
theorem isBiTransitive_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsBiTransitive D ↔ IsBiTransitive E := by
  simp_rw [isBiTransitive_iff]
  constructor
  · intro h u v w t huv hvw hwt
    obtain ⟨u', rfl⟩ := φ.surjective u; obtain ⟨v', rfl⟩ := φ.surjective v
    obtain ⟨w', rfl⟩ := φ.surjective w; obtain ⟨t', rfl⟩ := φ.surjective t
    exact φ.map_rel_iff.mpr (h (φ.map_rel_iff.mp huv) (φ.map_rel_iff.mp hvw)
      (φ.map_rel_iff.mp hwt))
  · intro h u v w t huv hvw hwt
    exact φ.map_rel_iff.mp (h (φ.map_rel_iff.mpr huv) (φ.map_rel_iff.mpr hvw)
      (φ.map_rel_iff.mpr hwt))

/-- Condition `(N3)`: for distinct vertices `u ≠ v`, if `N^+(u) ∩ N^+(v)` is nonempty then
`N^+(u) ⊆ N^+(v)` or `N^+(v) ⊆ N^+(u)`. -/
def HasNestedOutNeighbors (D : Digraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty →
    D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u

/-- Definitional unfolding of `HasNestedOutNeighbors`. -/
lemma hasNestedOutNeighbors_def (D : Digraph V) :
    HasNestedOutNeighbors D =
      (∀ ⦃u v : V⦄, u ≠ v → (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty →
        D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u) := rfl

/-- Dropping the distinctness hypothesis `u ≠ v` in `HasNestedOutNeighbors`. -/
theorem HasNestedOutNeighbors.subset_or_subset {D : Digraph V} (h : HasNestedOutNeighbors D)
    {u v : V} (hne : (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty) :
    D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u := by
  by_cases heq : u = v
  · subst heq; exact .inl Set.Subset.rfl
  · exact h heq hne

/-- Characterization of `HasNestedOutNeighbors` without requiring `u ≠ v`. -/
theorem hasNestedOutNeighbors_iff {D : Digraph V} :
    HasNestedOutNeighbors D ↔
      ∀ ⦃u v : V⦄, (D.outNeighborSet u ∩ D.outNeighborSet v).Nonempty →
        D.outNeighborSet u ⊆ D.outNeighborSet v ∨ D.outNeighborSet v ⊆ D.outNeighborSet u :=
  ⟨fun h _ _ hne ↦ h.subset_or_subset hne, fun h _ _ _ hne ↦ h hne⟩

/-- Induced subdigraphs preserve `HasNestedOutNeighbors`. -/
theorem HasNestedOutNeighbors.induce {D : Digraph V} (h : HasNestedOutNeighbors D) (S : Set V) :
    HasNestedOutNeighbors (D.induce S) := by
  intro u v huv_ne ⟨w, hw1, hw2⟩
  have hw1' : w.1 ∈ D.outNeighborSet u.1 := Digraph.induce_adj.mp hw1
  have hw2' : w.1 ∈ D.outNeighborSet v.1 := Digraph.induce_adj.mp hw2
  rcases h (Subtype.coe_ne_coe.mpr huv_ne) ⟨w.1, hw1', hw2'⟩ with hsub | hsub
  · exact .inl fun z hz ↦ Digraph.induce_adj.mpr (hsub (Digraph.induce_adj.mp hz))
  · exact .inr fun z hz ↦ Digraph.induce_adj.mpr (hsub (Digraph.induce_adj.mp hz))

private lemma hasNestedOutNeighbors_of_iso_imp {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (hD : HasNestedOutNeighbors D) : HasNestedOutNeighbors E := by
  intro u v huv_ne ⟨w, hw1, hw2⟩
  obtain ⟨u', rfl⟩ := φ.surjective u
  obtain ⟨v', rfl⟩ := φ.surjective v
  obtain ⟨w', rfl⟩ := φ.surjective w
  have huv' : u' ≠ v' := fun h ↦ huv_ne (congrArg φ h)
  rcases hD huv' ⟨w', φ.map_rel_iff.mp hw1, φ.map_rel_iff.mp hw2⟩ with hsub | hsub
  · exact .inl fun z hz ↦ by
      obtain ⟨z', rfl⟩ := φ.surjective z
      exact φ.map_rel_iff.mpr (hsub (φ.map_rel_iff.mp hz))
  · exact .inr fun z hz ↦ by
      obtain ⟨z', rfl⟩ := φ.surjective z
      exact φ.map_rel_iff.mpr (hsub (φ.map_rel_iff.mp hz))

/-- Digraph isomorphisms preserve and reflect `HasNestedOutNeighbors`. -/
theorem hasNestedOutNeighbors_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    HasNestedOutNeighbors D ↔ HasNestedOutNeighbors E :=
  ⟨hasNestedOutNeighbors_of_iso_imp φ, hasNestedOutNeighbors_of_iso_imp φ.symm⟩

/-- An **orientation** `Γ` of a digraph `D` is obtained from `D` by removing exactly one arc from
each pair of symmetric edges (preserving every asymmetric arc and adding no arcs). -/
def IsDigraphOrientation (Γ D : Digraph V) : Prop :=
  Γ ≤ D ∧ Γ.IsOrientationOf D.toSimpleGraphInclusive

/-- Definitional unfolding of `IsDigraphOrientation`. -/
lemma isDigraphOrientation_def (Γ D : Digraph V) :
    IsDigraphOrientation Γ D = (Γ ≤ D ∧ Γ.IsOrientationOf D.toSimpleGraphInclusive) := rfl

/-- Logical characterization of `IsDigraphOrientation`. -/
@[simp, grind =]
theorem isDigraphOrientation_iff {Γ D : Digraph V} :
    IsDigraphOrientation Γ D ↔ Γ ≤ D ∧ Γ.IsOrientationOf D.toSimpleGraphInclusive := Iff.rfl

/-- Arc-level characterization of orientations of a loopless digraph `D`: `Γ ≤ D`, `Γ` is
oriented, every asymmetric arc of `D` remains in `Γ`, and each symmetric pair keeps at least one
arc (hence exactly one). -/
theorem isDigraphOrientation_iff_arcs {Γ D : Digraph V} (hloop : D.IsLoopless) :
    IsDigraphOrientation Γ D ↔
      Γ ≤ D ∧ Γ.IsOriented ∧
        (∀ u v, D.Adj u v → ¬ D.Adj v u → Γ.Adj u v) ∧
        (∀ u v, D.Adj u v → D.Adj v u → Γ.Adj u v ∨ Γ.Adj v u) := by
  constructor
  · rintro ⟨hle, hor, heq⟩
    refine ⟨hle, hor, fun u v huv hvu ↦ ?_, fun u v huv _ ↦ ?_⟩
    · have hadj : D.toSimpleGraphInclusive.Adj u v := ⟨hloop.ne_of_adj huv, .inl huv⟩
      rw [← heq] at hadj
      rcases hadj.2 with h1 | h2
      · exact h1
      · exact (hvu (hle h2)).elim
    · have hadj : D.toSimpleGraphInclusive.Adj u v := ⟨hloop.ne_of_adj huv, .inl huv⟩
      rw [← heq] at hadj
      exact hadj.2
  · rintro ⟨hle, hor, hasym, hsym⟩
    refine ⟨hle, hor, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    refine ⟨fun ⟨hne, h1⟩ ↦ ⟨hne, h1.imp (fun h ↦ hle h) (fun h ↦ hle h)⟩, fun ⟨hne, h1⟩ ↦ ?_⟩
    refine ⟨hne, ?_⟩
    rcases h1 with huv | hvu
    · by_cases hrev : D.Adj v u
      · exact hsym u v huv hrev
      · exact .inl (hasym u v huv hrev)
    · by_cases hrev : D.Adj u v
      · exact hsym u v hrev hvu
      · exact .inr (hasym v u hvu hrev)

/-- A digraph with no pairs of symmetric edges has a unique orientation, namely itself. -/
theorem isDigraphOrientation_eq_iff_isOriented {Γ D : Digraph V} (hD : D.IsOriented) :
    IsDigraphOrientation Γ D ↔ Γ = D := by
  constructor
  · intro h
    ext u v
    refine ⟨fun huv ↦ h.1 huv, fun huv ↦ ?_⟩
    exact ((isDigraphOrientation_iff_arcs hD.isLoopless).mp h).2.2.1 u v huv (hD huv)
  · rintro rfl
    exact ⟨le_rfl, hD, rfl⟩

/-- Every loopless digraph admits at least one orientation. -/
theorem exists_isDigraphOrientation {D : Digraph V} (hloop : D.IsLoopless) :
    ∃ Γ : Digraph V, IsDigraphOrientation Γ D := by
  let Γ : Digraph V := ⟨fun u v ↦
    (D.Adj u v ∧ ¬ D.Adj v u) ∨ (D.Adj u v ∧ D.Adj v u ∧ WellOrderingRel u v)⟩
  refine ⟨Γ, (isDigraphOrientation_iff_arcs hloop).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro u v huv
    rcases huv with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  · intro u v huv hvu
    rcases huv with ⟨h1, h2⟩ | ⟨h1, _, hord1⟩
    · rcases hvu with ⟨h3, _⟩ | ⟨h3, _⟩ <;> exact h2 h3
    · rcases hvu with ⟨_, h4⟩ | ⟨_, _, hord2⟩
      · exact h4 h1
      · exact asymm hord1 hord2
  · intro u v huv hvu
    exact .inl ⟨huv, hvu⟩
  · intro u v huv hvu
    rcases trichotomous_of WellOrderingRel u v with hlt | rfl | hgt
    · exact .inl (.inr ⟨huv, hvu, hlt⟩)
    · exact (hloop u huv).elim
    · exact .inr (.inr ⟨hvu, huv, hgt⟩)

/-- An orientation `Γ` of `D` is **consistent** if `Γ` and `D` have the same vertex equivalence
relation (`SameNeighbor`). -/
def IsConsistentOrientation (Γ D : Digraph V) : Prop :=
  IsDigraphOrientation Γ D ∧ ∀ u v : V, Γ.SameNeighbor u v ↔ D.SameNeighbor u v

/-- Definitional unfolding of `IsConsistentOrientation`. -/
lemma isConsistentOrientation_def (Γ D : Digraph V) :
    IsConsistentOrientation Γ D =
      (IsDigraphOrientation Γ D ∧ ∀ u v : V, Γ.SameNeighbor u v ↔ D.SameNeighbor u v) := rfl

/-- Logical characterization of `IsConsistentOrientation`. -/
@[simp, grind =]
theorem isConsistentOrientation_iff {Γ D : Digraph V} :
    IsConsistentOrientation Γ D ↔
      IsDigraphOrientation Γ D ∧ ∀ u v : V, Γ.SameNeighbor u v ↔ D.SameNeighbor u v := Iff.rfl

/-- Condition `(*)`: no two distinct pairs of symmetric edges in `D` share an endpoint. -/
def HasDisjointSymmetricPairs (D : Digraph V) : Prop :=
  ∀ ⦃u v w : V⦄, D.toSimpleGraphStrict.Adj u v → D.toSimpleGraphStrict.Adj u w → v = w

/-- Definitional unfolding of `HasDisjointSymmetricPairs`. -/
lemma hasDisjointSymmetricPairs_def (D : Digraph V) :
    HasDisjointSymmetricPairs D =
      (∀ ⦃u v w : V⦄, D.toSimpleGraphStrict.Adj u v → D.toSimpleGraphStrict.Adj u w → v = w) :=
  rfl

/-- Characterization of `HasDisjointSymmetricPairs` via symmetric arc pairs. -/
theorem hasDisjointSymmetricPairs_iff {D : Digraph V} :
    HasDisjointSymmetricPairs D ↔
      ∀ ⦃u v w : V⦄, u ≠ v → u ≠ w → D.Adj u v → D.Adj v u → D.Adj u w → D.Adj w u → v = w := by
  simp only [HasDisjointSymmetricPairs, Digraph.toSimpleGraphStrict]
  exact ⟨fun h u v w huv huw h1 h2 h3 h4 ↦ h ⟨huv, h1, h2⟩ ⟨huw, h3, h4⟩,
    fun h u v w ⟨huv, h1, h2⟩ ⟨huw, h3, h4⟩ ↦ h huv huw h1 h2 h3 h4⟩

/-- A digraph `D` is a **bitournament** if it is oriented and bipartite with respect to a
bipartition `(A, B)` of `V` such that every cross-pair `(u, v)` between `A` and `B` has an arc. -/
def IsBitournament (D : Digraph V) : Prop :=
  D.IsOriented ∧
    ∃ A B : Set V, D.toSimpleGraphInclusive.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
      ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → D.Adj u v ∨ D.Adj v u

/-- Definitional unfolding of `IsBitournament`. -/
lemma isBitournament_def (D : Digraph V) :
    IsBitournament D =
      (D.IsOriented ∧
        ∃ A B : Set V, D.toSimpleGraphInclusive.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
          ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → D.Adj u v ∨ D.Adj v u) := rfl

/-- Logical characterization of `IsBitournament`. -/
@[simp, grind =]
theorem isBitournament_iff {D : Digraph V} :
    IsBitournament D ↔
      D.IsOriented ∧
        ∃ A B : Set V, D.toSimpleGraphInclusive.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧
          ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → D.Adj u v ∨ D.Adj v u := Iff.rfl

/-- Every oriented, bi-transitive, bipartite digraph is acyclic. -/
theorem IsBiTransitive.isAcyclic_of_isOriented_isBipartite {D : Digraph V}
    (hbi : IsBiTransitive D) (hor : D.IsOriented)
    (hbip : D.toSimpleGraphInclusive.IsBipartite) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_not_exists_isCycle]
  rintro ⟨v₀, c, hc⟩
  have hpos : 0 < c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1
  let _ : Quiver V := ⟨D.AdjHom⟩
  have hall : ∀ n : ℕ, ∀ v : V, ∀ w : TauCeti.ArrowWalk D.AdjHom v v,
      w.length = n → n ≠ 0 → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v w hlen hpos
      cases w with
      | nil => exact hpos (hlen.symm.trans rfl)
      | @cons v1 _ q1 e1 =>
        cases q1 with
        | nil => exact hor.isLoopless v e1.down
        | @cons v2 _ q2 e2 =>
          cases q2 with
          | nil => exact hor e2.down e1.down
          | @cons v3 _ q3 e3 =>
            cases q3 with
            | nil =>
              obtain ⟨col⟩ := hbip
              have h1 : col.toFun v ≠ col.toFun v2 :=
                col.valid ⟨hor.isLoopless.ne_of_adj e3.down, .inl e3.down⟩
              have h2 : col.toFun v2 ≠ col.toFun v1 :=
                col.valid ⟨hor.isLoopless.ne_of_adj e2.down, .inl e2.down⟩
              have h3 : col.toFun v1 ≠ col.toFun v :=
                col.valid ⟨hor.isLoopless.ne_of_adj e1.down, .inl e1.down⟩
              omega
            | @cons v4 _ q4 e4 =>
              have hshort : D.Adj v3 v := hbi.adj_of_path3 e3.down e2.down e1.down
              let w' : TauCeti.ArrowWalk D.AdjHom v v := Quiver.Path.cons (q4.cons e4) ⟨hshort⟩
              have hlen' : w'.length = q4.length + 2 := rfl
              have hlen_orig : n = q4.length + 4 := by
                rw [← hlen]
                rfl
              exact ih (q4.length + 2) (by omega) v w' hlen' (by omega)
  exact hall c.length v₀ c rfl hpos.ne'

/-- Every bi-transitive bitournament is acyclic. -/
theorem IsBitournament.isAcyclic {D : Digraph V} (hbit : IsBitournament D)
    (hbi : IsBiTransitive D) : D.IsAcyclic := by
  obtain ⟨hor, _, _, hbip, _⟩ := hbit
  exact hbi.isAcyclic_of_isOriented_isBipartite hor hbip.isBipartite

end DigraphConditions

end Papers.arxiv_2502_11791
