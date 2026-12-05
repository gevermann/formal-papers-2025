module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.Twin

/-!
# Core Definitions for Overlapping Biclustering (`arXiv:2505.05213`)

This module defines the graph-theoretic objects and decision problems studied in Bentert, Drange,
and Haugen, *"Overlapping Biclustering"* (`arXiv:2505.05213`, Sections 1–2):

* **Bicliques and bicluster graphs** (`IsBiclique`, `IsBiclusterGraph`, `BicliqueDecomp`),
  together with the forbidden-induced-subgraph characterization (`isBiclusterGraph_iff_c3_p4_free`:
  a simple graph is a bicluster graph if and only if it has neither `C₃` nor `P₄` as an induced
  subgraph, `main.tex:300-302`) and closure under vertex deletion and false-twin addition.
* **Inclusive vertex splitting and edit sequences** (`SplitMode`, `Copy`, `GraphState`, `EditOp`,
  `EditSeq`, `IsSolution`, `IsYesInstance`, `IsBEVSYes`, `IsBEOVSYes`, `main.tex:229,244,302-344`).
* **Critical independent sets and their quotient graph** (`cisSetoid`, `CIS`, `cisQuotient`,
  `main.tex:347-352`), connected to `SimpleGraph.IsFalseTwin`.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph

/-! ### Bicliques and Bicluster Graphs -/

section Bicluster

variable {V W : Type*}

/-- A simple graph `G` is a *biclique* with bipartition `(A, B)` if `A` and `B` partition `V`
(either side may be empty) and two vertices are adjacent iff one lies in `A` and the other in `B`
(`main.tex:298-299`). -/
@[expose] def IsBiclique (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ A ∪ B = Set.univ ∧ ∀ u v : V, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- Symmetry of the two parts of a biclique. -/
theorem IsBiclique.symm {G : SimpleGraph V} {A B : Set V} (h : IsBiclique G A B) :
    IsBiclique G B A :=
  ⟨h.1.symm, by rw [Set.union_comm, h.2.1], fun u v => (h.2.2 u v).trans or_comm⟩

/-- A biclique is bipartite with respect to `(A, B)`. -/
theorem IsBiclique.isBipartiteWith {G : SimpleGraph V} {A B : Set V} (h : IsBiclique G A B) :
    G.IsBipartiteWith A B :=
  ⟨h.1, fun _ _ hadj => (h.2.2 _ _).mp hadj⟩

/-- An edgeless graph is a biclique with empty right part. -/
theorem isBiclique_bot_univ_empty : IsBiclique (⊥ : SimpleGraph V) Set.univ ∅ :=
  ⟨Set.disjoint_empty _, Set.union_empty _, fun _ _ => by simp⟩

/-- A simple graph `G` is a *bicluster graph* if every connected component of `G` is a biclique
(`main.tex:300`). -/
@[expose] def IsBiclusterGraph (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent, ∃ A B : Set c.supp, IsBiclique (G.induce c.supp) A B

/-- Any edgeless graph is a bicluster graph. -/
theorem isBiclusterGraph_bot : IsBiclusterGraph (⊥ : SimpleGraph V) := by
  intro c
  refine ⟨Set.univ, ∅, Set.disjoint_empty _, Set.union_empty _, fun u v => ?_⟩
  simp

/-- A graph with no induced `C₃` is triangle-free in adjacency form. -/
theorem isEmpty_cycleGraph_three_embedding_iff (G : SimpleGraph V) :
    IsEmpty (cycleGraph 3 ↪g G) ↔ ∀ a b c : V, ¬(G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) := by
  have hc3 : cycleGraph 3 = ⊤ := cycleGraph_eq_top_iff.mpr (by decide)
  constructor
  · intro hempty a b c ⟨hab, hbc, hca⟩
    have hne_ab : a ≠ b := hab.ne
    have hne_bc : b ≠ c := hbc.ne
    have hne_ca : c ≠ a := hca.ne
    let f : Fin 3 → V := ![a, b, c]
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [f, hne_ab, hne_ab.symm, hne_bc, hne_bc.symm, hne_ca, hne_ca.symm] at hij ⊢
    have hmap : ∀ {i j : Fin 3}, G.Adj (f i) (f j) ↔ (cycleGraph 3).Adj i j := by
      intro i j
      rw [hc3]
      fin_cases i <;> fin_cases j <;>
        simp [f, hab, hab.symm, hbc, hbc.symm, hca, hca.symm]
    exact hempty.false ⟨⟨f, hinj⟩, hmap⟩
  · intro hfree
    refine ⟨fun e => ?_⟩
    have h01 : G.Adj (e 0) (e 1) := e.map_rel_iff.mpr (by rw [hc3]; decide)
    have h12 : G.Adj (e 1) (e 2) := e.map_rel_iff.mpr (by rw [hc3]; decide)
    have h20 : G.Adj (e 2) (e 0) := e.map_rel_iff.mpr (by rw [hc3]; decide)
    exact hfree (e 0) (e 1) (e 2) ⟨h01, h12, h20⟩

/-- **Forbidden-induced-subgraph characterization of bicluster graphs (`main.tex:301-302`)**:
a simple graph `G` is a bicluster graph if and only if it contains neither `C₃` nor `P₄` as an
induced subgraph. -/
theorem isBiclusterGraph_iff_c3_p4_free (G : SimpleGraph V) :
    IsBiclusterGraph G ↔ IsEmpty (cycleGraph 3 ↪g G) ∧ IsEmpty (pathGraph 4 ↪g G) := by
  rw [isEmpty_cycleGraph_three_embedding_iff, ← isCograph_iff, isCograph_iff_forall_four]
  constructor
  · intro hG
    constructor
    · intro a b c ⟨hab, hbc, hca⟩
      let comp := G.connectedComponentMk a
      have ha : a ∈ comp.supp := rfl
      have hb : b ∈ comp.supp := ConnectedComponent.sound hab.reachable.symm
      have hc : c ∈ comp.supp := ConnectedComponent.sound hca.reachable
      obtain ⟨A, B, hdisj, _, hadj⟩ := hG comp
      have h1 := (hadj ⟨a, ha⟩ ⟨b, hb⟩).mp hab
      have h2 := (hadj ⟨b, hb⟩ ⟨c, hc⟩).mp hbc
      have h3 := (hadj ⟨c, hc⟩ ⟨a, ha⟩).mp hca
      rcases h1 with ⟨haA, hbB⟩ | ⟨haB, hbA⟩
      · rcases h2 with ⟨hbA, _⟩ | ⟨_, hcA⟩
        · exact Set.disjoint_left.mp hdisj hbA hbB
        · rcases h3 with ⟨_, haB⟩ | ⟨hcB, _⟩
          · exact Set.disjoint_left.mp hdisj haA haB
          · exact Set.disjoint_left.mp hdisj hcA hcB
      · rcases h2 with ⟨_, hcB⟩ | ⟨hbB, _⟩
        · rcases h3 with ⟨hcA, _⟩ | ⟨_, haA⟩
          · exact Set.disjoint_left.mp hdisj hcA hcB
          · exact Set.disjoint_left.mp hdisj haA haB
        · exact Set.disjoint_left.mp hdisj hbA hbB
    · intro a b c d ⟨hab, hbc, hcd, _, hnad, _⟩
      let comp := G.connectedComponentMk a
      have ha : a ∈ comp.supp := rfl
      have hb : b ∈ comp.supp := ConnectedComponent.sound hab.reachable.symm
      have hc : c ∈ comp.supp :=
        ConnectedComponent.sound (hab.reachable.trans hbc.reachable).symm
      have hd : d ∈ comp.supp :=
        ConnectedComponent.sound
          ((hab.reachable.trans hbc.reachable).trans hcd.reachable).symm
      obtain ⟨A, B, hdisj, _, hadj⟩ := hG comp
      have h1 := (hadj ⟨a, ha⟩ ⟨b, hb⟩).mp hab
      have h2 := (hadj ⟨b, hb⟩ ⟨c, hc⟩).mp hbc
      have h3 := (hadj ⟨c, hc⟩ ⟨d, hd⟩).mp hcd
      rcases h1 with ⟨haA, hbB⟩ | ⟨haB, hbA⟩
      · rcases h2 with ⟨hbA, _⟩ | ⟨_, hcA⟩
        · exact Set.disjoint_left.mp hdisj hbA hbB
        · rcases h3 with ⟨_, hdB⟩ | ⟨hcB, _⟩
          · exact hnad ((hadj ⟨a, ha⟩ ⟨d, hd⟩).mpr (Or.inl ⟨haA, hdB⟩))
          · exact Set.disjoint_left.mp hdisj hcA hcB
      · rcases h2 with ⟨_, hcB⟩ | ⟨hbB, _⟩
        · rcases h3 with ⟨hcA, _⟩ | ⟨_, hdA⟩
          · exact Set.disjoint_left.mp hdisj hcA hcB
          · exact hnad ((hadj ⟨a, ha⟩ ⟨d, hd⟩).mpr (Or.inr ⟨haB, hdA⟩))
        · exact Set.disjoint_left.mp hdisj hbA hbB
  · rintro ⟨hc3, hp4⟩ comp
    obtain ⟨v₀, hv₀⟩ := comp.nonempty_supp
    let A : Set comp.supp := {x | x.1 = v₀ ∨ ∃ w, G.Adj v₀ w ∧ G.Adj w x.1}
    let B : Set comp.supp := {x | G.Adj v₀ x.1}
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro x hxA hxB
      rcases hxA with hEq | ⟨w, hvw, hwx⟩
      · have hxB' : G.Adj v₀ x.1 := hxB
        rw [hEq] at hxB'
        exact G.loopless.irrefl v₀ hxB'
      · exact hc3 v₀ w x.1 ⟨hvw, hwx, hxB.symm⟩
    have hstep_A : ∀ x : comp.supp, x ∈ A → ∀ y : comp.supp, G.Adj x.1 y.1 → y ∈ B := by
      intro x hxA y hxy
      rcases hxA with hEq | ⟨w, hvw, hwx⟩
      · change G.Adj v₀ y.1
        rw [← hEq]
        exact hxy
      · by_contra hny
        have hnvx : ¬G.Adj v₀ x.1 := fun h => hc3 v₀ w x.1 ⟨hvw, hwx, h.symm⟩
        have hnwy : ¬G.Adj w y.1 := fun h => hc3 w x.1 y.1 ⟨hwx, hxy, h.symm⟩
        exact hp4 v₀ w x.1 y.1 ⟨hvw, hwx, hxy, hnvx, hny, hnwy⟩
    have hstep_B : ∀ x : comp.supp, x ∈ B → ∀ y : comp.supp, G.Adj x.1 y.1 → y ∈ A := by
      intro x hxB y hxy
      exact Or.inr ⟨x.1, hxB, hxy⟩
    have hunion : A ∪ B = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      have hreach : G.Reachable v₀ x.1 := ConnectedComponent.exact (hv₀.trans x.2.symm)
      have hrt : Relation.ReflTransGen G.Adj v₀ x.1 :=
        (reachable_iff_reflTransGen v₀ x.1).mp hreach
      suffices ∀ (u : V), Relation.ReflTransGen G.Adj v₀ u → ∀ (hu : u ∈ comp.supp),
          (⟨u, hu⟩ : comp.supp) ∈ A ∨ (⟨u, hu⟩ : comp.supp) ∈ B from this x.1 hrt x.2
      intro u hu_rt
      induction hu_rt with
      | refl => intro _; exact Or.inl (Or.inl rfl)
      | @tail b c _ hbc ih =>
        intro hc
        have hb : b ∈ comp.supp := (ConnectedComponent.sound hbc.reachable).trans hc
        rcases ih hb with hbA | hbB
        · exact Or.inr (hstep_A ⟨b, hb⟩ hbA ⟨c, hc⟩ hbc)
        · exact Or.inl (hstep_B ⟨b, hb⟩ hbB ⟨c, hc⟩ hbc)
    refine ⟨A, B, hdisj, hunion, fun u v => ?_⟩
    constructor
    · intro huv
      have hu : u ∈ A ∨ u ∈ B := by
        have := Set.mem_univ u; rw [← hunion] at this; exact this
      rcases hu with huA | huB
      · exact Or.inl ⟨huA, hstep_A u huA v huv⟩
      · exact Or.inr ⟨huB, hstep_B u huB v huv⟩
    · rintro (⟨huA, hvB⟩ | ⟨huB, hvA⟩)
      · change G.Adj u.1 v.1
        rcases huA with hEq | ⟨w, hvw, hwu⟩
        · rw [hEq]; exact hvB
        · by_contra hnuv
          by_cases hvw' : v.1 = w
          · exact hnuv (by rw [hvw']; exact hwu.symm)
          · have hnvw : ¬G.Adj v.1 w := fun h => hc3 v₀ v.1 w ⟨hvB, h, hvw.symm⟩
            have hnv0u : ¬G.Adj v₀ u.1 := fun h => hc3 v₀ w u.1 ⟨hvw, hwu, h.symm⟩
            exact hp4 v.1 v₀ w u.1 ⟨hvB.symm, hvw, hwu, hnvw, fun h => hnuv h.symm, hnv0u⟩
      · change G.Adj u.1 v.1
        rcases hvA with hEq | ⟨w, hvw, hwv⟩
        · rw [hEq]; exact huB.symm
        · by_contra hnuv
          by_cases huw' : u.1 = w
          · exact hnuv (by rw [huw']; exact hwv)
          · have hnuw : ¬G.Adj u.1 w := fun h => hc3 v₀ u.1 w ⟨huB, h, hvw.symm⟩
            have hnv0v : ¬G.Adj v₀ v.1 := fun h => hc3 v₀ w v.1 ⟨hvw, hwv, h.symm⟩
            exact hp4 u.1 v₀ w v.1 ⟨huB.symm, hvw, hwv, hnuw, hnuv, hnv0v⟩

/-- Bicluster graphs are closed under induced embeddings (in particular, vertex deletion). -/
theorem IsBiclusterGraph.comap_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : IsBiclusterGraph H) : IsBiclusterGraph G := by
  rw [isBiclusterGraph_iff_c3_p4_free] at hH ⊢
  exact ⟨⟨fun e => hH.1.false (f.comp e)⟩, ⟨fun e => hH.2.false (f.comp e)⟩⟩

/-- Bicluster graphs are closed under taking induced subgraphs. -/
theorem IsBiclusterGraph.induce {G : SimpleGraph V} (hG : IsBiclusterGraph G) (S : Set V) :
    IsBiclusterGraph (G.induce S) :=
  hG.comap_embedding (SimpleGraph.Embedding.induce S)

/-- Bicluster graphs are invariant under graph isomorphism. -/
theorem isBiclusterGraph_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsBiclusterGraph G ↔ IsBiclusterGraph H :=
  ⟨fun h => h.comap_embedding e.symm.toEmbedding, fun h => h.comap_embedding e.toEmbedding⟩

/-- Bicluster graphs are closed under adding false twins: if `f : W → V` pulls back adjacency
(`H.Adj x y ↔ G.Adj (f x) (f y)`), then `IsBiclusterGraph G → IsBiclusterGraph H`. -/
theorem IsBiclusterGraph.comap_hom_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : W → V)
    (hf : ∀ x y : W, H.Adj x y ↔ G.Adj (f x) (f y)) (hG : IsBiclusterGraph G) :
    IsBiclusterGraph H := by
  rw [isBiclusterGraph_iff_c3_p4_free, isEmpty_cycleGraph_three_embedding_iff,
    ← isCograph_iff, isCograph_iff_forall_four] at hG ⊢
  refine ⟨fun a b c ⟨hab, hbc, hca⟩ => ?_, fun a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩ => ?_⟩
  · exact hG.1 (f a) (f b) (f c) ⟨(hf a b).mp hab, (hf b c).mp hbc, (hf c a).mp hca⟩
  · exact hG.2 (f a) (f b) (f c) (f d)
      ⟨(hf a b).mp hab, (hf b c).mp hbc, (hf c d).mp hcd,
       fun h => hnac ((hf a c).mpr h), fun h => hnad ((hf a d).mpr h),
       fun h => hnbd ((hf b d).mpr h)⟩

/-- Any bipartite graph with at most `3` vertices is a bicluster graph. -/
theorem isBiclusterGraph_of_isBipartite_of_ncard_le_three [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hcard : Nat.card V ≤ 3) : IsBiclusterGraph G := by
  rw [isBiclusterGraph_iff_c3_p4_free]
  refine ⟨?_, ?_⟩
  · rw [isEmpty_cycleGraph_three_embedding_iff]
    obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
    intro a b c ⟨hab, hbc, hca⟩
    rcases hst.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hc : c ∈ s := hst.mem_of_mem_adj' hb hbc.symm
      have ha' : a ∈ t := hst.mem_of_mem_adj hc hca
      exact Set.disjoint_left.mp hst.disjoint ha ha'
    · have hc : c ∈ t := hst.mem_of_mem_adj hb hbc
      have ha' : a ∈ s := hst.mem_of_mem_adj' hc hca.symm
      exact Set.disjoint_left.mp hst.disjoint ha' ha
  · exact isCograph_iff.mp (isCograph_of_ncard_le_three hcard)

/-- A *biclique decomposition* of `G` indexed by `ι` partitions `V` into pairwise disjoint bicliques
`(A j, B j)` with no edges between distinct bicliques (`main.tex:297-300, 399, 530`). Note that
empty parts are allowed (`K_{r,0}` or `K_{0,r}`), matching `main.tex:297-299, 530`. -/
structure BicliqueDecomp (G : SimpleGraph V) (ι : Type*) where
  /-- Left side `A_j` of the `j`-th biclique. -/
  left : ι → Set V
  /-- Right side `B_j` of the `j`-th biclique. -/
  right : ι → Set V
  /-- Each biclique's left and right sides are disjoint. -/
  disjoint_sides : ∀ j : ι, Disjoint (left j) (right j)
  /-- Distinct bicliques are vertex-disjoint. -/
  pairwise_disjoint : Pairwise fun j₁ j₂ : ι => Disjoint (left j₁ ∪ right j₁) (left j₂ ∪ right j₂)
  /-- Every vertex belongs to some biclique. -/
  cover : ∀ v : V, ∃ j : ι, v ∈ left j ∪ right j
  /-- Adjacency holds iff the two vertices lie on opposite sides of the same biclique. -/
  adj_iff : ∀ u v : V, G.Adj u v ↔ ∃ j : ι, (u ∈ left j ∧ v ∈ right j) ∨ (u ∈ right j ∧ v ∈ left j)

/-- A graph admitting a biclique decomposition is a bicluster graph. -/
theorem BicliqueDecomp.isBiclusterGraph {G : SimpleGraph V} {ι : Type*}
    (D : BicliqueDecomp G ι) : IsBiclusterGraph G := by
  rw [isBiclusterGraph_iff_c3_p4_free, isEmpty_cycleGraph_three_embedding_iff,
    ← isCograph_iff, isCograph_iff_forall_four]
  have same_idx : ∀ {u : V} {j₁ j₂ : ι},
      u ∈ D.left j₁ ∪ D.right j₁ → u ∈ D.left j₂ ∪ D.right j₂ → j₁ = j₂ := by
    intro u j₁ j₂ h₁ h₂
    by_contra hne
    exact Set.disjoint_left.mp (D.pairwise_disjoint hne) h₁ h₂
  constructor
  · intro a b c ⟨hab, hbc, hca⟩
    obtain ⟨j₁, h₁⟩ := (D.adj_iff a b).mp hab
    obtain ⟨j₂, h₂⟩ := (D.adj_iff b c).mp hbc
    obtain ⟨j₃, h₃⟩ := (D.adj_iff c a).mp hca
    have hb₁ : b ∈ D.left j₁ ∪ D.right j₁ := by
      rcases h₁ with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr h
      · exact Or.inl h
    have hb₂ : b ∈ D.left j₂ ∪ D.right j₂ := by
      rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have hc₂ : c ∈ D.left j₂ ∪ D.right j₂ := by
      rcases h₂ with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr h
      · exact Or.inl h
    have hc₃ : c ∈ D.left j₃ ∪ D.right j₃ := by
      rcases h₃ with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have h12 : j₁ = j₂ := same_idx hb₁ hb₂
    have h23 : j₂ = j₃ := same_idx hc₂ hc₃
    subst h12; subst h23
    rcases h₁ with ⟨haL, hbR⟩ | ⟨haR, hbL⟩
    · rcases h₂ with ⟨hbL, _⟩ | ⟨_, hcL⟩
      · exact Set.disjoint_left.mp (D.disjoint_sides j₁) hbL hbR
      · rcases h₃ with ⟨_, haR⟩ | ⟨hcR, _⟩
        · exact Set.disjoint_left.mp (D.disjoint_sides j₁) haL haR
        · exact Set.disjoint_left.mp (D.disjoint_sides j₁) hcL hcR
    · rcases h₂ with ⟨_, hcR⟩ | ⟨hbR, _⟩
      · rcases h₃ with ⟨hcL, _⟩ | ⟨_, haL⟩
        · exact Set.disjoint_left.mp (D.disjoint_sides j₁) hcL hcR
        · exact Set.disjoint_left.mp (D.disjoint_sides j₁) haL haR
      · exact Set.disjoint_left.mp (D.disjoint_sides j₁) hbL hbR
  · intro a b c d ⟨hab, hbc, hcd, _, hnad, _⟩
    obtain ⟨j₁, h₁⟩ := (D.adj_iff a b).mp hab
    obtain ⟨j₂, h₂⟩ := (D.adj_iff b c).mp hbc
    obtain ⟨j₃, h₃⟩ := (D.adj_iff c d).mp hcd
    have hb₁ : b ∈ D.left j₁ ∪ D.right j₁ := by
      rcases h₁ with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr h
      · exact Or.inl h
    have hb₂ : b ∈ D.left j₂ ∪ D.right j₂ := by
      rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have hc₂ : c ∈ D.left j₂ ∪ D.right j₂ := by
      rcases h₂ with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inr h
      · exact Or.inl h
    have hc₃ : c ∈ D.left j₃ ∪ D.right j₃ := by
      rcases h₃ with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have h12 : j₁ = j₂ := same_idx hb₁ hb₂
    have h23 : j₂ = j₃ := same_idx hc₂ hc₃
    subst h12; subst h23
    rcases h₁ with ⟨haL, hbR⟩ | ⟨haR, hbL⟩
    · rcases h₂ with ⟨hbL, _⟩ | ⟨_, hcL⟩
      · exact Set.disjoint_left.mp (D.disjoint_sides j₁) hbL hbR
      · rcases h₃ with ⟨_, hdR⟩ | ⟨hcR, _⟩
        · exact hnad ((D.adj_iff a d).mpr ⟨j₁, Or.inl ⟨haL, hdR⟩⟩)
        · exact Set.disjoint_left.mp (D.disjoint_sides j₁) hcL hcR
    · rcases h₂ with ⟨_, hcR⟩ | ⟨hbR, _⟩
      · rcases h₃ with ⟨hcL, _⟩ | ⟨_, hdL⟩
        · exact Set.disjoint_left.mp (D.disjoint_sides j₁) hcL hcR
        · exact hnad ((D.adj_iff a d).mpr ⟨j₁, Or.inr ⟨haR, hdL⟩⟩)
      · exact Set.disjoint_left.mp (D.disjoint_sides j₁) hbL hbR

end Bicluster

/-! ### Bipartite Graphs with Fixed Bipartition, Vertex Splitting, BEVS & BEOVS -/

section EditProblems

variable {V₁ V₂ : Type*}

/-- A simple graph on `V₁ ⊕ V₂` respects the fixed bipartition `(V₁, V₂)` if every edge has one
endpoint in `V₁` (`Sum.inl`) and one endpoint in `V₂` (`Sum.inr`), matching `main.tex:297`. -/
@[expose] def IsBipartitePartition (G : SimpleGraph (V₁ ⊕ V₂)) : Prop :=
  G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)

/-- Equivalent side-predicate formulation of `IsBipartitePartition`. -/
theorem isBipartitePartition_iff_isLeft_ne {G : SimpleGraph (V₁ ⊕ V₂)} :
    IsBipartitePartition G ↔ ∀ u v : V₁ ⊕ V₂, G.Adj u v → u.isLeft ≠ v.isLeft := by
  constructor
  · intro h u v huv
    rcases h.mem_of_adj huv with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ | ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ <;> simp
  · intro h
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hEq⟩
      exact Sum.inl_ne_inr hEq.symm
    · intro u v huv
      have hne := h u v huv
      cases u with
      | inl a =>
        cases v with
        | inl b => simp at hne
        | inr b => exact Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      | inr a =>
        cases v with
        | inl b => exact Or.inr ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
        | inr b => simp at hne

/-- Which vertices are permitted to be split: any vertex (`twoSided`, BEVS) or only copies of
vertices in `V₁` (`oneSided`, BEOVS) (`main.tex:229, 244`). -/
inductive SplitMode : Type
  /-- Two-sided splitting (BEVS): any vertex may be split. -/
  | twoSided
  /-- One-sided splitting (BEOVS): only copies of vertices in `V₁` may be split. -/
  | oneSided
  deriving DecidableEq, Repr

/-- A vertex in an edited graph obtained from `V`, tagged with a copy identifier `ℕ`; `.1` is the
original vertex of which it is a copy (`main.tex:303-304`). -/
abbrev Copy (V : Type*) := V × ℕ

/-- State of a graph during an edit sequence starting from `V`: active vertex set `verts`,
global fresh copy counter `fresh`, and simple graph `adj` supported on `verts`. -/
structure GraphState (V : Type*) where
  /-- Currently active vertex copies. -/
  verts : Set (Copy V)
  /-- Strictly greater than every copy identifier currently or previously used. -/
  fresh : ℕ
  /-- Freshness invariant: every active copy `(v, i)` has `i < fresh`. -/
  lt_fresh : ∀ v i, (v, i) ∈ verts → i < fresh
  /-- Current adjacency relation, supported strictly on `verts`. -/
  adj : SimpleGraph (Copy V)
  /-- Edges exist only between active vertices. -/
  adj_mem : ∀ u v, adj.Adj u v → u ∈ verts ∧ v ∈ verts

/-- The active simple graph of a `GraphState`, induced on its active vertices `verts`. -/
@[expose] def GraphState.toSimpleGraph {V : Type*} (st : GraphState V) : SimpleGraph st.verts :=
  st.adj.induce st.verts

/-- The initial `GraphState` of a simple graph `G : SimpleGraph V`: each vertex `v` is represented
by its initial copy `(v, 0)`, with `fresh = 1`. -/
@[expose] def GraphState.ofSimpleGraph {V : Type*} (G : SimpleGraph V) : GraphState V where
  verts := {x | x.2 = 0}
  fresh := 1
  lt_fresh := fun _ _ h => by simp only [Set.mem_ofPred_eq] at h; omega
  adj :=
    { Adj := fun x y => x.2 = 0 ∧ y.2 = 0 ∧ G.Adj x.1 y.1
      symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => G.loopless.irrefl _ h⟩ }
  adj_mem := fun _ _ ⟨hx, hy, _⟩ => ⟨hx, hy⟩

/-- Active vertices of `GraphState.ofSimpleGraph G` are precisely the initial copies `(v, 0)`. -/
theorem GraphState.mem_ofSimpleGraph_verts {V : Type*} (G : SimpleGraph V) (x : Copy V) :
    x ∈ (GraphState.ofSimpleGraph G).verts ↔ x.2 = 0 := Iff.rfl

/-- Adjacency in `GraphState.ofSimpleGraph G` holds iff both endpoints are initial copies of
adjacent vertices of `G`. -/
theorem GraphState.ofSimpleGraph_adj_iff {V : Type*} (G : SimpleGraph V) (x y : Copy V) :
    (GraphState.ofSimpleGraph G).adj.Adj x y ↔ x.2 = 0 ∧ y.2 = 0 ∧ G.Adj x.1 y.1 := Iff.rfl

/-- The initial graph state is isomorphic to the original simple graph `G`. -/
def GraphState.ofSimpleGraphIso {V : Type*} (G : SimpleGraph V) :
    (GraphState.ofSimpleGraph G).toSimpleGraph ≃g G where
  toFun x := x.1.1
  invFun v := ⟨(v, 0), rfl⟩
  left_inv x := by
    ext
    · rfl
    · exact x.2.symm
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change G.Adj x.1.1 y.1.1 ↔ (x.1.2 = 0 ∧ y.1.2 = 0 ∧ G.Adj x.1.1 y.1.1)
    exact ⟨fun h => ⟨x.2, y.2, h⟩, fun h => h.2.2⟩

/-- One edit operation on a graph state (`main.tex:302-304, 343`): edge insertion, edge deletion,
or inclusive vertex split replacing `x` with two copies having neighborhoods `S₁, S₂`. -/
inductive EditOp (V : Type*) : Type _
  /-- Insert the edge `{u, v}`. -/
  | addEdge (u v : Copy V)
  /-- Delete the edge `{u, v}`. -/
  | delEdge (u v : Copy V)
  /-- Inclusive split of vertex `x` into two copies with neighbor sets `S₁` and `S₂`. -/
  | split (x : Copy V) (S₁ S₂ : Set (Copy V))

/-- Validity of a single edit operation `op` on state `st` under splitting mode `mode`
(`main.tex:229, 244, 302-303`). -/
@[expose] def EditOp.Valid (mode : SplitMode) (st : GraphState (V₁ ⊕ V₂)) :
    EditOp (V₁ ⊕ V₂) → Prop
  | .addEdge u v => u ∈ st.verts ∧ v ∈ st.verts ∧ u ≠ v
  | .delEdge u v => u ∈ st.verts ∧ v ∈ st.verts ∧ u ≠ v
  | .split x S₁ S₂ =>
      x ∈ st.verts ∧ S₁ ∪ S₂ = st.adj.neighborSet x ∧ (mode = .oneSided → x.1.isLeft = true)

/-- Auxiliary adjacency relation after splitting `x` into `(x.1, st.fresh)` and
`(x.1, st.fresh + 1)` with neighbor sets `S₁, S₂`. -/
@[expose] def splitAdj {V : Type*} (st : GraphState V) (x : Copy V) (S₁ S₂ : Set (Copy V)) :
    SimpleGraph (Copy V) where
  Adj u v :=
    let x₁ : Copy V := (x.1, st.fresh)
    let x₂ : Copy V := (x.1, st.fresh + 1)
    (u ∈ st.verts \ {x} ∧ v ∈ st.verts \ {x} ∧ st.adj.Adj u v) ∨
    (u = x₁ ∧ v ∈ st.verts \ {x} ∧ v ∈ S₁) ∨
    (v = x₁ ∧ u ∈ st.verts \ {x} ∧ u ∈ S₁) ∨
    (u = x₂ ∧ v ∈ st.verts \ {x} ∧ v ∈ S₂) ∨
    (v = x₂ ∧ u ∈ st.verts \ {x} ∧ u ∈ S₂)
  symm := ⟨by
    intro u v h
    rcases h with ⟨hu, hv, huv⟩ | ⟨rfl, hv, hv1⟩ | ⟨rfl, hu, hu1⟩ |
        ⟨rfl, hv, hv2⟩ | ⟨rfl, hu, hu2⟩
    · exact Or.inl ⟨hv, hu, huv.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hv, hv1⟩))
    · exact Or.inr (Or.inl ⟨rfl, hu, hu1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hv, hv2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hu, hu2⟩)))⟩
  loopless := ⟨by
    intro u h
    have hx₁ : (x.1, st.fresh) ∉ st.verts := fun hm =>
      (Nat.lt_irrefl _) (st.lt_fresh x.1 st.fresh hm)
    have hx₂ : (x.1, st.fresh + 1) ∉ st.verts := fun hm =>
      by have := st.lt_fresh x.1 (st.fresh + 1) hm; omega
    rcases h with ⟨_, _, huu⟩ | ⟨rfl, hu, _⟩ | ⟨rfl, hu, _⟩ | ⟨rfl, hu, _⟩ | ⟨rfl, hu, _⟩
    · exact st.adj.loopless.irrefl u huu
    · exact hx₁ hu.1
    · exact hx₁ hu.1
    · exact hx₂ hu.1
    · exact hx₂ hu.1⟩

/-- Characterization of adjacency after an inclusive vertex split. -/
theorem splitAdj_iff {V : Type*} (st : GraphState V) (x : Copy V) (S₁ S₂ : Set (Copy V))
    (u v : Copy V) :
    (splitAdj st x S₁ S₂).Adj u v ↔
      (u ∈ st.verts \ {x} ∧ v ∈ st.verts \ {x} ∧ st.adj.Adj u v) ∨
      (u = (x.1, st.fresh) ∧ v ∈ st.verts \ {x} ∧ v ∈ S₁) ∨
      (v = (x.1, st.fresh) ∧ u ∈ st.verts \ {x} ∧ u ∈ S₁) ∨
      (u = (x.1, st.fresh + 1) ∧ v ∈ st.verts \ {x} ∧ v ∈ S₂) ∨
      (v = (x.1, st.fresh + 1) ∧ u ∈ st.verts \ {x} ∧ u ∈ S₂) := Iff.rfl

/-- Apply a single edit operation `op` to `st`. -/
@[expose] def applyOp {V : Type*} (st : GraphState V) : EditOp V → GraphState V
  | .addEdge u v =>
      { verts := st.verts
        fresh := st.fresh
        lt_fresh := st.lt_fresh
        adj :=
          { Adj := fun a b =>
              st.adj.Adj a b ∨
              (u ∈ st.verts ∧ v ∈ st.verts ∧ u ≠ v ∧
                ((a = u ∧ b = v) ∨ (a = v ∧ b = u)))
            symm := ⟨by
              intro a b h
              rcases h with h | ⟨hu, hv, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact Or.inl h.symm
              · exact Or.inr ⟨hu, hv, hne, Or.inr ⟨rfl, rfl⟩⟩
              · exact Or.inr ⟨hu, hv, hne, Or.inl ⟨rfl, rfl⟩⟩⟩
            loopless := ⟨by
              intro a h
              rcases h with h | ⟨_, _, hne, ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩
              · exact st.adj.loopless.irrefl a h
              · exact hne heq
              · exact hne heq.symm⟩ }
        adj_mem := by
          intro a b h
          rcases h with h | ⟨hu, hv, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact st.adj_mem a b h
          · exact ⟨hu, hv⟩
          · exact ⟨hv, hu⟩ }
  | .delEdge u v =>
      { verts := st.verts
        fresh := st.fresh
        lt_fresh := st.lt_fresh
        adj :=
          { Adj := fun a b => st.adj.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))
            symm := ⟨by
              intro a b ⟨h, hne⟩
              refine ⟨h.symm, ?_⟩
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hne (Or.inr ⟨rfl, rfl⟩)
              · exact hne (Or.inl ⟨rfl, rfl⟩)⟩
            loopless := ⟨fun a ⟨h, _⟩ => st.adj.loopless.irrefl a h⟩ }
        adj_mem := fun a b ⟨h, _⟩ => st.adj_mem a b h }
  | .split x S₁ S₂ =>
      { verts := (st.verts \ {x}) ∪ {(x.1, st.fresh), (x.1, st.fresh + 1)}
        fresh := st.fresh + 2
        lt_fresh := by
          intro v i hmem
          rcases hmem with ⟨hm, _⟩ | (hEq | hEq)
          · have hi := st.lt_fresh v i hm
            omega
          · have hi : i = st.fresh := congrArg Prod.snd hEq
            omega
          · have hi : i = st.fresh + 1 := congrArg Prod.snd hEq
            omega
        adj := splitAdj st x S₁ S₂
        adj_mem := by
          intro a b h
          rcases h with ⟨ha, hb, _⟩ | ⟨rfl, hb, _⟩ | ⟨rfl, ha, _⟩ |
              ⟨rfl, hb, _⟩ | ⟨rfl, ha, _⟩
          · exact ⟨Or.inl ha, Or.inl hb⟩
          · exact ⟨Or.inr (Or.inl rfl), Or.inl hb⟩
          · exact ⟨Or.inl ha, Or.inr (Or.inl rfl)⟩
          · exact ⟨Or.inr (Or.inr rfl), Or.inl hb⟩
          · exact ⟨Or.inl ha, Or.inr (Or.inr rfl)⟩ }

/-- Active vertex set after applying a `.split` operation. -/
theorem applyOp_split_verts {V : Type*} (st : GraphState V) (x : Copy V) (S₁ S₂ : Set (Copy V)) :
    (applyOp st (.split x S₁ S₂)).verts =
      (st.verts \ {x}) ∪ {(x.1, st.fresh), (x.1, st.fresh + 1)} := rfl

/-- Adjacency graph after applying a `.split` operation. -/
theorem applyOp_split_adj {V : Type*} (st : GraphState V) (x : Copy V) (S₁ S₂ : Set (Copy V)) :
    (applyOp st (.split x S₁ S₂)).adj = splitAdj st x S₁ S₂ := rfl

/-- Fresh copy counter after applying a `.split` operation. -/
theorem applyOp_split_fresh {V : Type*} (st : GraphState V) (x : Copy V) (S₁ S₂ : Set (Copy V)) :
    (applyOp st (.split x S₁ S₂)).fresh = st.fresh + 2 := rfl

/-- An edit sequence is a finite list of edit operations (`main.tex:343`). -/
abbrev EditSeq (V : Type*) := List (EditOp V)

/-- Validity of an edit sequence `σ` starting from `st` under mode `mode`. -/
@[expose] def EditSeq.Valid (mode : SplitMode) :
    GraphState (V₁ ⊕ V₂) → EditSeq (V₁ ⊕ V₂) → Prop
  | _, [] => True
  | st, op :: ops => op.Valid mode st ∧ EditSeq.Valid mode (applyOp st op) ops

/-- Apply an edit sequence `σ` sequentially to a graph state `st` (`G_{|σ}`, `main.tex:344`). -/
@[expose] def applySeq {V : Type*} : GraphState V → EditSeq V → GraphState V
  | st, [] => st
  | st, op :: ops => applySeq (applyOp st op) ops

@[simp] theorem applySeq_nil {V : Type*} (st : GraphState V) : applySeq st [] = st := rfl

@[simp] theorem applySeq_cons {V : Type*} (st : GraphState V) (op : EditOp V) (ops : EditSeq V) :
    applySeq st (op :: ops) = applySeq (applyOp st op) ops := rfl

/-- Concatenation law for `applySeq`. -/
theorem applySeq_append {V : Type*} (st : GraphState V) (σ₁ σ₂ : EditSeq V) :
    applySeq st (σ₁ ++ σ₂) = applySeq (applySeq st σ₁) σ₂ := by
  induction σ₁ generalizing st with
  | nil => rfl
  | cons op ops ih => exact ih (applyOp st op)

/-- Concatenation law for `EditSeq.Valid`. -/
theorem editSeq_valid_append (mode : SplitMode) (st : GraphState (V₁ ⊕ V₂))
    (σ₁ σ₂ : EditSeq (V₁ ⊕ V₂)) :
    EditSeq.Valid mode st (σ₁ ++ σ₂) ↔
      EditSeq.Valid mode st σ₁ ∧ EditSeq.Valid mode (applySeq st σ₁) σ₂ := by
  induction σ₁ generalizing st with
  | nil => simp [EditSeq.Valid]
  | cons op ops ih =>
    simp only [List.cons_append, EditSeq.Valid, applySeq_cons, ih, and_assoc]

/-- `σ` is a valid solution of length at most `k` for `(G, k)` under splitting mode `mode`
(`main.tex:229, 244`). -/
@[expose] def IsSolution (mode : SplitMode) (G : SimpleGraph (V₁ ⊕ V₂)) (k : ℕ)
    (σ : EditSeq (V₁ ⊕ V₂)) : Prop :=
  σ.length ≤ k ∧
  EditSeq.Valid mode (GraphState.ofSimpleGraph G) σ ∧
  IsBiclusterGraph (applySeq (GraphState.ofSimpleGraph G) σ).toSimpleGraph

/-- `(G, k)` is a yes-instance of BEVS (`mode = .twoSided`) or BEOVS (`mode = .oneSided`)
(`main.tex:229, 244`). -/
@[expose] def IsYesInstance (mode : SplitMode) (G : SimpleGraph (V₁ ⊕ V₂)) (k : ℕ) : Prop :=
  ∃ σ : EditSeq (V₁ ⊕ V₂), IsSolution mode G k σ

/-- Yes-instances of Bicluster Editing with Vertex Splitting (BEVS, `main.tex:229`). -/
abbrev IsBEVSYes (G : SimpleGraph (V₁ ⊕ V₂)) (k : ℕ) : Prop :=
  IsYesInstance .twoSided G k

/-- Yes-instances of Bicluster Editing with One-Sided Vertex Splitting (BEOVS, `main.tex:244`). -/
abbrev IsBEOVSYes (G : SimpleGraph (V₁ ⊕ V₂)) (k : ℕ) : Prop :=
  IsYesInstance .oneSided G k

/-- Every BEOVS solution is also a BEVS solution. -/
theorem IsSolution.toTwoSided {G : SimpleGraph (V₁ ⊕ V₂)} {k : ℕ} {σ : EditSeq (V₁ ⊕ V₂)}
    (h : IsSolution .oneSided G k σ) : IsSolution .twoSided G k σ := by
  refine ⟨h.1, ?_, h.2.2⟩
  have hval : ∀ st (τ : EditSeq (V₁ ⊕ V₂)),
      EditSeq.Valid .oneSided st τ → EditSeq.Valid .twoSided st τ := by
    intro st τ
    induction τ generalizing st with
    | nil => intro _; trivial
    | cons op ops ih =>
      intro ⟨hop, hops⟩
      refine ⟨?_, ih (applyOp st op) hops⟩
      cases op with
      | addEdge u v => exact hop
      | delEdge u v => exact hop
      | split x S₁ S₂ => exact ⟨hop.1, hop.2.1, fun h => by cases h⟩
  exact hval _ _ h.2.1

/-- Monotonicity of `IsYesInstance` in the budget `k`. -/
theorem IsYesInstance.mono {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)} {k₁ k₂ : ℕ}
    (h : IsYesInstance mode G k₁) (hk : k₁ ≤ k₂) : IsYesInstance mode G k₂ :=
  let ⟨σ, hlen, hval, hbic⟩ := h
  ⟨σ, hlen.trans hk, hval, hbic⟩

/-- A bicluster graph is a yes-instance for every budget `k` (with the empty sequence). -/
theorem IsBiclusterGraph.isYesInstance (mode : SplitMode) {G : SimpleGraph (V₁ ⊕ V₂)}
    (hG : IsBiclusterGraph G) (k : ℕ) : IsYesInstance mode G k :=
  ⟨[], Nat.zero_le k, trivial, (isBiclusterGraph_iff_of_iso (GraphState.ofSimpleGraphIso G)).mpr hG⟩

/-- Every original vertex retains at least one active copy after any single edit operation. -/
theorem exists_copy_applyOp {V : Type*} (st : GraphState V) (op : EditOp V) {v : V}
    (h : ∃ x ∈ st.verts, x.1 = v) : ∃ x ∈ (applyOp st op).verts, x.1 = v := by
  obtain ⟨x, hx, rfl⟩ := h
  cases op with
  | addEdge u w => exact ⟨x, hx, rfl⟩
  | delEdge u w => exact ⟨x, hx, rfl⟩
  | split y S₁ S₂ =>
    by_cases hxy : x = y
    · subst hxy
      exact ⟨(x.1, st.fresh), Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨x, Or.inl ⟨hx, hxy⟩, rfl⟩

/-- Every original vertex retains at least one active copy after any edit sequence. -/
theorem exists_copy_applySeq {V : Type*} (G : SimpleGraph V) (σ : EditSeq V) (v : V) :
    ∃ x ∈ (applySeq (GraphState.ofSimpleGraph G) σ).verts, x.1 = v := by
  have hgen : ∀ (st : GraphState V) (τ : EditSeq V),
      (∃ x ∈ st.verts, x.1 = v) → ∃ x ∈ (applySeq st τ).verts, x.1 = v := by
    intro st τ
    induction τ generalizing st with
    | nil => exact id
    | cons op ops ih => exact fun h => ih (applyOp st op) (exists_copy_applyOp st op h)
  exact hgen _ σ ⟨(v, 0), rfl, rfl⟩

end EditProblems

/-! ### Critical Independent Sets and Quotient Graph -/

section CriticalIndependentSets

variable {V : Type*}

/-- Equivalence relation grouping vertices with identical open neighborhoods (`N(u) = N(v)`):
its equivalence classes are the *critical independent sets* of `G` (`main.tex:347-349`). -/
@[expose] def cisSetoid (G : SimpleGraph V) : Setoid V where
  r u v := G.neighborSet u = G.neighborSet v
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Two distinct vertices lie in the same critical independent set iff they are false twins
(`SimpleGraph.IsFalseTwin`, `main.tex:348`). -/
theorem cisSetoid_iff_eq_or_isFalseTwin (G : SimpleGraph V) (u v : V) :
    (cisSetoid G).r u v ↔ u = v ∨ G.IsFalseTwin u v := by
  change G.neighborSet u = G.neighborSet v ↔ u = v ∨ G.IsFalseTwin u v
  constructor
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr ((isFalseTwin_iff_neighborSet_eq (G := G)).mpr ⟨huv, h⟩)
  · rintro (rfl | hft)
    · rfl
    · exact ((isFalseTwin_iff_neighborSet_eq (G := G)).mp hft).2

/-- The type of critical independent sets (nodes of the quotient graph `ℐ`) of `G`
(`main.tex:347-350`). -/
abbrev CIS (G : SimpleGraph V) := Quotient (cisSetoid G)

/-- The canonical projection from a vertex `v` to its critical independent set. -/
@[expose] def toCIS (G : SimpleGraph V) (v : V) : CIS G := Quotient.mk (cisSetoid G) v

/-- The vertex carrier `I : Set V` of a critical independent set node `c : CIS G`. -/
@[expose] def CIS.carrier {G : SimpleGraph V} (c : CIS G) : Set V :=
  {v : V | toCIS G v = c}

/-- Every vertex belongs to the carrier of its own critical independent set. -/
theorem mem_carrier_toCIS (G : SimpleGraph V) (v : V) : v ∈ (toCIS G v).carrier := rfl

/-- Membership in a critical independent set carrier `c.carrier`. -/
theorem CIS.mem_carrier_iff {G : SimpleGraph V} (c : CIS G) (v : V) :
    v ∈ c.carrier ↔ toCIS G v = c := Iff.rfl

/-- Two vertices share a critical independent set iff they have the same open neighborhood. -/
theorem toCIS_eq_iff (G : SimpleGraph V) (u v : V) :
    toCIS G u = toCIS G v ↔ G.neighborSet u = G.neighborSet v :=
  Quotient.eq (r := cisSetoid G)

/-- Every critical independent set is an independent set of `G`. -/
theorem CIS.isIndepSet {G : SimpleGraph V} (c : CIS G) : G.IsIndepSet c.carrier := by
  intro u hu v hv _ huv
  have heq : G.neighborSet u = G.neighborSet v := (toCIS_eq_iff G u v).mp (hu.trans hv.symm)
  have hv_mem : v ∈ G.neighborSet u := huv
  rw [heq] at hv_mem
  exact G.loopless.irrefl v hv_mem

/-- Every critical independent set carrier is nonempty. -/
theorem CIS.carrier_nonempty {G : SimpleGraph V} (c : CIS G) : c.carrier.Nonempty := by
  obtain ⟨v, rfl⟩ := Quotient.exists_rep c
  exact ⟨v, rfl⟩

/-- The *critical independent set quotient graph* `ℐ` of `G`: two nodes `c₁, c₂ : CIS G` are
adjacent iff their representatives are adjacent in `G` (`main.tex:350-352`). -/
@[expose] def cisQuotient (G : SimpleGraph V) : SimpleGraph (CIS G) where
  Adj := Quotient.lift₂ G.Adj fun a₁ b₁ a₂ b₂ ha hb => by
    have h1 : G.Adj a₁ b₁ ↔ G.Adj a₂ b₁ := by
      have : b₁ ∈ G.neighborSet a₁ ↔ b₁ ∈ G.neighborSet a₂ := by rw [ha]
      exact this
    have h2 : G.Adj a₂ b₁ ↔ G.Adj a₂ b₂ := by
      have : a₂ ∈ G.neighborSet b₁ ↔ a₂ ∈ G.neighborSet b₂ := by rw [hb]
      simpa [G.adj_comm] using this
    exact propext (h1.trans h2)
  symm := ⟨fun c₁ c₂ => Quotient.inductionOn₂ c₁ c₂ fun _ _ huv => huv.symm⟩
  loopless := ⟨fun c => Quotient.inductionOn c fun u huu => G.loopless.irrefl u huu⟩

/-- Adjacency in `cisQuotient G` on projected vertices equals adjacency in `G`. -/
@[simp] theorem cisQuotient_adj_toCIS (G : SimpleGraph V) (u v : V) :
    (cisQuotient G).Adj (toCIS G u) (toCIS G v) ↔ G.Adj u v := Iff.rfl

/-- Equivalence between "some edge" and "all edges" between two critical independent sets
(`main.tex:350-351`). -/
theorem cisQuotient_adj_iff_exists {G : SimpleGraph V} (c₁ c₂ : CIS G) :
    (cisQuotient G).Adj c₁ c₂ ↔ ∃ u ∈ c₁.carrier, ∃ v ∈ c₂.carrier, G.Adj u v := by
  obtain ⟨u₀, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨v₀, rfl⟩ := Quotient.exists_rep c₂
  constructor
  · intro h
    exact ⟨u₀, rfl, v₀, rfl, h⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    have hq : (cisQuotient G).Adj (toCIS G u) (toCIS G v) := huv
    rwa [hu, hv] at hq

/-- Equivalence between adjacency in `cisQuotient G` and complete adjacency between carriers
(`main.tex:350-351`). -/
theorem cisQuotient_adj_iff_forall {G : SimpleGraph V} (c₁ c₂ : CIS G) :
    (cisQuotient G).Adj c₁ c₂ ↔ ∀ u ∈ c₁.carrier, ∀ v ∈ c₂.carrier, G.Adj u v := by
  obtain ⟨u₀, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨v₀, rfl⟩ := Quotient.exists_rep c₂
  constructor
  · intro h u hu v hv
    have hq : (cisQuotient G).Adj (toCIS G u) (toCIS G v) := by rwa [hu, hv]
    exact hq
  · intro h
    exact h u₀ rfl v₀ rfl

/-- In a bipartite graph on `V₁ ⊕ V₂`, every non-isolated critical independent set lies entirely in
`V₁` or entirely in `V₂`. -/
theorem CIS.side_const_of_nonisolated {V₁ V₂ : Type*} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hbip : IsBipartitePartition G) {c : CIS G}
    (hnoniso : ∃ c', (cisQuotient G).Adj c c') :
    (∀ v ∈ c.carrier, v.isLeft = true) ∨ (∀ v ∈ c.carrier, v.isLeft = false) := by
  obtain ⟨u₀, hu₀⟩ := c.carrier_nonempty
  obtain ⟨c', hc'⟩ := hnoniso
  obtain ⟨w, hw⟩ := c'.carrier_nonempty
  have hadj0 : G.Adj u₀ w := (cisQuotient_adj_iff_forall c c').mp hc' u₀ hu₀ w hw
  have hne0 := (isBipartitePartition_iff_isLeft_ne.mp hbip) u₀ w hadj0
  cases hu0_side : u₀.isLeft
  · refine Or.inr fun v hv => ?_
    have hadjv : G.Adj v w := (cisQuotient_adj_iff_forall c c').mp hc' v hv w hw
    have hnev := (isBipartitePartition_iff_isLeft_ne.mp hbip) v w hadjv
    cases hv_side : v.isLeft <;> cases hw_side : w.isLeft <;> simp_all
  · refine Or.inl fun v hv => ?_
    have hadjv : G.Adj v w := (cisQuotient_adj_iff_forall c c').mp hc' v hv w hw
    have hnev := (isBipartitePartition_iff_isLeft_ne.mp hbip) v w hadjv
    cases hv_side : v.isLeft <;> cases hw_side : w.isLeft <;> simp_all

end CriticalIndependentSets

end Papers.arxiv_2505_05213
