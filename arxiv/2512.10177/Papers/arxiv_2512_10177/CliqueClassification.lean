module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2512_10177.Defs
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Papers.arxiv_2512_10177.DoubleEdgesAndExamples

/-!
# Clique Classification in Bell Coloring Graphs

This module formalizes Section 3.1 of the paper:
- `S`-cliques and `T`-cliques (`IsSClique`, `IsTClique`), together with the hybrid triangle
  witness (`hybrid_triangle_example`);
- anchor uniqueness for `S`-cliques of order at least `3` (`anchor_uniqueness`);
- edge-realizer dichotomy for triangles (`triangle_realizers`, `cor:triangle_double_edge`);
- cyclic and radial `T`-triangles and split and fused `T`-tetrahedra (`IsCyclicTTriangle`,
  `IsRadialTTriangle`, `IsSplitTTetrahedron`, `IsFusedTTetrahedron`);
- the local `K₅ - e` isomorphism `bellGraph (⊥ : SimpleGraph (Fin 3)) 3 ≃g K₅ - e`
  (`bellGraphBotFin3ThreeIso`);
- triple-vertex and fourth-vertex rigidity lemmas (`triple_vertex`, `fourth_vertex`) and the
  `T`-triangle partition classification (`tTriangle_parts_cases`), setting up the 5-way clique
  classification theorem.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Internal Helpers -/

private theorem eq_of_eraseVertex_eq_of_partOf_eq {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P Q : StablePartition G k} (v : V) (her : P.eraseVertex v = Q.eraseVertex v)
    (hpart : P.partOf v = Q.partOf v) : P = Q := by
  classical
  obtain ⟨R₁, hP, hR₁⟩ := P.exists_cons_partOf v
  obtain ⟨R₂, hQ, hR₂⟩ := Q.exists_cons_partOf v
  have h1 : ∀ s ∈ R₁, v ∉ s := fun s hs ↦ (hR₁ s hs).1
  have h2 : ∀ s ∈ R₂, v ∉ s := fun s hs ↦ (hR₂ s hs).1
  have he1 : P.eraseVertex v = (P.partOf v \ {v}) ::ₘ R₁ := by
    rw [StablePartition.eraseVertex_def, hP, Multiset.map_cons,
      Multiset.map_congr rfl fun s hs ↦
        sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr (h1 s hs)), Multiset.map_id']
  have he2 : Q.eraseVertex v = (Q.partOf v \ {v}) ::ₘ R₂ := by
    rw [StablePartition.eraseVertex_def, hQ, Multiset.map_cons,
      Multiset.map_congr rfl fun s hs ↦
        sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr (h2 s hs)), Multiset.map_id']
  rw [he1, he2, hpart] at her
  exact StablePartition.ext (by rw [hP, hQ, hpart, (Multiset.cons_inj_right _).mp her])

private theorem encard_cases_nonempty {α : Type*} {s : Set α} (hs : s.Nonempty) :
    s.encard = 1 ∨ s.encard = 2 ∨ s.encard = 3 ∨ s.encard = 4 ∨ 5 ≤ s.encard := by
  cases h : s.encard with
  | top => exact Or.inr (Or.inr (Or.inr (Or.inr le_top)))
  | coe n =>
    have hn : n ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.cast_zero] at h
      exact hs.ne_empty (Set.encard_eq_zero.mp h)
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with
      rfl | rfl | rfl | rfl | h5
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.cast_le.mpr h5))))

private def ofFinsetList {V : Type*} {G : SimpleGraph V} (L : List (Finset V)) {k : ℕ}
    (hk : L.length = k) (hdisj : L.Pairwise Disjoint) (hcov : ∀ v : V, ∃ s ∈ L, v ∈ s)
    (hind : ∀ s ∈ L, G.IsIndepSet (s : Set V)) : StablePartition G k where
  parts := (L.map (fun s : Finset V ↦ (s : Set V)) : List (Set V))
  card_parts := by simp [hk]
  pairwise_disjoint := ⟨L.map (fun s : Finset V ↦ (s : Set V)), rfl,
    hdisj.map _ fun _ _ h ↦ Finset.disjoint_coe.mpr h⟩
  exists_mem v := by
    obtain ⟨s, hs, hv⟩ := hcov v
    exact ⟨(s : Set V), Multiset.mem_coe.mpr (List.mem_map_of_mem hs), Finset.mem_coe.mpr hv⟩
  isIndepSet_of_mem := by
    intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ht)
    exact hind s hs

private theorem ofFinsetList_eq_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {L₁ L₂ : List (Finset V)} {hk₁ : L₁.length = k} {hk₂ : L₂.length = k}
    {hd₁ hd₂ hc₁ hc₂ hi₁ hi₂} :
    ofFinsetList (G := G) L₁ hk₁ hd₁ hc₁ hi₁ = ofFinsetList L₂ hk₂ hd₂ hc₂ hi₂ ↔ L₁.Perm L₂ := by
  rw [← StablePartition.parts_inj]
  change Multiset.map (fun s : Finset V ↦ (s : Set V)) (L₁ : Multiset (Finset V)) =
    Multiset.map (fun s : Finset V ↦ (s : Set V)) (L₂ : Multiset (Finset V)) ↔ L₁.Perm L₂
  rw [(Multiset.map_injective Finset.coe_injective).eq_iff, Multiset.coe_eq_coe]

private theorem eraseVertex_ofFinsetList_eq_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {v : V} {L₁ L₂ : List (Finset V)} {hk₁ : L₁.length = k} {hk₂ : L₂.length = k}
    {hd₁ hd₂ hc₁ hc₂ hi₁ hi₂} :
    (ofFinsetList (G := G) L₁ hk₁ hd₁ hc₁ hi₁).eraseVertex v =
      (ofFinsetList (G := G) L₂ hk₂ hd₂ hc₂ hi₂).eraseVertex v ↔
        (L₁.map (·.erase v)).Perm (L₂.map (·.erase v)) := by
  have her : ∀ (L : List (Finset V)) (hk : L.length = k) hd hc hi,
      (ofFinsetList (G := G) L hk hd hc hi).eraseVertex v =
        Multiset.map (fun s : Finset V ↦ (s : Set V)) (L.map (·.erase v) : Multiset (Finset V)) :=
    fun L _ _ _ _ ↦ by
      rw [StablePartition.eraseVertex_def]
      change ((L.map (fun s : Finset V ↦ (s : Set V)) : List (Set V)) : Multiset (Set V)).map
          (· \ {v}) =
        Multiset.map (fun s : Finset V ↦ (s : Set V))
          ((L.map (·.erase v) : List (Finset V)) : Multiset (Finset V))
      simp only [Multiset.map_coe, Multiset.coe_eq_coe, List.map_map]
      have hfn : ((· \ {v}) ∘ fun s : Finset V ↦ (s : Set V)) =
          ((fun s : Finset V ↦ (s : Set V)) ∘ (·.erase v)) := by
        funext s; simp [Finset.coe_erase]
      rw [hfn]
  rw [her, her, (Multiset.map_injective Finset.coe_injective).eq_iff, Multiset.coe_eq_coe]

private noncomputable def bellGraphIsoOfFinsetTable {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (L : W → List (Finset V))
    (hk : ∀ a, (L a).length = k) (hd : ∀ a, (L a).Pairwise Disjoint)
    (hc : ∀ a (v : V), ∃ s ∈ L a, v ∈ s) (hi : ∀ a, ∀ s ∈ L a, G.IsIndepSet (s : Set V))
    (hinj : ∀ a b, (L a).Perm (L b) → a = b)
    (hsurj : ∀ P : StablePartition G k,
      ∃ a : W, P = ofFinsetList (L a) (hk a) (hd a) (hc a) (hi a))
    (hadj : ∀ a b : W,
      (∃ v : V, ¬ (L a).Perm (L b) ∧ ((L a).map (·.erase v)).Perm ((L b).map (·.erase v))) ↔
        H.Adj a b) :
    bellGraph G k ≃g H := by
  let f : W → StablePartition G k := fun a ↦ ofFinsetList (L a) (hk a) (hd a) (hc a) (hi a)
  have hf_inj : Function.Injective f := fun a b h ↦ hinj a b (ofFinsetList_eq_iff.mp h)
  have hf_surj : Function.Surjective f := fun P ↦ by
    obtain ⟨a, rfl⟩ := hsurj P; exact ⟨a, rfl⟩
  let e := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  exact
    { toEquiv := e.symm
      map_rel_iff' := fun {P Q} ↦ by
        obtain ⟨a, rfl⟩ := e.surjective P
        obtain ⟨b, rfl⟩ := e.surjective Q
        change H.Adj (e.symm (e a)) (e.symm (e b)) ↔ (bellGraph G k).Adj (f a) (f b)
        rw [e.symm_apply_apply, e.symm_apply_apply, ← hadj a b]
        simp only [bellGraph_adj, adjAt_iff, f, ne_eq, ofFinsetList_eq_iff,
          eraseVertex_ofFinsetList_eq_iff] }

private theorem surj_of_table_of_le_3 {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (L : W → List (Finset V))
    (hk : ∀ a, (L a).length = k) (hd : ∀ a, (L a).Pairwise Disjoint)
    (hc : ∀ a (v : V), ∃ s ∈ L a, v ∈ s) (hi : ∀ a, ∀ s ∈ L a, G.IsIndepSet (s : Set V))
    (hmem : ∀ c : V → Fin k, (∀ u v, G.Adj u v → c u ≠ c v) →
      ∃ a : W, (List.ofFn fun j : Fin k ↦ Finset.univ.filter (c · = j)).Perm (L a)) :
    ∀ P : StablePartition G k,
      ∃ a : W, P = ofFinsetList (L a) (hk a) (hd a) (hc a) (hi a) := by
  classical
  intro P
  obtain ⟨col, rfl⟩ := P.exists_ofColoring
  obtain ⟨a, hperm⟩ := hmem col fun u v h ↦ col.valid h
  refine ⟨a, StablePartition.ext ?_⟩
  rw [StablePartition.parts_ofColoring]
  have h2 : (ofFinsetList (L a) (hk a) (hd a) (hc a) (hi a)).parts =
      ↑((L a).map (fun s : Finset V ↦ (s : Set V))) := rfl
  rw [h2]
  have hmap : ((List.ofFn fun j : Fin k ↦ Finset.univ.filter (col · = j)).map
      (fun s : Finset V ↦ (s : Set V)) : List (Set V)) =
      List.ofFn fun j : Fin k ↦ ({v : V | col v = j} : Set V) := by
    simp [List.ofFn_eq_map, Finset.coe_filter]
  rw [← hmap, Multiset.coe_eq_coe]
  exact hperm.map (fun s : Finset V ↦ (s : Set V))

/-! ### `S`-cliques and `T`-cliques (`def:S-vs-T`) -/

/-- An `S`-clique in `bellGraph G k` is a clique admitting a single anchor vertex `u : V` that
realizes every edge of the clique (`P ~_u Q` for all distinct `P, Q ∈ K`). -/
def IsSClique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) : Prop :=
  (bellGraph G k).IsClique K ∧ ∃ u : V, K.Pairwise (AdjAt G k u)

/-- Unfolded propositional equality for `IsSClique`. -/
theorem isSClique_def {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) :
    IsSClique K = ((bellGraph G k).IsClique K ∧ ∃ u : V, K.Pairwise (AdjAt G k u)) := by rfl

/-- Characterization of `IsSClique`. -/
@[simp, grind =]
theorem isSClique_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} :
    IsSClique K ↔ (bellGraph G k).IsClique K ∧ ∃ u : V, K.Pairwise (AdjAt G k u) := Iff.rfl

/-- Every `S`-clique is a clique in `bellGraph G k`. -/
theorem IsSClique.isClique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (h : IsSClique K) : (bellGraph G k).IsClique K := h.1

/-- Any subset of an `S`-clique is an `S`-clique. -/
theorem IsSClique.subset {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K₁ K₂ : Set (StablePartition G k)} (hsub : K₁ ⊆ K₂) (h : IsSClique K₂) :
    IsSClique K₁ :=
  ⟨h.1.subset hsub, let ⟨u, hu⟩ := h.2; ⟨u, hu.mono hsub⟩⟩

/-- Equivalent characterization of `IsSClique` without explicitly assuming `IsClique`. -/
theorem isSClique_iff_forall {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} :
    IsSClique K ↔ ∃ u : V, ∀ P ∈ K, ∀ Q ∈ K, P ≠ Q → AdjAt G k u P Q :=
  ⟨fun ⟨_, u, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦
    ⟨fun _ hP _ hQ hne ↦ (hu _ hP _ hQ hne).adj, u, hu⟩⟩

/-- Equivalent characterization of `IsSClique` via equality of `eraseVertex u` across all pairs. -/
theorem isSClique_iff_exists_eraseVertex_eq {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} :
    IsSClique K ↔ ∃ u : V, K.Pairwise fun P Q ↦ P.eraseVertex u = Q.eraseVertex u := by
  rw [isSClique_iff_forall]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, fun _ hP _ hQ hne ↦ (hu _ hP _ hQ hne).eraseVertex_eq⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, fun _ hP _ hQ hne ↦ adjAt_iff.mpr ⟨hne, hu hP hQ hne⟩⟩⟩

/-- Over a nonempty base graph, every singleton `{P}` is an `S`-clique. -/
theorem isSClique_singleton {V : Type*} [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (P : StablePartition G k) : IsSClique ({P} : Set (StablePartition G k)) :=
  ⟨isClique_singleton P, Classical.arbitrary V, Set.pairwise_singleton _ _⟩

/-- Every `2`-element clique `{P, Q}` in `bellGraph G k` is an `S`-clique. -/
theorem isSClique_pair {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P Q : StablePartition G k} (hadj : (bellGraph G k).Adj P Q) :
    IsSClique ({P, Q} : Set (StablePartition G k)) := by
  obtain ⟨u, hu⟩ := bellGraph_adj.mp hadj
  refine ⟨isClique_pair.mpr fun _ ↦ hadj, u, ?_⟩
  rw [Set.pairwise_insert]
  exact ⟨Set.pairwise_singleton _ _, fun _ hmem _ ↦
    let h := Set.mem_singleton_iff.mp hmem
    ⟨h ▸ hu, h ▸ hu.symm⟩⟩

/-- A `T`-clique in `bellGraph G k` is any clique that is not an `S`-clique. -/
def IsTClique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) : Prop :=
  (bellGraph G k).IsClique K ∧ ¬ IsSClique K

/-- Unfolded propositional equality for `IsTClique`. -/
theorem isTClique_def {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) :
    IsTClique K = ((bellGraph G k).IsClique K ∧ ¬ IsSClique K) := by rfl

/-- Characterization of `IsTClique`. -/
@[simp, grind =]
theorem isTClique_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} :
    IsTClique K ↔ (bellGraph G k).IsClique K ∧ ¬ IsSClique K := Iff.rfl

/-- Every `T`-clique is a clique in `bellGraph G k`. -/
theorem IsTClique.isClique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (h : IsTClique K) : (bellGraph G k).IsClique K := h.1

/-- No `T`-clique is an `S`-clique. -/
theorem IsTClique.not_isSClique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (h : IsTClique K) : ¬ IsSClique K := h.2

/-- Any clique in `bellGraph G k` is either an `S`-clique or a `T`-clique (exclusively). -/
theorem isSClique_xor_isTClique_of_isClique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (h : (bellGraph G k).IsClique K) :
    Xor (IsSClique K) (IsTClique K) := by
  by_cases hs : IsSClique K
  · exact Or.inl ⟨hs, fun ht ↦ ht.2 hs⟩
  · exact Or.inr ⟨⟨h, hs⟩, hs⟩

/-- A `3`-clique in `bellGraph G k` that is an `S`-clique. -/
def IsSTriangle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) : Prop :=
  IsSClique K ∧ K.encard = 3

/-- Unfolded propositional equality for `IsSTriangle`. -/
theorem isSTriangle_def {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) :
    IsSTriangle K = (IsSClique K ∧ K.encard = 3) := by rfl

/-- Characterization of `IsSTriangle`. -/
@[simp, grind =]
theorem isSTriangle_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} :
    IsSTriangle K ↔ IsSClique K ∧ K.encard = 3 := Iff.rfl

/-- A `3`-clique in `bellGraph G k` that is a `T`-clique. -/
def IsTTriangle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) : Prop :=
  IsTClique K ∧ K.encard = 3

/-- Unfolded propositional equality for `IsTTriangle`. -/
theorem isTTriangle_def {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) :
    IsTTriangle K = (IsTClique K ∧ K.encard = 3) := by rfl

/-- Characterization of `IsTTriangle`. -/
@[simp, grind =]
theorem isTTriangle_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} :
    IsTTriangle K ↔ IsTClique K ∧ K.encard = 3 := Iff.rfl

/-- Witness from Figure `fig:hybrid_triangle`: in `B₃(K_{1,2} ⊔ K₁)`, an `S`-triangle anchored by
the isolated vertex `3` (`v`) can still have a doubly realized edge witnessed by `0` (`w`). -/
theorem hybrid_triangle_example :
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun a b ↦ (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2))
        symm := ⟨fun _ _ h ↦ by rcases h with h | h <;> [exact Or.inr h; exact Or.inl h]⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> cases h⟩ }
    ∃ P₁ P₂ P₃ : StablePartition G 3,
      P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧
      IsSTriangle ({P₁, P₂, P₃} : Set (StablePartition G 3)) ∧
      AdjAt G 3 (3 : Fin 4) P₁ P₂ ∧ AdjAt G 3 (0 : Fin 4) P₁ P₂ := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2))
      symm := ⟨fun _ _ h ↦ by rcases h with h | h <;> [exact Or.inr h; exact Or.inl h]⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> cases h⟩ }
  let : DecidableRel G.Adj := fun a b ↦ inferInstanceAs
    (Decidable ((a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2))))
  let P₁ : StablePartition G 3 :=
    ofFinsetList [{0, 3}, {1, 2}, ∅] rfl (by decide) (by decide) (by decide)
  let P₂ : StablePartition G 3 :=
    ofFinsetList [{3}, {0}, {1, 2}] rfl (by decide) (by decide) (by decide)
  let P₃ : StablePartition G 3 :=
    ofFinsetList [{0}, {1, 2, 3}, ∅] rfl (by decide) (by decide) (by decide)
  have h12 : P₁ ≠ P₂ := fun h ↦ absurd (ofFinsetList_eq_iff.mp h) (by decide)
  have h13 : P₁ ≠ P₃ := fun h ↦ absurd (ofFinsetList_eq_iff.mp h) (by decide)
  have h23 : P₂ ≠ P₃ := fun h ↦ absurd (ofFinsetList_eq_iff.mp h) (by decide)
  have hv12 : AdjAt G 3 (3 : Fin 4) P₁ P₂ :=
    adjAt_iff.mpr ⟨h12, eraseVertex_ofFinsetList_eq_iff.mpr (by decide)⟩
  have hv13 : AdjAt G 3 (3 : Fin 4) P₁ P₃ :=
    adjAt_iff.mpr ⟨h13, eraseVertex_ofFinsetList_eq_iff.mpr (by decide)⟩
  have hv23 : AdjAt G 3 (3 : Fin 4) P₂ P₃ :=
    adjAt_iff.mpr ⟨h23, eraseVertex_ofFinsetList_eq_iff.mpr (by decide)⟩
  have hw12 : AdjAt G 3 (0 : Fin 4) P₁ P₂ :=
    adjAt_iff.mpr ⟨h12, eraseVertex_ofFinsetList_eq_iff.mpr (by decide)⟩
  have hs : IsSClique ({P₁, P₂, P₃} : Set (StablePartition G 3)) := by
    rw [isSClique_iff_forall]
    refine ⟨3, fun A hA B hB hAB ↦ ?_⟩
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact absurd rfl hAB
    · exact hv12
    · exact hv13
    · exact hv12.symm
    · exact absurd rfl hAB
    · exact hv23
    · exact hv13.symm
    · exact hv23.symm
    · exact absurd rfl hAB
  have hcard : ({P₁, P₂, P₃} : Set (StablePartition G 3)).encard = 3 :=
    Set.encard_eq_three.mpr ⟨P₁, P₂, P₃, h12, h13, h23, rfl⟩
  exact ⟨P₁, P₂, P₃, h12, h13, h23, ⟨hs, hcard⟩, hv12, hw12⟩

/-! ### Anchor Uniqueness and Triangle Realizer Dichotomy -/

/-- Tuple form of Lemma `lem:anchor_uniqueness`: if three distinct partitions `P₁, P₂, P₃` have
`P₁ ~ P₂` and `P₁ ~ P₃` both realized by `a` and by `b`, then `a = b`. -/
theorem anchor_uniqueness_triple {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ : StablePartition G k} (h23 : P₂ ≠ P₃)
    {a b : V} (ha12 : AdjAt G k a P₁ P₂) (ha13 : AdjAt G k a P₁ P₃)
    (hb12 : AdjAt G k b P₁ P₂) (hb13 : AdjAt G k b P₁ P₃) : a = b := by
  by_contra hab
  obtain ⟨_, _, R, _, _, _, h12⟩ := adjAt_double_edge_decomp ha12 hb12 hab
  obtain ⟨_, _, R', _, _, _, h13⟩ := adjAt_double_edge_decomp ha13 hb13 hab
  rcases h12 with ⟨hP₁, hP₂⟩ | ⟨hP₂, hP₁⟩
  · rcases h13 with ⟨hP₁', hP₃⟩ | ⟨hP₃, hP₁'⟩
    · have hR : R = R' := (Multiset.cons_inj_right _).mp
        ((Multiset.cons_inj_right _).mp (hP₁.symm.trans hP₁'))
      exact h23 (StablePartition.ext (by rw [hP₂, hP₃, hR]))
    · have hpart1 := P₁.partOf_eq_of_mem (hP₁ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert a {b})
      have hpart2 := P₁.partOf_eq_of_mem (hP₁' ▸ Multiset.mem_cons_self _ _) rfl
      have hbmem : b ∈ ({a} : Set V) := by
        rw [← hpart2, hpart1]; exact Set.mem_insert_of_mem a rfl
      exact hab (Set.mem_singleton_iff.mp hbmem).symm
  · rcases h13 with ⟨hP₁', hP₃⟩ | ⟨hP₃, hP₁'⟩
    · have hpart1 := P₁.partOf_eq_of_mem (hP₁ ▸ Multiset.mem_cons_self _ _) rfl
      have hpart2 := P₁.partOf_eq_of_mem
        (hP₁' ▸ Multiset.mem_cons_self _ _) (Set.mem_insert a {b})
      have hbmem : b ∈ ({a} : Set V) := by
        rw [← hpart1, hpart2]; exact Set.mem_insert_of_mem a rfl
      exact hab (Set.mem_singleton_iff.mp hbmem).symm
    · have hR : R = R' := (Multiset.cons_inj_right _).mp
        ((Multiset.cons_inj_right _).mp (hP₁.symm.trans hP₁'))
      exact h23 (StablePartition.ext (by rw [hP₂, hP₃, hR]))

/-- Lemma `lem:anchor_uniqueness`: every `S`-clique of order at least `3` in `bellGraph G k` has
a unique anchor vertex. -/
theorem anchor_uniqueness {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : 3 ≤ K.encard) {a b : V}
    (ha : K.Pairwise (AdjAt G k a)) (hb : K.Pairwise (AdjAt G k b)) : a = b := by
  obtain ⟨T, hTK, hT3⟩ := Set.exists_subset_encard_eq hK
  obtain ⟨P₁, P₂, P₃, h12, h13, h23, rfl⟩ := Set.encard_eq_three.mp hT3
  exact anchor_uniqueness_triple h23
    (ha (hTK (Set.mem_insert _ _)) (hTK (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) h12)
    (ha (hTK (Set.mem_insert _ _))
      (hTK (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))) h13)
    (hb (hTK (Set.mem_insert _ _)) (hTK (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) h12)
    (hb (hTK (Set.mem_insert _ _))
      (hTK (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))) h13)

private theorem adjAt_set_subsingleton_of_disjoint_triangle {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {P₁ P₂ P₃ : StablePartition G k}
    (_h12 : (bellGraph G k).Adj P₁ P₂) (h23 : (bellGraph G k).Adj P₂ P₃)
    (h31 : (bellGraph G k).Adj P₃ P₁)
    (hdisj1 : Disjoint {v : V | AdjAt G k v P₁ P₂} {v : V | AdjAt G k v P₂ P₃})
    (hdisj2 : Disjoint {v : V | AdjAt G k v P₃ P₁} {v : V | AdjAt G k v P₁ P₂}) :
    {v : V | AdjAt G k v P₁ P₂}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  obtain ⟨_, _, R, _, _, _, hdecomp⟩ := adjAt_double_edge_decomp ha hb hab
  obtain ⟨v, hv⟩ := bellGraph_adj.mp h31
  obtain ⟨w, hw⟩ := bellGraph_adj.mp h23
  have hva : v ≠ a := fun h ↦ Set.disjoint_left.mp hdisj2 hv (h ▸ ha)
  have hvb : v ≠ b := fun h ↦ Set.disjoint_left.mp hdisj2 hv (h ▸ hb)
  have hwa : w ≠ a := fun h ↦ Set.disjoint_left.mp hdisj1 ha (h ▸ hw)
  have hwb : w ≠ b := fun h ↦ Set.disjoint_left.mp hdisj1 hb (h ▸ hw)
  have h31_a := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq
    hv.symm.eraseVertex_eq hva.symm
  have h23_a := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq
    hw.eraseVertex_eq hwa.symm
  rcases hdecomp with ⟨hP₁, hP₂⟩ | ⟨hP₂, hP₁⟩
  · have hP1a : P₁.partOf a = ({a, b} : Set V) :=
      P₁.partOf_eq_of_mem (hP₁ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert a {b})
    have hP2a : P₂.partOf a = ({a} : Set V) :=
      P₂.partOf_eq_of_mem (hP₂ ▸ Multiset.mem_cons_self _ _) rfl
    have hbP3 : b ∈ P₃.partOf a := by
      have hb1 : b ∈ P₁.partOf a \ {v} := ⟨hP1a ▸ Set.mem_insert_of_mem a rfl, hvb.symm⟩
      rw [h31_a] at hb1; exact hb1.1
    have hb2 : b ∈ P₂.partOf a \ {w} := by rw [h23_a]; exact ⟨hbP3, hwb.symm⟩
    rw [hP2a] at hb2
    exact hab (Set.mem_singleton_iff.mp hb2.1).symm
  · have hP2a : P₂.partOf a = ({a, b} : Set V) :=
      P₂.partOf_eq_of_mem (hP₂ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert a {b})
    have hP1a : P₁.partOf a = ({a} : Set V) :=
      P₁.partOf_eq_of_mem (hP₁ ▸ Multiset.mem_cons_self _ _) rfl
    have hbP3 : b ∈ P₃.partOf a := by
      have hb2 : b ∈ P₂.partOf a \ {w} := ⟨hP2a ▸ Set.mem_insert_of_mem a rfl, hwb.symm⟩
      rw [h23_a] at hb2; exact hb2.1
    have hb1 : b ∈ P₁.partOf a \ {v} := by rw [h31_a]; exact ⟨hbP3, hvb.symm⟩
    rw [hP1a] at hb1
    exact hab (Set.mem_singleton_iff.mp hb1.1).symm

/-- Lemma `lem:triangle_realizers`: for any triangle `{P₁, P₂, P₃}` in `bellGraph G k`, either
`V₁₂ ∩ V₂₃ ∩ V₃₁` is nonempty (`S`-triangle) or `V₁₂, V₂₃, V₃₁` are pairwise disjoint
singletons (`T`-triangle), exclusively. -/
theorem triangle_realizers {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ : StablePartition G k}
    (h12 : (bellGraph G k).Adj P₁ P₂) (h23 : (bellGraph G k).Adj P₂ P₃)
    (h31 : (bellGraph G k).Adj P₃ P₁) :
    let V₁₂ := {v : V | AdjAt G k v P₁ P₂}
    let V₂₃ := {v : V | AdjAt G k v P₂ P₃}
    let V₃₁ := {v : V | AdjAt G k v P₃ P₁}
    Xor ((V₁₂ ∩ V₂₃ ∩ V₃₁).Nonempty ∧ IsSClique ({P₁, P₂, P₃} : Set (StablePartition G k)))
      (Disjoint V₁₂ V₂₃ ∧ Disjoint V₂₃ V₃₁ ∧ Disjoint V₃₁ V₁₂ ∧
        (∃ v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
          V₁₂ = {v₃} ∧ V₂₃ = {v₁} ∧ V₃₁ = {v₂}) ∧
        IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k))) := by
  dsimp only
  set V₁₂ := {v : V | AdjAt G k v P₁ P₂}
  set V₂₃ := {v : V | AdjAt G k v P₂ P₃}
  set V₃₁ := {v : V | AdjAt G k v P₃ P₁}
  have hcl : (bellGraph G k).IsClique ({P₁, P₂, P₃} : Set (StablePartition G k)) := by
    intro A hA B hB hAB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact absurd rfl hAB
    · exact h12
    · exact h31.symm
    · exact h12.symm
    · exact absurd rfl hAB
    · exact h23
    · exact h31
    · exact h23.symm
    · exact absurd rfl hAB
  by_cases hinter : (V₁₂ ∩ V₂₃ ∩ V₃₁).Nonempty
  · obtain ⟨u, ⟨hu12, hu23⟩, hu31⟩ := hinter
    have hs : IsSClique ({P₁, P₂, P₃} : Set (StablePartition G k)) := by
      rw [isSClique_iff_forall]
      refine ⟨u, fun A hA B hB hAB ↦ ?_⟩
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
      · exact absurd rfl hAB
      · exact hu12
      · exact hu31.symm
      · exact hu12.symm
      · exact absurd rfl hAB
      · exact hu23
      · exact hu31
      · exact hu23.symm
      · exact absurd rfl hAB
    exact Or.inl ⟨⟨⟨u, ⟨hu12, hu23⟩, hu31⟩, hs⟩, fun h ↦ h.2.2.2.2.2 hs⟩
  · have hns : ¬ IsSClique ({P₁, P₂, P₃} : Set (StablePartition G k)) := by
      intro hs
      rw [isSClique_iff_forall] at hs
      obtain ⟨u, hu⟩ := hs
      exact hinter ⟨u, ⟨hu P₁ (Set.mem_insert _ _) P₂
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) h12.ne,
        hu P₂ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) P₃
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) h23.ne⟩,
        hu P₃ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) P₁
          (Set.mem_insert _ _) h31.ne⟩
    have hd12 : Disjoint V₁₂ V₂₃ := Set.disjoint_left.mpr fun u hu12 hu23 ↦
      hinter ⟨u, ⟨hu12, hu23⟩, (hu12.trans_of_ne hu23 h31.symm.ne).symm⟩
    have hd23 : Disjoint V₂₃ V₃₁ := Set.disjoint_left.mpr fun u hu23 hu31 ↦
      hinter ⟨u, ⟨(hu23.trans_of_ne hu31 h12.symm.ne).symm, hu23⟩, hu31⟩
    have hd31 : Disjoint V₃₁ V₁₂ := Set.disjoint_left.mpr fun u hu31 hu12 ↦
      hinter ⟨u, ⟨hu12, (hu31.trans_of_ne hu12 h23.symm.ne).symm⟩, hu31⟩
    have hsub12 := adjAt_set_subsingleton_of_disjoint_triangle h12 h23 h31 hd12 hd31
    have hsub23 := adjAt_set_subsingleton_of_disjoint_triangle h23 h31 h12 hd23 hd12
    have hsub31 := adjAt_set_subsingleton_of_disjoint_triangle h31 h12 h23 hd31 hd23
    obtain ⟨v₃, hv₃⟩ := bellGraph_adj.mp h12
    obtain ⟨v₁, hv₁⟩ := bellGraph_adj.mp h23
    obtain ⟨v₂, hv₂⟩ := bellGraph_adj.mp h31
    have hV12 : V₁₂ = {v₃} := hsub12.eq_singleton_of_mem hv₃
    have hV23 : V₂₃ = {v₁} := hsub23.eq_singleton_of_mem hv₁
    have hV31 : V₃₁ = {v₂} := hsub31.eq_singleton_of_mem hv₂
    have hv12 : v₁ ≠ v₂ := fun h ↦ Set.disjoint_left.mp hd23 hv₁ (h ▸ hv₂)
    have hv13 : v₁ ≠ v₃ := fun h ↦ Set.disjoint_left.mp hd12 (h ▸ hv₃) hv₁
    have hv23 : v₂ ≠ v₃ := fun h ↦ Set.disjoint_left.mp hd31 hv₂ (h ▸ hv₃)
    exact Or.inr ⟨⟨hd12, hd23, hd31, ⟨v₁, v₂, v₃, hv12, hv13, hv23, hV12, hV23, hV31⟩,
      ⟨hcl, hns⟩⟩, fun h ↦ hns h.2⟩

/-- A triangle `{P₁, P₂, P₃}` is an `S`-clique if and only if its three edge-realizer sets have
nonempty intersection. -/
theorem isSClique_triangle_iff_inter_nonempty {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ : StablePartition G k}
    (h12 : (bellGraph G k).Adj P₁ P₂) (h23 : (bellGraph G k).Adj P₂ P₃)
    (h31 : (bellGraph G k).Adj P₃ P₁) :
    IsSClique ({P₁, P₂, P₃} : Set (StablePartition G k)) ↔
      ({v : V | AdjAt G k v P₁ P₂} ∩ {v : V | AdjAt G k v P₂ P₃} ∩
        {v : V | AdjAt G k v P₃ P₁}).Nonempty := by
  rcases triangle_realizers h12 h23 h31 with ⟨⟨hne, hs⟩, _⟩ | ⟨⟨_, _, _, _, ht⟩, hnot⟩
  · exact ⟨fun _ ↦ hne, fun _ ↦ hs⟩
  · exact ⟨fun hs ↦ absurd hs ht.not_isSClique, fun hne ↦ absurd hne (fun h ↦ hnot ⟨h, by
      have := h; exfalso; exact ht.not_isSClique (by
        obtain ⟨u, ⟨h1, h2⟩, h3⟩ := h
        rw [isSClique_iff_forall]
        refine ⟨u, fun A hA B hB hAB ↦ ?_⟩
        rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
        · exact absurd rfl hAB
        · exact h1
        · exact h3.symm
        · exact h1.symm
        · exact absurd rfl hAB
        · exact h2
        · exact h3
        · exact h2.symm
        · exact absurd rfl hAB)⟩)⟩

/-- A triangle `{P₁, P₂, P₃}` is a `T`-clique if and only if its three edges are singly realized
by pairwise distinct vertices `v₁, v₂, v₃`. -/
theorem isTClique_triangle_iff_singletons {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ : StablePartition G k}
    (h12 : (bellGraph G k).Adj P₁ P₂) (h23 : (bellGraph G k).Adj P₂ P₃)
    (h31 : (bellGraph G k).Adj P₃ P₁) :
    IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)) ↔
      ∃ v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        {v : V | AdjAt G k v P₁ P₂} = {v₃} ∧
        {v : V | AdjAt G k v P₂ P₃} = {v₁} ∧
        {v : V | AdjAt G k v P₃ P₁} = {v₂} := by
  rcases triangle_realizers h12 h23 h31 with ⟨⟨⟨u, ⟨h1, h2⟩, h3⟩, hs⟩, _⟩ |
      ⟨⟨_, _, _, hex, ht⟩, _⟩
  · refine ⟨fun h ↦ absurd hs h.not_isSClique, ?_⟩
    rintro ⟨v₁, v₂, v₃, hv12, hv13, hv23, he1, he2, he3⟩
    have : u = v₃ := Set.mem_singleton_iff.mp (he1 ▸ h1)
    have : u = v₁ := Set.mem_singleton_iff.mp (he2 ▸ h2)
    exact absurd (‹u = v₁›.symm.trans ‹u = v₃›) hv13
  · exact ⟨fun _ ↦ hex, fun _ ↦ ht⟩

/-- Corollary `cor:triangle_double_edge` (forward): any triangle in `bellGraph G k` having a
doubly realized edge is an `S`-clique. -/
theorem isSClique_triangle_of_double_edge {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ : StablePartition G k}
    (h12 : (bellGraph G k).Adj P₁ P₂) (h23 : (bellGraph G k).Adj P₂ P₃)
    (h31 : (bellGraph G k).Adj P₃ P₁)
    {v w : V} (hvw : v ≠ w) (hv : AdjAt G k v P₁ P₂) (hw : AdjAt G k w P₁ P₂) :
    IsSClique ({P₁, P₂, P₃} : Set (StablePartition G k)) := by
  by_contra hns
  have hcl : (bellGraph G k).IsClique ({P₁, P₂, P₃} : Set (StablePartition G k)) := by
    intro A hA B hB hAB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact absurd rfl hAB | exact h12 | exact h12.symm |
        exact h23 | exact h23.symm | exact h31 | exact h31.symm
  obtain ⟨_, _, u, _, _, _, he1, _, _⟩ :=
    (isTClique_triangle_iff_singletons h12 h23 h31).mp ⟨hcl, hns⟩
  have hv' : v = u := Set.mem_singleton_iff.mp (show v ∈ ({u} : Set V) from he1 ▸ hv)
  have hw' : w = u := Set.mem_singleton_iff.mp (show w ∈ ({u} : Set V) from he1 ▸ hw)
  exact hvw (hv'.trans hw'.symm)

/-- Corollary `cor:triangle_double_edge` (contrapositive): every `T`-triangle `{P₁, P₂, P₃}`
has all three edges singly realized by pairwise distinct vertices. -/
theorem triangle_singly_realized_of_isTClique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ : StablePartition G k}
    (h12 : (bellGraph G k).Adj P₁ P₂) (h23 : (bellGraph G k).Adj P₂ P₃)
    (h31 : (bellGraph G k).Adj P₃ P₁)
    (ht : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k))) :
    {v : V | AdjAt G k v P₁ P₂}.encard = 1 ∧
      {v : V | AdjAt G k v P₂ P₃}.encard = 1 ∧
      {v : V | AdjAt G k v P₃ P₁}.encard = 1 ∧
      Disjoint {v : V | AdjAt G k v P₁ P₂} {v : V | AdjAt G k v P₂ P₃} ∧
      Disjoint {v : V | AdjAt G k v P₂ P₃} {v : V | AdjAt G k v P₃ P₁} ∧
      Disjoint {v : V | AdjAt G k v P₃ P₁} {v : V | AdjAt G k v P₁ P₂} := by
  rcases triangle_realizers h12 h23 h31 with ⟨⟨_, hs⟩, _⟩ |
      ⟨⟨hd1, hd2, hd3, ⟨v₁, v₂, v₃, _, _, _, h1, h2, h3⟩, _⟩, _⟩
  · exact absurd hs ht.not_isSClique
  · exact ⟨by rw [h1, Set.encard_singleton], by rw [h2, Set.encard_singleton],
      by rw [h3, Set.encard_singleton], hd1, hd2, hd3⟩

/-! ### Types of Small `T`-Cliques (`def:T-types`) and `B₃(K̄₃) ≃g K₅ - e` -/

/-- A cyclic `T`-triangle (`def:T-types`): a `T`-triangle `{P₁, P₂, P₃}` with distinct edge
realizers `v₁, v₂, v₃` (`P₁ ~_{v₃} P₂`, `P₂ ~_{v₁} P₃`, `P₃ ~_{v₂} P₁`) such that each `Pᵢ`
contains `{vᵢ}` as a singleton part. -/
def IsCyclicTTriangle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) : Prop :=
  IsTTriangle K ∧
    ∃ (P₁ P₂ P₃ : StablePartition G k) (v₁ v₂ v₃ : V),
      K = {P₁, P₂, P₃} ∧ P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      AdjAt G k v₃ P₁ P₂ ∧ AdjAt G k v₁ P₂ P₃ ∧ AdjAt G k v₂ P₃ P₁ ∧
      ({v₁} : Set V) ∈ P₁.parts ∧ ({v₂} : Set V) ∈ P₂.parts ∧ ({v₃} : Set V) ∈ P₃.parts

/-- Unfolded propositional equality for `IsCyclicTTriangle`. -/
theorem isCyclicTTriangle_def {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) :
    IsCyclicTTriangle K = (IsTTriangle K ∧
      ∃ (P₁ P₂ P₃ : StablePartition G k) (v₁ v₂ v₃ : V),
        K = {P₁, P₂, P₃} ∧ P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧
        v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        AdjAt G k v₃ P₁ P₂ ∧ AdjAt G k v₁ P₂ P₃ ∧ AdjAt G k v₂ P₃ P₁ ∧
        ({v₁} : Set V) ∈ P₁.parts ∧ ({v₂} : Set V) ∈ P₂.parts ∧ ({v₃} : Set V) ∈ P₃.parts) := by
  rfl

/-- Characterization of `IsCyclicTTriangle`. -/
@[simp, grind =]
theorem isCyclicTTriangle_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} :
    IsCyclicTTriangle K ↔ IsTTriangle K ∧
      ∃ (P₁ P₂ P₃ : StablePartition G k) (v₁ v₂ v₃ : V),
        K = {P₁, P₂, P₃} ∧ P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧
        v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        AdjAt G k v₃ P₁ P₂ ∧ AdjAt G k v₁ P₂ P₃ ∧ AdjAt G k v₂ P₃ P₁ ∧
        ({v₁} : Set V) ∈ P₁.parts ∧ ({v₂} : Set V) ∈ P₂.parts ∧ ({v₃} : Set V) ∈ P₃.parts :=
  Iff.rfl

/-- Every cyclic `T`-triangle is a `T`-triangle. -/
theorem IsCyclicTTriangle.isTTriangle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (h : IsCyclicTTriangle K) : IsTTriangle K := h.1

/-- A radial `T`-triangle (`def:T-types`): a `T`-triangle `{P₁, P₂, P₃}` with distinct edge
realizers `v₁, v₂, v₃` (`P₁ ~_{v₃} P₂`, `P₂ ~_{v₁} P₃`, `P₃ ~_{v₂} P₁`) such that one of the
partitions (`P₁`) contains `{v₁, v₂, v₃}` as a part. -/
def IsRadialTTriangle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) : Prop :=
  IsTTriangle K ∧
    ∃ (P₁ P₂ P₃ : StablePartition G k) (v₁ v₂ v₃ : V),
      K = {P₁, P₂, P₃} ∧ P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      AdjAt G k v₃ P₁ P₂ ∧ AdjAt G k v₁ P₂ P₃ ∧ AdjAt G k v₂ P₃ P₁ ∧
      ({v₁, v₂, v₃} : Set V) ∈ P₁.parts

/-- Unfolded propositional equality for `IsRadialTTriangle`. -/
theorem isRadialTTriangle_def {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) :
    IsRadialTTriangle K = (IsTTriangle K ∧
      ∃ (P₁ P₂ P₃ : StablePartition G k) (v₁ v₂ v₃ : V),
        K = {P₁, P₂, P₃} ∧ P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧
        v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        AdjAt G k v₃ P₁ P₂ ∧ AdjAt G k v₁ P₂ P₃ ∧ AdjAt G k v₂ P₃ P₁ ∧
        ({v₁, v₂, v₃} : Set V) ∈ P₁.parts) := by
  rfl

/-- Characterization of `IsRadialTTriangle`. -/
@[simp, grind =]
theorem isRadialTTriangle_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} :
    IsRadialTTriangle K ↔ IsTTriangle K ∧
      ∃ (P₁ P₂ P₃ : StablePartition G k) (v₁ v₂ v₃ : V),
        K = {P₁, P₂, P₃} ∧ P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧
        v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        AdjAt G k v₃ P₁ P₂ ∧ AdjAt G k v₁ P₂ P₃ ∧ AdjAt G k v₂ P₃ P₁ ∧
        ({v₁, v₂, v₃} : Set V) ∈ P₁.parts :=
  Iff.rfl

/-- Every radial `T`-triangle is a `T`-triangle. -/
theorem IsRadialTTriangle.isTTriangle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (h : IsRadialTTriangle K) : IsTTriangle K := h.1

private theorem tTriangle_realizer_mem_triple {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ : StablePartition G k} {v₁ v₂ v₃ : V}
    (ht : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)))
    (hv₃ : AdjAt G k v₃ P₁ P₂) (hv₁ : AdjAt G k v₁ P₂ P₃) (hv₂ : AdjAt G k v₂ P₃ P₁)
    {P Q : StablePartition G k} (hP : P ∈ ({P₁, P₂, P₃} : Set (StablePartition G k)))
    (hQ : Q ∈ ({P₁, P₂, P₃} : Set (StablePartition G k))) (hPQ : P ≠ Q)
    {v : V} (hv : AdjAt G k v P Q) : v = v₁ ∨ v = v₂ ∨ v = v₃ := by
  obtain ⟨u₁, u₂, u₃, _, _, _, he12, he23, he31⟩ :=
    (isTClique_triangle_iff_singletons hv₃.adj hv₁.adj hv₂.adj).mp ht
  have hu3 : v₃ = u₃ := Set.mem_singleton_iff.mp (show v₃ ∈ ({u₃} : Set V) from he12 ▸ hv₃)
  have hu1 : v₁ = u₁ := Set.mem_singleton_iff.mp (show v₁ ∈ ({u₁} : Set V) from he23 ▸ hv₁)
  have hu2 : v₂ = u₂ := Set.mem_singleton_iff.mp (show v₂ ∈ ({u₂} : Set V) from he31 ▸ hv₂)
  rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl
  · exact absurd rfl hPQ
  · exact Or.inr (Or.inr (hu3 ▸ Set.mem_singleton_iff.mp (show v ∈ ({u₃} : Set V) from he12 ▸ hv)))
  · exact Or.inr (Or.inl (hu2 ▸
      Set.mem_singleton_iff.mp (show v ∈ ({u₂} : Set V) from he31 ▸ hv.symm)))
  · exact Or.inr (Or.inr (hu3 ▸
      Set.mem_singleton_iff.mp (show v ∈ ({u₃} : Set V) from he12 ▸ hv.symm)))
  · exact absurd rfl hPQ
  · exact Or.inl (hu1 ▸ Set.mem_singleton_iff.mp (show v ∈ ({u₁} : Set V) from he23 ▸ hv))
  · exact Or.inr (Or.inl (hu2 ▸ Set.mem_singleton_iff.mp (show v ∈ ({u₂} : Set V) from he31 ▸ hv)))
  · exact Or.inl (hu1 ▸ Set.mem_singleton_iff.mp (show v ∈ ({u₁} : Set V) from he23 ▸ hv.symm))
  · exact absurd rfl hPQ

/-- No `T`-triangle is simultaneously cyclic and radial. -/
theorem not_isCyclicTTriangle_and_isRadialTTriangle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) : ¬ (IsCyclicTTriangle K ∧ IsRadialTTriangle K) := by
  rintro ⟨hc, hr⟩
  obtain ⟨hT, P₁, P₂, P₃, v₁, v₂, v₃, hK, hP12, hP13, hP23, hv12, hv13, _,
    hv₃, hv₁, hv₂, hs1, hs2, hs3⟩ := hc
  obtain ⟨_, Q₁, Q₂, Q₃, w₁, w₂, w₃, hK', hQ12, hQ13, hQ23, _, _, _,
    hw₃, hw₁, hw₂, htrip⟩ := hr
  have hT1 : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)) := hK ▸ hT.1
  have hT2 : IsTClique ({Q₁, Q₂, Q₃} : Set (StablePartition G k)) := hK' ▸ hT.1
  have hQ₁ : Q₁ ∈ ({P₁, P₂, P₃} : Set (StablePartition G k)) := by rw [← hK, hK']; simp
  have hw_in : ∀ w ∈ ({w₁, w₂, w₃} : Set V), w = v₁ ∨ w = v₂ ∨ w = v₃ := fun w hw ↦ by
    have hmem : ∀ Q, Q ∈ ({Q₁, Q₂, Q₃} : Set (StablePartition G k)) →
        Q ∈ ({P₁, P₂, P₃} : Set (StablePartition G k)) := fun Q hQ ↦ hK ▸ hK'.symm ▸ hQ
    rcases hw with rfl | rfl | rfl
    · exact tTriangle_realizer_mem_triple hT1 hv₃ hv₁ hv₂
        (hmem Q₂ (by simp)) (hmem Q₃ (by simp)) hQ23 hw₁
    · exact tTriangle_realizer_mem_triple hT1 hv₃ hv₁ hv₂
        (hmem Q₃ (by simp)) (hmem Q₁ (by simp)) hQ13.symm hw₂
    · exact tTriangle_realizer_mem_triple hT1 hv₃ hv₁ hv₂
        (hmem Q₁ (by simp)) (hmem Q₂ (by simp)) hQ12 hw₃
  have hv_in : ∀ v ∈ ({v₁, v₂, v₃} : Set V), v = w₁ ∨ v = w₂ ∨ v = w₃ := fun v hv ↦ by
    have hmem : ∀ P, P ∈ ({P₁, P₂, P₃} : Set (StablePartition G k)) →
        P ∈ ({Q₁, Q₂, Q₃} : Set (StablePartition G k)) := fun P hP ↦ hK' ▸ hK.symm ▸ hP
    rcases hv with rfl | rfl | rfl
    · exact tTriangle_realizer_mem_triple hT2 hw₃ hw₁ hw₂
        (hmem P₂ (by simp)) (hmem P₃ (by simp)) hP23 hv₁
    · exact tTriangle_realizer_mem_triple hT2 hw₃ hw₁ hw₂
        (hmem P₃ (by simp)) (hmem P₁ (by simp)) hP13.symm hv₂
    · exact tTriangle_realizer_mem_triple hT2 hw₃ hw₁ hw₂
        (hmem P₁ (by simp)) (hmem P₂ (by simp)) hP12 hv₃
  have hset : ({w₁, w₂, w₃} : Set V) = {v₁, v₂, v₃} := Set.ext fun x ↦ ⟨hw_in x, hv_in x⟩
  rw [hset] at htrip
  rcases hQ₁ with rfl | rfl | rfl
  · have heq := Q₁.eq_of_mem_of_mem htrip hs1 (Set.mem_insert v₁ _) rfl
    exact hv12 (Set.mem_singleton_iff.mp (heq ▸ Set.mem_insert_of_mem _ (Or.inl rfl))).symm
  · have heq := Q₁.eq_of_mem_of_mem htrip hs2 (Set.mem_insert_of_mem _ (Or.inl rfl)) rfl
    exact hv12 (Set.mem_singleton_iff.mp (heq ▸ Set.mem_insert _ _))
  · have heq := Q₁.eq_of_mem_of_mem htrip hs3 (Set.mem_insert_of_mem _ (Or.inr rfl)) rfl
    exact hv13 (Set.mem_singleton_iff.mp (heq ▸ Set.mem_insert _ _))

private theorem sdiff_singleton_encard_three {α : Type*} {K : Set α} (h4 : K.encard = 4)
    {P : α} (hP : P ∈ K) : (K \ {P}).encard = 3 := by
  have hadd := Set.encard_sdiff_singleton_add_one hP
  rw [h4] at hadd
  cases h : (K \ {P}).encard with
  | top => simp [h] at hadd
  | coe n =>
    rw [h] at hadd
    have hn : n + 1 = 4 := by exact_mod_cast hadd
    rw [show n = 3 by omega]; rfl

private theorem subset_encard_three_of_encard_four {α : Type*} {K T : Set α}
    (h4 : K.encard = 4) (hTK : T ⊆ K) (hT3 : T.encard = 3) :
    ∃ P ∈ K, T = K \ {P} := by
  have hdiff : (K \ T).encard = 1 := by
    have hadd := Set.encard_sdiff_add_encard_of_subset hTK
    rw [hT3, h4] at hadd
    cases hd : (K \ T).encard with
    | top => simp [hd] at hadd
    | coe n =>
      rw [hd] at hadd
      have hn : n + 3 = 4 := by exact_mod_cast hadd
      rw [show n = 1 by omega]; rfl
  obtain ⟨P, hPs⟩ := Set.encard_eq_one.mp hdiff
  refine ⟨P, (hPs.symm.subset rfl).1, Set.ext fun Q ↦ ⟨fun hQ ↦ ⟨hTK hQ, fun hQP ↦ ?_⟩,
    fun ⟨hQK, hQP⟩ ↦ by_contra fun hQT ↦ hQP (Set.mem_singleton_iff.mp (hPs ▸ ⟨hQK, hQT⟩))⟩⟩
  rw [Set.mem_singleton_iff.mp hQP] at hQ
  exact (hPs.symm.subset rfl).2 hQ

/-- A fused `T`-tetrahedron (`def:T-types`): a `4`-clique in `bellGraph G k` whose four
`3`-subsets are all `T`-triangles. -/
def IsFusedTTetrahedron {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) : Prop :=
  (bellGraph G k).IsClique K ∧ K.encard = 4 ∧
    ∀ T ⊆ K, T.encard = 3 → IsTTriangle T

/-- Unfolded propositional equality for `IsFusedTTetrahedron`. -/
theorem isFusedTTetrahedron_def {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) :
    IsFusedTTetrahedron K = ((bellGraph G k).IsClique K ∧ K.encard = 4 ∧
      ∀ T ⊆ K, T.encard = 3 → IsTTriangle T) := by rfl

/-- Characterization of `IsFusedTTetrahedron`. -/
@[simp, grind =]
theorem isFusedTTetrahedron_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} :
    IsFusedTTetrahedron K ↔ (bellGraph G k).IsClique K ∧ K.encard = 4 ∧
      ∀ T ⊆ K, T.encard = 3 → IsTTriangle T := Iff.rfl

/-- Vertex-deletion characterization of `IsFusedTTetrahedron`: every `3`-subset of `K` has the
form `K \ {P}` for `P ∈ K`. -/
theorem isFusedTTetrahedron_iff_forall_erase {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} :
    IsFusedTTetrahedron K ↔ (bellGraph G k).IsClique K ∧ K.encard = 4 ∧
      ∀ P ∈ K, IsTTriangle (K \ {P}) :=
  ⟨fun ⟨hcl, h4, hT⟩ ↦ ⟨hcl, h4, fun _ hP ↦
      hT _ Set.sdiff_subset (sdiff_singleton_encard_three h4 hP)⟩,
    fun ⟨hcl, h4, hP⟩ ↦ ⟨hcl, h4, fun _ hTK hT3 ↦
      let ⟨P, hPK, hTeq⟩ := subset_encard_three_of_encard_four h4 hTK hT3
      hTeq ▸ hP P hPK⟩⟩

/-- Every fused `T`-tetrahedron is a `T`-clique. -/
theorem IsFusedTTetrahedron.isTClique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (h : IsFusedTTetrahedron K) : IsTClique K := by
  refine ⟨h.1, fun hs ↦ ?_⟩
  obtain ⟨P, hP⟩ := Set.nonempty_of_encard_ne_zero (by rw [h.2.1]; simp)
  exact ((isFusedTTetrahedron_iff_forall_erase.mp h).2.2 P hP).1.not_isSClique
    (hs.subset Set.sdiff_subset)

/-- A split `T`-tetrahedron (`def:T-types`): a `4`-clique in `bellGraph G k` whose four
`3`-subsets consist of one `T`-triangle (`K \ {P₀}`) and three `S`-triangles (`K \ {P}` for
`P ∈ K \ {P₀}`). -/
def IsSplitTTetrahedron {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) : Prop :=
  (bellGraph G k).IsClique K ∧ K.encard = 4 ∧
    ∃ P₀ ∈ K, IsTTriangle (K \ {P₀}) ∧ ∀ P ∈ K, P ≠ P₀ → IsSTriangle (K \ {P})

/-- Unfolded propositional equality for `IsSplitTTetrahedron`. -/
theorem isSplitTTetrahedron_def {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) :
    IsSplitTTetrahedron K = ((bellGraph G k).IsClique K ∧ K.encard = 4 ∧
      ∃ P₀ ∈ K, IsTTriangle (K \ {P₀}) ∧ ∀ P ∈ K, P ≠ P₀ → IsSTriangle (K \ {P})) := by rfl

/-- Characterization of `IsSplitTTetrahedron`. -/
@[simp, grind =]
theorem isSplitTTetrahedron_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} :
    IsSplitTTetrahedron K ↔ (bellGraph G k).IsClique K ∧ K.encard = 4 ∧
      ∃ P₀ ∈ K, IsTTriangle (K \ {P₀}) ∧ ∀ P ∈ K, P ≠ P₀ → IsSTriangle (K \ {P}) := Iff.rfl

/-- Every split `T`-tetrahedron has exactly `3` `S`-triangles and `1` `T`-triangle among its
`3`-subsets. -/
theorem isSplitTTetrahedron_encard_triangles {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (h : IsSplitTTetrahedron K) :
    {T : Set (StablePartition G k) | T ⊆ K ∧ T.encard = 3 ∧ IsSTriangle T}.encard = 3 ∧
      {T : Set (StablePartition G k) | T ⊆ K ∧ T.encard = 3 ∧ IsTTriangle T}.encard = 1 := by
  rcases h with ⟨_, h4, P₀, hP₀, hT0, hS⟩
  have hinj : Set.InjOn (fun P : StablePartition G k ↦ K \ {P}) K := fun A hA B _ heq ↦
    by_contra fun hAB ↦ by
      dsimp only at heq
      have hmem : A ∈ K \ {B} := ⟨hA, hAB⟩
      rw [← heq] at hmem
      exact hmem.2 rfl
  have hTset : {T : Set (StablePartition G k) | T ⊆ K ∧ T.encard = 3 ∧ IsTTriangle T} =
      {K \ {P₀}} := by
    ext T; refine ⟨fun ⟨hTK, hT3, hTT⟩ ↦ ?_, fun hTeq ↦ ?_⟩
    · obtain ⟨P, hPK, rfl⟩ := subset_encard_three_of_encard_four h4 hTK hT3
      by_cases hPP₀ : P = P₀
      · rw [Set.mem_singleton_iff, hPP₀]
      · exact absurd (hS P hPK hPP₀).1 hTT.1.not_isSClique
    · rw [Set.mem_singleton_iff.mp hTeq]
      exact ⟨Set.sdiff_subset, sdiff_singleton_encard_three h4 hP₀, hT0⟩
  have hSset : {T : Set (StablePartition G k) | T ⊆ K ∧ T.encard = 3 ∧ IsSTriangle T} =
      (fun P ↦ K \ {P}) '' (K \ {P₀}) := by
    ext T; refine ⟨fun ⟨hTK, hT3, hST⟩ ↦ ?_, fun ⟨P, ⟨hPK, hPP₀⟩, hTeq⟩ ↦ ?_⟩
    · obtain ⟨P, hPK, rfl⟩ := subset_encard_three_of_encard_four h4 hTK hT3
      refine ⟨P, ⟨hPK, fun hPP₀ ↦ ?_⟩, rfl⟩
      rw [hPP₀] at hST; exact hT0.1.not_isSClique hST.1
    · rw [← hTeq]
      exact ⟨Set.sdiff_subset, sdiff_singleton_encard_three h4 hPK, hS P hPK hPP₀⟩
  refine ⟨?_, by rw [hTset, Set.encard_singleton]⟩
  rw [hSset, (hinj.mono Set.sdiff_subset).encard_image]
  exact sdiff_singleton_encard_three h4 hP₀

/-- Every split `T`-tetrahedron is a `T`-clique. -/
theorem IsSplitTTetrahedron.isTClique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (h : IsSplitTTetrahedron K) : IsTClique K := by
  refine ⟨h.1, fun hs ↦ ?_⟩
  rcases h with ⟨_, _, P₀, _, hT0, _⟩
  exact hT0.1.not_isSClique (hs.subset Set.sdiff_subset)

/-- No `4`-clique is both a split `T`-tetrahedron and a fused `T`-tetrahedron. -/
theorem not_isSplitTTetrahedron_and_isFusedTTetrahedron {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) :
    ¬ (IsSplitTTetrahedron K ∧ IsFusedTTetrahedron K) := by
  rintro ⟨⟨_, _, P₀, hP₀, _, hS⟩, hf⟩
  have hne : (K \ {P₀}).Nonempty := Set.nonempty_of_encard_ne_zero
    (by rw [sdiff_singleton_encard_three hf.2.1 hP₀]; simp)
  obtain ⟨P, hPK, hPP₀⟩ := hne
  exact ((isFusedTTetrahedron_iff_forall_erase.mp hf).2.2 P hPK).1.not_isSClique
    (hS P hPK hPP₀).1

/-- Figure `fig:K5-minus-edge`: the Bell `3`-coloring graph of the edgeless graph on `3` vertices
is isomorphic to `K₅ - e` (`0` = all-singleton, `1,2,3` = pair+singleton, `4` = triple). -/
noncomputable def bellGraphBotFin3ThreeIso :
    bellGraph (⊥ : SimpleGraph (Fin 3)) 3 ≃g
      (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 4)} :=
  bellGraphIsoOfFinsetTable
    (![[{0}, {1}, {2}], [{0}, {1, 2}, ∅], [{1}, {0, 2}, ∅], [{2}, {0, 1}, ∅], [{0, 1, 2}, ∅, ∅]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (surj_of_table_of_le_3 _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide)

/-! ### Structure of `T`-Triangles (`lem:triple_vertex`) and Fourth-Vertex (`lem:fourth_vertex`) -/

private theorem partOf_notMem_of_tTriangle_step {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ : StablePartition G k} {v₁ v₂ v₃ : V}
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃)
    (hv₃ : AdjAt G k v₃ P₁ P₂) (hv₁ : AdjAt G k v₁ P₂ P₃) (hv₂ : AdjAt G k v₂ P₃ P₁)
    {x : V} (hx : x ∉ ({v₁, v₂, v₃} : Set V)) :
    v₁ ∉ P₁.partOf x ∧ v₁ ∉ P₂.partOf x ∧ v₁ ∉ P₃.partOf x := by
  have hx1 : x ≠ v₁ := fun h ↦ hx (Set.mem_insert_iff.mpr (Or.inl h))
  have hx2 : x ≠ v₂ := fun h ↦ hx (Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl h)))
  have hx3 : x ≠ v₃ := fun h ↦ hx (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h))
  have h12 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq hv₃.eraseVertex_eq hx3
  have h23 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq hv₁.eraseVertex_eq hx1
  have h31 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq hv₂.eraseVertex_eq hx2
  have hiff12 : v₁ ∈ P₁.partOf x ↔ v₁ ∈ P₂.partOf x := by
    constructor <;> intro h
    · exact (h12 ▸ ⟨h, hv13⟩ : v₁ ∈ P₂.partOf x \ {v₃}).1
    · exact (h12.symm ▸ ⟨h, hv13⟩ : v₁ ∈ P₁.partOf x \ {v₃}).1
  have hiff31 : v₁ ∈ P₃.partOf x ↔ v₁ ∈ P₁.partOf x := by
    constructor <;> intro h
    · exact (h31 ▸ ⟨h, hv12⟩ : v₁ ∈ P₁.partOf x \ {v₂}).1
    · exact (h31.symm ▸ ⟨h, hv12⟩ : v₁ ∈ P₃.partOf x \ {v₂}).1
  have hnot2 : v₁ ∉ P₂.partOf x := by
    intro h2
    have h3 : v₁ ∈ P₃.partOf x := hiff31.mpr (hiff12.mpr h2)
    have hpart_x : P₂.partOf x = P₃.partOf x := by
      ext y; by_cases hy : y = v₁
      · subst hy; exact ⟨fun _ ↦ h3, fun _ ↦ h2⟩
      · constructor <;> intro hmem
        · exact (h23 ▸ ⟨hmem, hy⟩ : y ∈ P₃.partOf x \ {v₁}).1
        · exact (h23.symm ▸ ⟨hmem, hy⟩ : y ∈ P₂.partOf x \ {v₁}).1
    have hpart_v1 : P₂.partOf v₁ = P₃.partOf v₁ := by
      rw [P₂.partOf_eq_of_mem (P₂.partOf_mem x) h2,
        P₃.partOf_eq_of_mem (P₃.partOf_mem x) h3, hpart_x]
    exact hv₁.ne (eq_of_eraseVertex_eq_of_partOf_eq v₁ hv₁.eraseVertex_eq hpart_v1)
  exact ⟨fun h1 ↦ hnot2 (hiff12.mp h1), hnot2, fun h3 ↦ hnot2 (hiff12.mp (hiff31.mp h3))⟩

private theorem tTriangle_partOf_compl {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ : StablePartition G k} {v₁ v₂ v₃ : V}
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (hv₃ : AdjAt G k v₃ P₁ P₂) (hv₁ : AdjAt G k v₁ P₂ P₃) (hv₂ : AdjAt G k v₂ P₃ P₁) :
    (∀ x ∉ ({v₁, v₂, v₃} : Set V),
      P₁.partOf x ⊆ ({v₁, v₂, v₃} : Set V)ᶜ ∧
      P₂.partOf x ⊆ ({v₁, v₂, v₃} : Set V)ᶜ ∧
      P₃.partOf x ⊆ ({v₁, v₂, v₃} : Set V)ᶜ ∧
      P₁.partOf x = P₂.partOf x ∧ P₂.partOf x = P₃.partOf x) ∧
    (∀ u ∈ ({v₁, v₂, v₃} : Set V),
      P₁.partOf u ⊆ {v₁, v₂, v₃} ∧
      P₂.partOf u ⊆ {v₁, v₂, v₃} ∧
      P₃.partOf u ⊆ {v₁, v₂, v₃}) := by
  have hc : ∀ x ∉ ({v₁, v₂, v₃} : Set V),
      P₁.partOf x ⊆ ({v₁, v₂, v₃} : Set V)ᶜ ∧
      P₂.partOf x ⊆ ({v₁, v₂, v₃} : Set V)ᶜ ∧
      P₃.partOf x ⊆ ({v₁, v₂, v₃} : Set V)ᶜ ∧
      P₁.partOf x = P₂.partOf x ∧ P₂.partOf x = P₃.partOf x := by
    intro x hx
    have h1 := partOf_notMem_of_tTriangle_step hv12 hv13 hv₃ hv₁ hv₂ hx
    have hx' : x ∉ ({v₂, v₃, v₁} : Set V) := fun h ↦ by
      apply hx; rcases h with rfl | rfl | rfl <;> simp
    have h2 := partOf_notMem_of_tTriangle_step hv23 hv12.symm hv₁ hv₂ hv₃ hx'
    have hx'' : x ∉ ({v₃, v₁, v₂} : Set V) := fun h ↦ by
      apply hx; rcases h with rfl | rfl | rfl <;> simp
    have h3 := partOf_notMem_of_tTriangle_step hv13.symm hv23.symm hv₂ hv₃ hv₁ hx''
    have hs1 : P₁.partOf x ⊆ ({v₁, v₂, v₃} : Set V)ᶜ := fun y hy hyT ↦ by
      rcases hyT with rfl | rfl | rfl
      · exact h1.1 hy
      · exact h2.2.2 hy
      · exact h3.2.1 hy
    have hs2 : P₂.partOf x ⊆ ({v₁, v₂, v₃} : Set V)ᶜ := fun y hy hyT ↦ by
      rcases hyT with rfl | rfl | rfl
      · exact h1.2.1 hy
      · exact h2.1 hy
      · exact h3.2.2 hy
    have hs3 : P₃.partOf x ⊆ ({v₁, v₂, v₃} : Set V)ᶜ := fun y hy hyT ↦ by
      rcases hyT with rfl | rfl | rfl
      · exact h1.2.2 hy
      · exact h2.2.1 hy
      · exact h3.1 hy
    have hx1 : x ≠ v₁ := fun h ↦ hx (h ▸ Set.mem_insert _ _)
    have hx3 : x ≠ v₃ := fun h ↦ hx (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have he12 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq hv₃.eraseVertex_eq hx3
    have he23 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq hv₁.eraseVertex_eq hx1
    have hp12 : P₁.partOf x = P₂.partOf x := by
      rw [← sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr h3.2.1),
        ← sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr h3.2.2)]; exact he12
    have hp23 : P₂.partOf x = P₃.partOf x := by
      rw [← sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr h1.2.1),
        ← sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr h1.2.2)]; exact he23
    exact ⟨hs1, hs2, hs3, hp12, hp23⟩
  refine ⟨hc, fun u _ ↦ ?_⟩
  refine ⟨fun x hx ↦ by_contra fun hxT ↦ ?_,
    fun x hx ↦ by_contra fun hxT ↦ ?_,
    fun x hx ↦ by_contra fun hxT ↦ ?_⟩
  · have := (hc x hxT).1; rw [P₁.partOf_eq_of_mem (P₁.partOf_mem u) hx] at this
    exact this (P₁.mem_partOf_self u) ‹_›
  · have := (hc x hxT).2.1; rw [P₂.partOf_eq_of_mem (P₂.partOf_mem u) hx] at this
    exact this (P₂.mem_partOf_self u) ‹_›
  · have := (hc x hxT).2.2.1; rw [P₃.partOf_eq_of_mem (P₃.partOf_mem u) hx] at this
    exact this (P₃.mem_partOf_self u) ‹_›

private theorem tTriangle_adjAt_edge_cases {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P Q : StablePartition G k} {a b c : V} (_hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hc : AdjAt G k c P Q) (hna : ¬ AdjAt G k a P Q) (hnb : ¬ AdjAt G k b P Q)
    (hPsub : ∀ u ∈ ({a, b, c} : Set V), P.partOf u ⊆ {a, b, c})
    (hQcompl : ∀ x ∉ ({a, b, c} : Set V), c ∉ Q.partOf x) :
    ∃ R : Multiset (Set V), (∀ s ∈ R, s ⊆ ({a, b, c} : Set V)ᶜ) ∧
      ((P.parts = ({a, b, c} : Set V) ::ₘ ∅ ::ₘ R ∧
          Q.parts = ({a, b} : Set V) ::ₘ ({c} : Set V) ::ₘ R) ∨
       (P.parts = ({a, b} : Set V) ::ₘ ({c} : Set V) ::ₘ R ∧
          Q.parts = ({a, b, c} : Set V) ::ₘ ∅ ::ₘ R) ∨
       (P.parts = ({a} : Set V) ::ₘ ({b, c} : Set V) ::ₘ R ∧
          Q.parts = ({b} : Set V) ::ₘ ({a, c} : Set V) ::ₘ R) ∨
       (P.parts = ({b} : Set V) ::ₘ ({a, c} : Set V) ::ₘ R ∧
          Q.parts = ({a} : Set V) ::ₘ ({b, c} : Set V) ::ₘ R)) := by
  obtain ⟨V₁, V₂, R, hV12, hc1, hc2, hP, hQ⟩ := adjAt_iff_exists_parts.mp hc
  have hV1sub : V₁ ⊆ {a, b} := fun x hx ↦ by
    have hxP : x ∈ P.partOf c := by
      rw [P.partOf_eq_of_mem (hP ▸ Multiset.mem_cons_self _ _) (Set.mem_insert c V₁)]
      exact Set.mem_insert_of_mem c hx
    rcases hPsub c (by simp) hxP with hxa | hxb | hxc
    · exact hxa ▸ Set.mem_insert a {b}
    · exact hxb ▸ Set.mem_insert_of_mem a rfl
    · exact absurd (hxc ▸ hx) hc1
  have hV2sub : V₂ ⊆ {a, b} := fun x hx ↦ by
    by_contra hxab
    have hxT : x ∉ ({a, b, c} : Set V) := fun h ↦ by
      rcases h with hxa | hxb | hxc
      · exact hxab (hxa ▸ Set.mem_insert a {b})
      · exact hxab (hxb ▸ Set.mem_insert_of_mem a rfl)
      · exact hc2 (hxc ▸ hx)
    have hxQ : x ∈ insert c V₂ := Set.mem_insert_of_mem c hx
    have hqeq := Q.partOf_eq_of_mem (hQ ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) hxQ
    exact hQcompl x hxT (hqeq ▸ Set.mem_insert c V₂)
  have hdisj : Disjoint V₁ V₂ := by
    have hd := P.pairwise_disjoint.forall (hP ▸ Multiset.mem_cons_self _ _)
      (hP ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      (fun (heq : insert c V₁ = V₂) ↦ hc2 (heq ▸ Set.mem_insert c V₁))
    exact hd.mono (Set.subset_insert c V₁) Set.Subset.rfl
  classical
  have hRsub : V₁ ∪ V₂ = {a, b} → ∀ s ∈ R, s ⊆ ({a, b, c} : Set V)ᶜ := fun huv s hs x hxs hxT ↦ by
    have hmem1 : insert c V₁ ∈ P.parts := hP ▸ Multiset.mem_cons_self _ _
    have hmem2 : V₂ ∈ P.parts := hP ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    have hmems : s ∈ P.parts :=
      hP ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs)
    have hmem_union : x ∈ insert c V₁ ∨ x ∈ V₂ := by
      rcases hxT with hxa | hxb | hxc
      · rcases (show x ∈ V₁ ∪ V₂ from huv.symm ▸ hxa ▸ Set.mem_insert a {b}) with hx1 | hx2
        · exact Or.inl (Set.mem_insert_of_mem c hx1)
        · exact Or.inr hx2
      · rcases (show x ∈ V₁ ∪ V₂ from huv.symm ▸ hxb ▸ Set.mem_insert_of_mem a rfl) with
          hx1 | hx2
        · exact Or.inl (Set.mem_insert_of_mem c hx1)
        · exact Or.inr hx2
      · exact Or.inl (hxc ▸ Set.mem_insert c V₁)
    rcases hmem_union with hx1 | hx2
    · have heq : insert c V₁ = s := P.eq_of_mem_of_mem hmem1 hmems hx1 hxs
      have hcnt := P.count_eq_one_of_nonempty hmem1 ⟨x, hx1⟩
      have hpos : 0 < R.count (insert c V₁) := heq ▸ Multiset.count_pos.mpr hs
      rw [hP, Multiset.count_cons_self, Multiset.count_cons] at hcnt
      omega
    · have heq : V₂ = s := P.eq_of_mem_of_mem hmem2 hmems hx2 hxs
      have hcnt := P.count_eq_one_of_nonempty hmem2 ⟨x, hx2⟩
      have hne : V₂ ≠ insert c V₁ := fun h ↦ hc2 (h ▸ Set.mem_insert c V₁)
      have hpos : 0 < R.count V₂ := heq ▸ Multiset.count_pos.mpr hs
      rw [hP, Multiset.count_cons_of_ne hne, Multiset.count_cons_self] at hcnt
      omega
  have hAdj_pair : ∀ u : V, u ≠ c →
      ((V₁ = {u} ∧ V₂ = ∅) ∨ (V₁ = ∅ ∧ V₂ = {u})) → AdjAt G k u P Q := by
    intro u huc hcase
    refine (adjAt_and_adjAt_iff_decomp huc.symm).mpr ⟨R, ?_⟩ |>.2
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [hP, Set.pair_comm]
      · rw [hQ, show insert c (∅ : Set V) = {c} by ext; simp, Multiset.cons_swap]
    · refine Or.inr ⟨?_, ?_⟩
      · rw [hQ, Set.pair_comm, Multiset.cons_swap]
      · rw [hP, show insert c (∅ : Set V) = {c} by ext; simp, Multiset.cons_swap]
  have hV_set : (V₁ = {a, b} ∧ V₂ = ∅) ∨ (V₁ = ∅ ∧ V₂ = {a, b}) ∨
      (V₁ = {a} ∧ V₂ = {b}) ∨ (V₁ = {b} ∧ V₂ = {a}) := by
    by_cases ha1 : a ∈ V₁ <;> by_cases hb1 : b ∈ V₁
    · have hV1 : V₁ = {a, b} := Set.Subset.antisymm hV1sub fun x hx ↦
        (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ ha1)
          (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hb1)
      have hV2 : V₂ = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
        Set.disjoint_left.mp hdisj (hV1 ▸ hV2sub hx) hx
      exact Or.inl ⟨hV1, hV2⟩
    · have hV1 : V₁ = {a} := Set.Subset.antisymm
        (fun x hx ↦ (hV1sub hx).elim id fun h ↦ absurd (h ▸ hx) hb1)
        (Set.singleton_subset_iff.mpr ha1)
      have ha2 : a ∉ V₂ := Set.disjoint_left.mp hdisj ha1
      by_cases hb2 : b ∈ V₂
      · have hV2 : V₂ = {b} := Set.Subset.antisymm
          (fun x hx ↦ (hV2sub hx).elim (fun h ↦ absurd (h ▸ hx) ha2) id)
          (Set.singleton_subset_iff.mpr hb2)
        exact Or.inr (Or.inr (Or.inl ⟨hV1, hV2⟩))
      · have hV2 : V₂ = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
          (hV2sub hx).elim (fun h ↦ ha2 (h ▸ hx)) (fun h ↦ hb2 (h ▸ hx))
        exact absurd (hAdj_pair a hac (Or.inl ⟨hV1, hV2⟩)) hna
    · have hV1 : V₁ = {b} := Set.Subset.antisymm
        (fun x hx ↦ (hV1sub hx).elim (fun h ↦ absurd (h ▸ hx) ha1) id)
        (Set.singleton_subset_iff.mpr hb1)
      have hb2 : b ∉ V₂ := Set.disjoint_left.mp hdisj hb1
      by_cases ha2 : a ∈ V₂
      · have hV2 : V₂ = {a} := Set.Subset.antisymm
          (fun x hx ↦ (hV2sub hx).elim id (fun h ↦ absurd (h ▸ hx) hb2))
          (Set.singleton_subset_iff.mpr ha2)
        exact Or.inr (Or.inr (Or.inr ⟨hV1, hV2⟩))
      · have hV2 : V₂ = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
          (hV2sub hx).elim (fun h ↦ ha2 (h ▸ hx)) (fun h ↦ hb2 (h ▸ hx))
        exact absurd (hAdj_pair b hbc (Or.inl ⟨hV1, hV2⟩)) hnb
    · have hV1 : V₁ = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
        (hV1sub hx).elim (fun h ↦ ha1 (h ▸ hx)) (fun h ↦ hb1 (h ▸ hx))
      by_cases ha2 : a ∈ V₂ <;> by_cases hb2 : b ∈ V₂
      · have hV2 : V₂ = {a, b} := Set.Subset.antisymm hV2sub fun x hx ↦
          (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ ha2)
            (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hb2)
        exact Or.inr (Or.inl ⟨hV1, hV2⟩)
      · have hV2 : V₂ = {a} := Set.Subset.antisymm
          (fun x hx ↦ (hV2sub hx).elim id fun h ↦ absurd (h ▸ hx) hb2)
          (Set.singleton_subset_iff.mpr ha2)
        exact absurd (hAdj_pair a hac (Or.inr ⟨hV1, hV2⟩)) hna
      · have hV2 : V₂ = {b} := Set.Subset.antisymm
          (fun x hx ↦ (hV2sub hx).elim (fun h ↦ absurd (h ▸ hx) ha2) id)
          (Set.singleton_subset_iff.mpr hb2)
        exact absurd (hAdj_pair b hbc (Or.inr ⟨hV1, hV2⟩)) hnb
      · have hV2 : V₂ = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
          (hV2sub hx).elim (fun h ↦ ha2 (h ▸ hx)) (fun h ↦ hb2 (h ▸ hx))
        exact absurd (hV1.trans hV2.symm) hV12
  rcases hV_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨R, hRsub (by simp), Or.inl ⟨?_, ?_⟩⟩
    · rw [hP, show insert c ({a, b} : Set V) = {a, b, c} by ext; simp; tauto]
    · rw [hQ, show insert c (∅ : Set V) = {c} by ext; simp]
  · refine ⟨R, hRsub (by simp), Or.inr (Or.inl ⟨?_, ?_⟩)⟩
    · rw [hP, show insert c (∅ : Set V) = {c} by ext; simp, Multiset.cons_swap]
    · rw [hQ, show insert c ({a, b} : Set V) = {a, b, c} by ext; simp; tauto, Multiset.cons_swap]
  · refine ⟨R, hRsub (by ext; simp [or_comm]), Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
    · rw [hP, show insert c ({a} : Set V) = {a, c} by ext; simp; tauto, Multiset.cons_swap]
    · rw [hQ, show insert c ({b} : Set V) = {b, c} by ext; simp; tauto, Multiset.cons_swap]
  · refine ⟨R, hRsub (by ext; simp), Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
    · rw [hP, show insert c ({b} : Set V) = {b, c} by ext; simp; tauto, Multiset.cons_swap]
    · rw [hQ, show insert c ({a} : Set V) = {a, c} by ext; simp; tauto, Multiset.cons_swap]

/-- Explicit multiset decomposition of a `T`-triangle `{P₁, P₂, P₃}` into cyclic or radial
restrictions on `{v₁, v₂, v₃}` plus a common remainder `R` disjoint from `{v₁, v₂, v₃}`. -/
theorem tTriangle_parts_cases {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ : StablePartition G k} {v₁ v₂ v₃ : V}
    (ht : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)))
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (hv₃ : AdjAt G k v₃ P₁ P₂) (hv₁ : AdjAt G k v₁ P₂ P₃) (hv₂ : AdjAt G k v₂ P₃ P₁) :
    ∃ R : Multiset (Set V), (∀ s ∈ R, s ⊆ ({v₁, v₂, v₃} : Set V)ᶜ) ∧
      ((P₁.parts = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ R ∧
        P₂.parts = ({v₂} : Set V) ::ₘ ({v₁, v₃} : Set V) ::ₘ R ∧
        P₃.parts = ({v₃} : Set V) ::ₘ ({v₁, v₂} : Set V) ::ₘ R) ∨
       (P₁.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∧
        P₂.parts = ({v₁, v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R ∧
        P₃.parts = ({v₁, v₃} : Set V) ::ₘ ({v₂} : Set V) ::ₘ R) ∨
       (P₂.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∧
        P₁.parts = ({v₁, v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R ∧
        P₃.parts = ({v₂, v₃} : Set V) ::ₘ ({v₁} : Set V) ::ₘ R) ∨
       (P₃.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∧
        P₁.parts = ({v₁, v₃} : Set V) ::ₘ ({v₂} : Set V) ::ₘ R ∧
        P₂.parts = ({v₂, v₃} : Set V) ::ₘ ({v₁} : Set V) ::ₘ R)) := by
  have ⟨hc, hsub⟩ := tTriangle_partOf_compl hv12 hv13 hv23 hv₃ hv₁ hv₂
  obtain ⟨u₁, u₂, u₃, _, _, _, he12, he23, he31⟩ :=
    (isTClique_triangle_iff_singletons hv₃.adj hv₁.adj hv₂.adj).mp ht
  have hu3 : v₃ = u₃ := Set.mem_singleton_iff.mp (show v₃ ∈ ({u₃} : Set V) from he12 ▸ hv₃)
  have hu1 : v₁ = u₁ := Set.mem_singleton_iff.mp (show v₁ ∈ ({u₁} : Set V) from he23 ▸ hv₁)
  have hu2 : v₂ = u₂ := Set.mem_singleton_iff.mp (show v₂ ∈ ({u₂} : Set V) from he31 ▸ hv₂)
  have hnot12_1 : ¬ AdjAt G k v₁ P₁ P₂ := fun h ↦ hv13
    ((Set.mem_singleton_iff.mp (show v₁ ∈ ({u₃} : Set V) from he12 ▸ h)).trans hu3.symm)
  have hnot12_2 : ¬ AdjAt G k v₂ P₁ P₂ := fun h ↦ hv23
    ((Set.mem_singleton_iff.mp (show v₂ ∈ ({u₃} : Set V) from he12 ▸ h)).trans hu3.symm)
  have hnot23_2 : ¬ AdjAt G k v₂ P₂ P₃ := fun h ↦ hv12.symm
    ((Set.mem_singleton_iff.mp (show v₂ ∈ ({u₁} : Set V) from he23 ▸ h)).trans hu1.symm)
  have hnot23_3 : ¬ AdjAt G k v₃ P₂ P₃ := fun h ↦ hv13.symm
    ((Set.mem_singleton_iff.mp (show v₃ ∈ ({u₁} : Set V) from he23 ▸ h)).trans hu1.symm)
  obtain ⟨R, hR, h12⟩ := tTriangle_adjAt_edge_cases hv12 hv13 hv23 hv₃ hnot12_1 hnot12_2
    (fun u hu ↦ (hsub u hu).1) (fun x hx ↦ fun hmem ↦ (hc x hx).2.1 hmem (by simp))
  have hsub2 : ∀ u ∈ ({v₂, v₃, v₁} : Set V), P₂.partOf u ⊆ {v₂, v₃, v₁} := fun u hu ↦ by
    have hu' : u ∈ ({v₁, v₂, v₃} : Set V) := by rcases hu with rfl | rfl | rfl <;> simp
    exact (hsub u hu').2.1.trans fun z hz ↦ by rcases hz with rfl | rfl | rfl <;> simp
  have hcompl3 : ∀ x ∉ ({v₂, v₃, v₁} : Set V), v₁ ∉ P₃.partOf x := fun x hx hmem ↦ by
    have hx' : x ∉ ({v₁, v₂, v₃} : Set V) := fun h ↦ hx (by rcases h with rfl | rfl | rfl <;> simp)
    exact (hc x hx').2.2.1 hmem (by simp)
  obtain ⟨R', _, h23⟩ := tTriangle_adjAt_edge_cases hv23 hv12.symm hv13.symm hv₁
    hnot23_2 hnot23_3 hsub2 hcompl3
  have hp_v1_eq : ∀ {A B C D : Set V}, P₂.parts = A ::ₘ B ::ₘ R →
      P₂.parts = C ::ₘ D ::ₘ R' → A = C → B = D → R = R' := by
    intro A B C D h1 h2 rfl rfl
    exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp (h1.symm.trans h2))
  rcases h12 with ⟨hP1, hP2⟩ | ⟨hP1, hP2⟩ | ⟨hP1, hP2⟩ | ⟨hP1, hP2⟩
  · have hP2v1 := P₂.partOf_eq_of_mem (v := v₁) (hP2 ▸ Multiset.mem_cons_self _ _) (by simp)
    rcases h23 with ⟨hP2', hP3'⟩ | ⟨hP2', hP3'⟩ | ⟨hP2', hP3'⟩ | ⟨hP2', hP3'⟩
    · have hp := P₂.partOf_eq_of_mem (v := v₁) (hP2' ▸ Multiset.mem_cons_self _ _) (by simp)
      have hmem : v₃ ∈ ({v₁, v₂} : Set V) := by rw [← hP2v1, hp]; simp
      rcases hmem with rfl | rfl <;> contradiction
    · have hp := P₂.partOf_eq_of_mem (v := v₁)
        (hP2' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
      have hmem : v₂ ∈ ({v₁} : Set V) := by rw [← hp, hP2v1]; simp
      exact absurd hmem (by simp [hv12.symm])
    · have hp := P₂.partOf_eq_of_mem (v := v₁)
        (hP2' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp)
      have hmem : v₃ ∈ ({v₁, v₂} : Set V) := by rw [← hP2v1, hp]; simp
      rcases hmem with rfl | rfl <;> contradiction
    · have hRR' : R = R' := hp_v1_eq hP2 (hP2'.trans (Multiset.cons_swap _ _ _))
        (by rw [Set.pair_comm]) rfl
      refine ⟨R, hR, Or.inr (Or.inl ⟨hP1, hP2, ?_⟩)⟩
      have hpair : ({v₃, v₁} : Set V) = {v₁, v₃} := Set.pair_comm v₃ v₁
      rw [hP3', ← hRR', Multiset.cons_swap, hpair]
  · have hP2v1 := P₂.partOf_eq_of_mem (v := v₁) (hP2 ▸ Multiset.mem_cons_self _ _) (by simp)
    rcases h23 with ⟨hP2', hP3'⟩ | ⟨hP2', hP3'⟩ | ⟨hP2', hP3'⟩ | ⟨hP2', hP3'⟩
    · have hRR' : R = R' := hp_v1_eq hP2 hP2' (by ext; simp; tauto) rfl
      refine ⟨R, hR, Or.inr (Or.inr (Or.inl ⟨hP2, hP1, ?_⟩))⟩
      rw [hP3', ← hRR', Multiset.cons_swap]
    · have hp := P₂.partOf_eq_of_mem (v := v₁)
        (hP2' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
      have hmem : v₂ ∈ ({v₁} : Set V) := by rw [← hp, hP2v1]; simp
      exact absurd hmem (by simp [hv12.symm])
    · have hp := P₂.partOf_eq_of_mem (v := v₁)
        (hP2' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp)
      have hmem : v₂ ∈ ({v₃, v₁} : Set V) := by rw [← hp, hP2v1]; simp
      rcases hmem with rfl | rfl <;> contradiction
    · have hp := P₂.partOf_eq_of_mem (v := v₁)
        (hP2' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp)
      have hmem : v₃ ∈ ({v₂, v₁} : Set V) := by rw [← hp, hP2v1]; simp
      rcases hmem with rfl | rfl <;> contradiction
  · have hP2v1 := P₂.partOf_eq_of_mem (v := v₁)
      (hP2 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp)
    rcases h23 with ⟨hP2', hP3'⟩ | ⟨hP2', hP3'⟩ | ⟨hP2', hP3'⟩ | ⟨hP2', hP3'⟩
    · have hp := P₂.partOf_eq_of_mem (v := v₁) (hP2' ▸ Multiset.mem_cons_self _ _) (by simp)
      have hmem : v₂ ∈ ({v₁, v₃} : Set V) := by rw [← hP2v1, hp]; simp
      rcases hmem with rfl | rfl <;> contradiction
    · have hp := P₂.partOf_eq_of_mem (v := v₁)
        (hP2' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) rfl
      have hmem : v₃ ∈ ({v₁} : Set V) := by rw [← hp, hP2v1]; simp
      exact absurd hmem (by simp [hv13.symm])
    · have hRR' : R = R' := hp_v1_eq hP2 hP2' rfl (by rw [Set.pair_comm])
      refine ⟨R, hR, Or.inl ⟨hP1, hP2, ?_⟩⟩
      rw [hP3', ← hRR', show ({v₂, v₁} : Set V) = {v₁, v₂} by rw [Set.pair_comm]]
    · have hp := P₂.partOf_eq_of_mem (v := v₁)
        (hP2' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp)
      have hmem : v₂ ∈ ({v₁, v₃} : Set V) := by rw [← hP2v1, hp]; simp
      rcases hmem with rfl | rfl <;> contradiction
  · have hP2v1 := P₂.partOf_eq_of_mem (v := v₁) (hP2 ▸ Multiset.mem_cons_self _ _) rfl
    rcases h23 with ⟨hP2', hP3'⟩ | ⟨hP2', hP3'⟩ | ⟨hP2', hP3'⟩ | ⟨hP2', hP3'⟩
    · have hp := P₂.partOf_eq_of_mem (v := v₁) (hP2' ▸ Multiset.mem_cons_self _ _) (by simp)
      have hmem : v₂ ∈ ({v₁} : Set V) := by rw [← hP2v1, hp]; simp
      exact absurd hmem (by simp [hv12.symm])
    · have hRR' : R = R' := hp_v1_eq hP2 (hP2'.trans (Multiset.cons_swap _ _ _)) rfl rfl
      refine ⟨R, hR, Or.inr (Or.inr (Or.inr ⟨?_, hP1.trans (Multiset.cons_swap _ _ _),
        hP2.trans (Multiset.cons_swap _ _ _)⟩))⟩
      rw [hP3', ← hRR', show ({v₂, v₃, v₁} : Set V) = {v₁, v₂, v₃} by ext; simp; tauto]
    · have hp := P₂.partOf_eq_of_mem (v := v₁)
        (hP2' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp)
      have hmem : v₃ ∈ ({v₁} : Set V) := by rw [← hP2v1, hp]; simp
      exact absurd hmem (by simp [hv13.symm])
    · have hp := P₂.partOf_eq_of_mem (v := v₁)
        (hP2' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp)
      have hmem : v₂ ∈ ({v₁} : Set V) := by rw [← hP2v1, hp]; simp
      exact absurd hmem (by simp [hv12.symm])

/-- The three distinct vertex realizers `{v₁, v₂, v₃}` of any `T`-triangle `{P₁, P₂, P₃}` form
an independent set in `G`. -/
theorem indep_realizers_of_isTTriangle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ : StablePartition G k} {v₁ v₂ v₃ : V}
    (ht : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)))
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (hv₃ : AdjAt G k v₃ P₁ P₂) (hv₁ : AdjAt G k v₁ P₂ P₃) (hv₂ : AdjAt G k v₂ P₃ P₁) :
    G.IsIndepSet ({v₁, v₂, v₃} : Set V) := by
  obtain ⟨R, _, h⟩ := tTriangle_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
  rcases h with ⟨hP1, hP2, hP3⟩ | ⟨hP1, _, _⟩ | ⟨hP2, _, _⟩ | ⟨hP3, _, _⟩
  · intro x hx y hy hxy
    have h12 : ¬ G.Adj v₁ v₂ := P₃.not_adj_of_mem_same_part
      (hP3 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp) (by simp)
    have h13 : ¬ G.Adj v₁ v₃ := P₂.not_adj_of_mem_same_part
      (hP2 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp) (by simp)
    have h23 : ¬ G.Adj v₂ v₃ := P₁.not_adj_of_mem_same_part
      (hP1 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp) (by simp)
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact h12 | exact fun h ↦ h12 h.symm |
        exact h13 | exact fun h ↦ h13 h.symm | exact h23 | exact fun h ↦ h23 h.symm
  · exact P₁.isIndepSet_of_mem (hP1 ▸ Multiset.mem_cons_self _ _)
  · exact P₂.isIndepSet_of_mem (hP2 ▸ Multiset.mem_cons_self _ _)
  · exact P₃.isIndepSet_of_mem (hP3 ▸ Multiset.mem_cons_self _ _)

/-- Lemma `lem:triple_vertex`: every `T`-triangle in `bellGraph G k` is either cyclic or
radial. -/
theorem triple_vertex {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : IsTTriangle K) :
    IsCyclicTTriangle K ∨ IsRadialTTriangle K := by
  obtain ⟨P₁, P₂, P₃, h12, h13, h23, hKeq⟩ := Set.encard_eq_three.mp hK.2
  have hT : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)) := hKeq ▸ hK.1
  have hc12 : (bellGraph G k).Adj P₁ P₂ := hT.1 (by simp) (by simp) h12
  have hc23 : (bellGraph G k).Adj P₂ P₃ := hT.1 (by simp) (by simp) h23
  have hc31 : (bellGraph G k).Adj P₃ P₁ := hT.1 (by simp) (by simp) h13.symm
  obtain ⟨v₁, v₂, v₃, hv12, hv13, hv23, he12, he23, he31⟩ :=
    (isTClique_triangle_iff_singletons hc12 hc23 hc31).mp hT
  have hv₃ : AdjAt G k v₃ P₁ P₂ := (Set.ext_iff.mp he12 v₃).mpr rfl
  have hv₁ : AdjAt G k v₁ P₂ P₃ := (Set.ext_iff.mp he23 v₁).mpr rfl
  have hv₂ : AdjAt G k v₂ P₃ P₁ := (Set.ext_iff.mp he31 v₂).mpr rfl
  obtain ⟨R, _, hcases⟩ := tTriangle_parts_cases hT hv12 hv13 hv23 hv₃ hv₁ hv₂
  rcases hcases with ⟨hP1, hP2, hP3⟩ | ⟨hP1, _, _⟩ | ⟨hP2, _, _⟩ | ⟨hP3, _, _⟩
  · exact Or.inl ⟨hK, P₁, P₂, P₃, v₁, v₂, v₃, hKeq, h12, h13, h23, hv12, hv13, hv23,
      hv₃, hv₁, hv₂, hP1 ▸ Multiset.mem_cons_self _ _, hP2 ▸ Multiset.mem_cons_self _ _,
      hP3 ▸ Multiset.mem_cons_self _ _⟩
  · exact Or.inr ⟨hK, P₁, P₂, P₃, v₁, v₂, v₃, hKeq, h12, h13, h23, hv12, hv13, hv23,
      hv₃, hv₁, hv₂, hP1 ▸ Multiset.mem_cons_self _ _⟩
  · refine Or.inr ⟨hK, P₂, P₃, P₁, v₂, v₃, v₁, ?_, h23, h12.symm, h13.symm, hv23, hv12.symm,
      hv13.symm, hv₁, hv₂, hv₃, ?_⟩
    · rw [hKeq]; ext; simp [or_comm, or_left_comm]
    · rw [hP2, show ({v₁, v₂, v₃} : Set V) = {v₂, v₃, v₁} by ext; simp [or_comm, or_left_comm]]
      exact Multiset.mem_cons_self _ _
  · refine Or.inr ⟨hK, P₃, P₁, P₂, v₃, v₁, v₂, ?_, h13.symm, h23.symm, h12, hv13.symm, hv23.symm,
      hv12, hv₂, hv₃, hv₁, ?_⟩
    · rw [hKeq]; ext; simp [or_comm, or_left_comm]
    · rw [hP3, show ({v₁, v₂, v₃} : Set V) = {v₃, v₁, v₂} by ext; simp [or_comm, or_left_comm]]
      exact Multiset.mem_cons_self _ _

private theorem tTriangle_restrictTo_ne {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ : StablePartition G k} {v₁ v₂ v₃ : V}
    (ht : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)))
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (hv₃ : AdjAt G k v₃ P₁ P₂) (hv₁ : AdjAt G k v₁ P₂ P₃) (hv₂ : AdjAt G k v₂ P₃ P₁) :
    let T : Set V := {v₁, v₂, v₃}
    P₁.restrictTo T ≠ P₂.restrictTo T ∧
      P₂.restrictTo T ≠ P₃.restrictTo T ∧
      P₁.restrictTo T ≠ P₃.restrictTo T := by
  set T : Set V := {v₁, v₂, v₃}
  obtain ⟨R, _, hcases⟩ := tTriangle_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
  have hkill : ∀ {P Q : StablePartition G k} {A₁ B₁ A₂ B₂ : Set V},
      A₁ ⊆ T → B₁ ⊆ T → A₂ ⊆ T → B₂ ⊆ T →
      P.parts = A₁ ::ₘ B₁ ::ₘ R → Q.parts = A₂ ::ₘ B₂ ::ₘ R →
      P.restrictTo T = Q.restrictTo T → A₁ = A₂ ∨ A₁ = B₂ := by
    intro P Q A₁ B₁ A₂ B₂ hA1 hB1 hA2 hB2 hp hq heq
    rw [StablePartition.restrictTo_def, StablePartition.restrictTo_def, hp, hq,
      Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
      Set.inter_eq_left.mpr hA1, Set.inter_eq_left.mpr hB1,
      Set.inter_eq_left.mpr hA2, Set.inter_eq_left.mpr hB2] at heq
    have hpair : (A₁ ::ₘ B₁ ::ₘ (0 : Multiset (Set V))) = A₂ ::ₘ B₂ ::ₘ 0 :=
      add_right_cancel (b := R.map (· ∩ T))
        (by simpa [Multiset.cons_add, Multiset.zero_add] using heq)
    have hmem : A₁ ∈ (A₂ ::ₘ B₂ ::ₘ (0 : Multiset (Set V))) :=
      hpair ▸ Multiset.mem_cons_self _ _
    exact (Multiset.mem_cons.mp hmem).imp_right Multiset.mem_singleton.mp
  have h1s : ({v₁} : Set V) ⊆ T := by simp [T]
  have h2s : ({v₂} : Set V) ⊆ T := by simp [T]
  have h3s : ({v₃} : Set V) ⊆ T := by simp [T]
  have h12s : ({v₁, v₂} : Set V) ⊆ T := by intro x hx; rcases hx with rfl | rfl <;> simp [T]
  have h13s : ({v₁, v₃} : Set V) ⊆ T := by intro x hx; rcases hx with rfl | rfl <;> simp [T]
  have h23s : ({v₂, v₃} : Set V) ⊆ T := by intro x hx; rcases hx with rfl | rfl <;> simp [T]
  have hTs : T ⊆ T := Set.Subset.rfl
  have hes : (∅ : Set V) ⊆ T := Set.empty_subset _
  rcases hcases with ⟨hP1, hP2, hP3⟩ | ⟨hP1, hP2, hP3⟩ | ⟨hP2, hP1, hP3⟩ | ⟨hP3, hP1, hP2⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hkill h1s h23s h2s h13s hP1 hP2 h with heq | heq
      · exact hv12 (Set.singleton_eq_singleton_iff.mp heq)
      · have hm : v₃ ∈ ({v₁} : Set V) := heq ▸ by simp
        exact hv13 (Set.mem_singleton_iff.mp hm).symm
    · rcases hkill h2s h13s h3s h12s hP2 hP3 h with heq | heq
      · exact hv23 (Set.singleton_eq_singleton_iff.mp heq)
      · have hm : v₁ ∈ ({v₂} : Set V) := heq ▸ by simp
        exact hv12 (Set.mem_singleton_iff.mp hm)
    · rcases hkill h1s h23s h3s h12s hP1 hP3 h with heq | heq
      · exact hv13 (Set.singleton_eq_singleton_iff.mp heq)
      · have hm : v₂ ∈ ({v₁} : Set V) := heq ▸ by simp
        exact hv12 (Set.mem_singleton_iff.mp hm).symm
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hkill hTs hes h12s h3s hP1 hP2 h with heq | heq
      · have hm : v₃ ∈ ({v₁, v₂} : Set V) := heq ▸ by simp [T]
        rcases hm with rfl | rfl <;> contradiction
      · have hm : v₁ ∈ ({v₃} : Set V) := heq ▸ by simp [T]
        exact hv13 (Set.mem_singleton_iff.mp hm)
    · rcases hkill h12s h3s h13s h2s hP2 hP3 h with heq | heq
      · have hm : v₂ ∈ ({v₁, v₃} : Set V) := heq ▸ by simp
        rcases hm with rfl | rfl <;> contradiction
      · have hm : v₁ ∈ ({v₂} : Set V) := heq ▸ by simp
        exact hv12 (Set.mem_singleton_iff.mp hm)
    · rcases hkill hTs hes h13s h2s hP1 hP3 h with heq | heq
      · have hm : v₂ ∈ ({v₁, v₃} : Set V) := heq ▸ by simp [T]
        rcases hm with rfl | rfl <;> contradiction
      · have hm : v₁ ∈ ({v₂} : Set V) := heq ▸ by simp [T]
        exact hv12 (Set.mem_singleton_iff.mp hm)
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hkill h12s h3s hTs hes hP1 hP2 h with heq | heq
      · have hm : v₃ ∈ ({v₁, v₂} : Set V) := heq.symm ▸ by simp [T]
        rcases hm with rfl | rfl <;> contradiction
      · have hm : v₁ ∈ (∅ : Set V) := heq ▸ by simp
        exact hm
    · rcases hkill hTs hes h23s h1s hP2 hP3 h with heq | heq
      · have hm : v₁ ∈ ({v₂, v₃} : Set V) := heq ▸ by simp [T]
        rcases hm with rfl | rfl <;> contradiction
      · have hm : v₂ ∈ ({v₁} : Set V) := heq ▸ by simp [T]
        exact hv12 (Set.mem_singleton_iff.mp hm).symm
    · rcases hkill h12s h3s h23s h1s hP1 hP3 h with heq | heq
      · have hm : v₁ ∈ ({v₂, v₃} : Set V) := heq ▸ by simp
        rcases hm with rfl | rfl <;> contradiction
      · have hm : v₂ ∈ ({v₁} : Set V) := heq ▸ by simp
        exact hv12 (Set.mem_singleton_iff.mp hm).symm
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hkill h13s h2s h23s h1s hP1 hP2 h with heq | heq
      · have hm : v₁ ∈ ({v₂, v₃} : Set V) := heq ▸ by simp
        rcases hm with rfl | rfl <;> contradiction
      · have hm : v₃ ∈ ({v₁} : Set V) := heq ▸ by simp
        exact hv13 (Set.mem_singleton_iff.mp hm).symm
    · rcases hkill h23s h1s hTs hes hP2 hP3 h with heq | heq
      · have hm : v₁ ∈ ({v₂, v₃} : Set V) := heq.symm ▸ by simp [T]
        rcases hm with rfl | rfl <;> contradiction
      · have hm : v₂ ∈ (∅ : Set V) := heq ▸ by simp
        exact hm
    · rcases hkill h13s h2s hTs hes hP1 hP3 h with heq | heq
      · have hm : v₂ ∈ ({v₁, v₃} : Set V) := heq.symm ▸ by simp [T]
        rcases hm with rfl | rfl <;> contradiction
      · have hm : v₁ ∈ (∅ : Set V) := heq ▸ by simp
        exact hm

/-- Lemma `lem:fourth_vertex`: if `{P₁, P₂, P₃}` is a `T`-triangle with realizers `v₁, v₂, v₃`
and `P` is adjacent in `bellGraph G k` to each `Pᵢ`, then `P` agrees with `P₁` on
`W = ({v₁, v₂, v₃} : Set V)ᶜ`. -/
theorem fourth_vertex {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ P : StablePartition G k} {v₁ v₂ v₃ : V}
    (ht : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)))
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (hv₃ : AdjAt G k v₃ P₁ P₂) (hv₁ : AdjAt G k v₁ P₂ P₃) (hv₂ : AdjAt G k v₂ P₃ P₁)
    (hP1 : (bellGraph G k).Adj P P₁) (hP2 : (bellGraph G k).Adj P P₂)
    (_hP3 : (bellGraph G k).Adj P P₃) :
    P.restrictTo (({v₁, v₂, v₃} : Set V)ᶜ) = P₁.restrictTo (({v₁, v₂, v₃} : Set V)ᶜ) := by
  set T : Set V := {v₁, v₂, v₃}
  set W : Set V := Tᶜ
  have h12_W : P₁.restrictTo W = P₂.restrictTo W :=
    StablePartition.restrictTo_eq_of_eraseVertex_eq_of_notMem (by simp [W, T]) hv₃.eraseVertex_eq
  by_contra hne
  obtain ⟨a₁, ha₁⟩ := bellGraph_adj.mp hP1
  obtain ⟨a₂, ha₂⟩ := bellGraph_adj.mp hP2
  have ha1W : a₁ ∈ W := by
    by_contra h
    exact hne (StablePartition.restrictTo_eq_of_eraseVertex_eq_of_notMem h ha₁.eraseVertex_eq)
  have ha2W : a₂ ∈ W := by
    by_contra h
    exact hne
      ((StablePartition.restrictTo_eq_of_eraseVertex_eq_of_notMem h ha₂.eraseVertex_eq).trans
        h12_W.symm)
  have ha1T : a₁ ∉ T := ha1W
  have ha2T : a₂ ∉ T := ha2W
  have hT1 : P.restrictTo T = P₁.restrictTo T :=
    StablePartition.restrictTo_eq_of_eraseVertex_eq_of_notMem ha1T ha₁.eraseVertex_eq
  have hT2 : P.restrictTo T = P₂.restrictTo T :=
    StablePartition.restrictTo_eq_of_eraseVertex_eq_of_notMem ha2T ha₂.eraseVertex_eq
  exact (tTriangle_restrictTo_ne ht hv12 hv13 hv23 hv₃ hv₁ hv₂).1 (hT1.symm.trans hT2)

end Papers.arxiv_2512_10177



