module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alminawi, "Covariance of
   Scattering Amplitudes from Counting Carefully", arXiv:2510.24866 (v3),
   https://arxiv.org/abs/2510.24866v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Series-Reduced Tree Graphs and Subtree Gluing (Section 3.2)

Formalization of Section 3.2 (`counting.tex:434-560`, Fig. 4–5) of Mohammad Alminawi,
*Covariance of Scattering Amplitudes from Counting Carefully*, `arXiv:2510.24866v3` (`CC BY 4.0`,
`counting.tex`).

## Main declarations

- `IsSeriesReduced`, `TreeFeynmanGraph`: series-reduced trees on `Fin n ⊕ Fin k` whose external
  vertices `.inl i` are leaves (`degree = 1`) and internal vertices `.inr u` have `3 ≤ degree`.
- `TreeFeynmanGraph.card_edgeFinset`, `TreeFeynmanGraph.not_adj_inl_inl`,
  `TreeFeynmanGraph.leafFinset_eq`, `TreeFeynmanGraph.internalEdges`,
  `TreeFeynmanGraph.card_internalEdges`, `TreeFeynmanGraph.sum_degree_inr`: edge, propagator,
  and internal vertex-degree counts (`counting.tex:484`).
- `TreeFeynmanGraph.iso_maps_inl`, `TreeFeynmanGraph.iso_maps_inr`,
  `TreeFeynmanGraph.internalNeighborCount`, `TreeFeynmanGraph.iso_internalNeighborCount_eq`:
  isomorphism invariants of external leaves, internal vertices, and internal neighbor counts.
- `glueTreeFeynmanGraph`, `glueTreeFeynmanGraph_card_verts`,
  `glueTreeFeynmanGraph_card_edgeFinset`, `starGraphFeynman`, `star3`: subtree gluing along
  leaf neighbors (`counting.tex:489`, Fig. 5) and the 3-point star diagram.
-/

public section

namespace Papers.arxiv_2510_24866

open SimpleGraph

/-! ### 1. Series-Reduced Tree Feynman Graphs (Section 3.2) -/

section TreeFeynmanGraphs

/-- A simple graph on `Fin n ⊕ Fin k` is **series-reduced** (represents an `n`-point tree-level
Feynman diagram with `k` vertices) if it is a tree in which every external vertex `.inl i` has
degree `1` and every internal vertex `.inr u` has degree at least `3`. -/
def IsSeriesReduced (n k : ℕ) (G : SimpleGraph (Fin n ⊕ Fin k)) : Prop := by
  classical
  exact G.IsTree ∧ (∀ i : Fin n, G.degree (.inl i) = 1) ∧ (∀ u : Fin k, 3 ≤ G.degree (.inr u))

/-- Defining formula for `IsSeriesReduced` in terms of `IsTree` and neighborhood cardinalities. -/
theorem isSeriesReduced_def (n k : ℕ) (G : SimpleGraph (Fin n ⊕ Fin k)) :
    IsSeriesReduced n k G =
      (G.IsTree ∧ (∀ i : Fin n, (G.neighborSet (.inl i)).ncard = 1) ∧
        (∀ u : Fin k, 3 ≤ (G.neighborSet (.inr u)).ncard)) := by
  classical simp only [IsSeriesReduced, SimpleGraph.ncard_neighborSet]

/-- Characterization of `IsSeriesReduced` in terms of `SimpleGraph.degree` for any `Fintype`
neighborhood instance. -/
theorem isSeriesReduced_iff {n k : ℕ} {G : SimpleGraph (Fin n ⊕ Fin k)}
    [∀ v, Fintype (G.neighborSet v)] :
    IsSeriesReduced n k G ↔
      G.IsTree ∧ (∀ i : Fin n, G.degree (.inl i) = 1) ∧ (∀ u : Fin k, 3 ≤ G.degree (.inr u)) := by
  rw [isSeriesReduced_def]; simp_rw [SimpleGraph.ncard_neighborSet]

/-- Characterization of `IsSeriesReduced` bridging `SimpleGraph.IsLeaf` via
`PaperLib.Combinatorics.Caterpillar.Basic`. -/
@[grind =]
theorem isSeriesReduced_iff_isLeaf {n k : ℕ} {G : SimpleGraph (Fin n ⊕ Fin k)} :
    IsSeriesReduced n k G ↔
      G.IsTree ∧ (∀ i : Fin n, G.IsLeaf (.inl i)) ∧
        (∀ u : Fin k, 3 ≤ (G.neighborSet (.inr u)).ncard) := by
  classical
  rw [isSeriesReduced_def]
  simp only [SimpleGraph.isLeaf_iff_degree_eq_one, SimpleGraph.ncard_neighborSet]

/-- A tree-level Feynman diagram with `n` external legs and `k` internal vertices, represented
canonically as a series-reduced tree on `Fin n ⊕ Fin k`. -/
@[expose] def TreeFeynmanGraph (n k : ℕ) : Type :=
  {G : SimpleGraph (Fin n ⊕ Fin k) // IsSeriesReduced n k G}

/-- Scoped `Fintype` instance on `TreeFeynmanGraph n k`. -/
noncomputable scoped instance instFintypeTreeFeynmanGraph (n k : ℕ) :
    Fintype (TreeFeynmanGraph n k) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun T : TreeFeynmanGraph n k ↦ T.1.Adj)
    (fun _ _ h ↦ Subtype.ext (SimpleGraph.ext h)))

@[ext]
theorem TreeFeynmanGraph.ext {n k : ℕ} {T₁ T₂ : TreeFeynmanGraph n k} (h : T₁.1 = T₂.1) :
    T₁ = T₂ := Subtype.ext h

private theorem ncard_neighborSet_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (φ v)).ncard := by
  rw [← φ.image_neighborSet (v := v), Set.ncard_image_of_injective _ φ.injective]

namespace TreeFeynmanGraph

variable {n k : ℕ}

/-- Every `TreeFeynmanGraph` is a tree. -/
theorem isTree (T : TreeFeynmanGraph n k) : T.1.IsTree := (isSeriesReduced_iff_isLeaf.mp T.2).1

/-- Every external vertex `.inl i` is a leaf. -/
theorem isLeaf_inl (T : TreeFeynmanGraph n k) (i : Fin n) : T.1.IsLeaf (.inl i) :=
  (isSeriesReduced_iff_isLeaf.mp T.2).2.1 i

/-- Every external vertex `.inl i` has degree `1`. -/
theorem degree_inl (T : TreeFeynmanGraph n k) (i : Fin n) [Fintype (T.1.neighborSet (.inl i))] :
    T.1.degree (.inl i) = 1 :=
  SimpleGraph.isLeaf_iff_degree_eq_one.mp (T.isLeaf_inl i)

/-- Every internal vertex `.inr u` has degree at least `3`. -/
theorem three_le_degree_inr (T : TreeFeynmanGraph n k) (u : Fin k)
    [Fintype (T.1.neighborSet (.inr u))] : 3 ≤ T.1.degree (.inr u) := by
  rw [← SimpleGraph.ncard_neighborSet]; exact (isSeriesReduced_iff_isLeaf.mp T.2).2.2 u

/-- No internal vertex `.inr u` is a leaf. -/
theorem not_isLeaf_inr (T : TreeFeynmanGraph n k) (u : Fin k) : ¬ T.1.IsLeaf (.inr u) := by
  classical rw [SimpleGraph.isLeaf_iff_degree_eq_one]; have := T.three_le_degree_inr u; omega

/-- Every internal vertex `.inr u` is a non-leaf vertex. -/
theorem isNonLeaf_inr (T : TreeFeynmanGraph n k) (u : Fin k) : T.1.IsNonLeaf (.inr u) := by
  classical rw [SimpleGraph.isNonLeaf_iff_two_le_degree]; have := T.three_le_degree_inr u; omega

/-- Every `TreeFeynmanGraph` has at least one vertex (`1 ≤ n + k`). -/
theorem one_le_add (T : TreeFeynmanGraph n k) : 1 ≤ n + k := by
  have : Nonempty (Fin n ⊕ Fin k) := SimpleGraph.Connected.nonempty T.isTree.connected
  have h := Fintype.card_pos (α := Fin n ⊕ Fin k)
  simp only [Fintype.card_sum, Fintype.card_fin] at h; omega

/-- Edge count formula (`counting.tex:484`): an `n`-leg, `k`-vertex tree diagram has `n + k - 1`
edges. -/
theorem card_edgeFinset (T : TreeFeynmanGraph n k) [Fintype T.1.edgeSet] :
    T.1.edgeFinset.card = n + k - 1 := by
  have h := T.isTree.card_edgeFinset; simp only [Fintype.card_sum, Fintype.card_fin] at h; omega

/-- When `1 ≤ k`, `T` has at least `3` vertices (in fact `≥ 4`). -/
theorem three_le_card_verts (T : TreeFeynmanGraph n k) (hk : 1 ≤ k) :
    3 ≤ Nat.card (Fin n ⊕ Fin k) :=
  SimpleGraph.three_le_card_of_isNonLeaf (T.isNonLeaf_inr ⟨0, hk⟩)

/-- When `1 ≤ k`, no two external leaves are adjacent in `T`. -/
theorem not_adj_inl_inl (T : TreeFeynmanGraph n k) (hk : 1 ≤ k) (i j : Fin n) :
    ¬ T.1.Adj (.inl i) (.inl j) :=
  T.isTree.connected.not_adj_of_isLeaf_of_isLeaf (T.three_le_card_verts hk)
    (T.isLeaf_inl i) (T.isLeaf_inl j)

/-- When `1 ≤ k`, every external leaf `.inl i` has a unique neighbor, and it is an internal
vertex `.inr u`. -/
theorem existsUnique_internal_neighbor_inl (T : TreeFeynmanGraph n k) (hk : 1 ≤ k) (i : Fin n) :
    ∃! u : Fin k, T.1.Adj (.inl i) (.inr u) := by
  obtain ⟨w, hw, huniq⟩ := T.isLeaf_inl i
  rcases w with j | u
  · exact absurd hw (T.not_adj_inl_inl hk i j)
  · exact ⟨u, hw, fun u' hu' ↦ Sum.inr.inj (huniq (.inr u') hu')⟩

/-- The unique internal neighbor of external leaf `.inl i` when `1 ≤ k`. -/
noncomputable def leafAnchor (T : TreeFeynmanGraph n k) (hk : 1 ≤ k) (i : Fin n) : Fin k :=
  (T.existsUnique_internal_neighbor_inl hk i).choose

/-- Every external leaf `.inl i` is adjacent to `.inr (T.leafAnchor hk i)`. -/
theorem adj_inl_leafAnchor (T : TreeFeynmanGraph n k) (hk : 1 ≤ k) (i : Fin n) :
    T.1.Adj (.inl i) (.inr (T.leafAnchor hk i)) :=
  (T.existsUnique_internal_neighbor_inl hk i).choose_spec.1

/-- Any neighbor of an external leaf `.inl i` equals `.inr (T.leafAnchor hk i)`. -/
theorem eq_leafAnchor_of_adj (T : TreeFeynmanGraph n k) (hk : 1 ≤ k) {i : Fin n}
    {v : Fin n ⊕ Fin k} (hv : T.1.Adj (.inl i) v) : v = .inr (T.leafAnchor hk i) :=
  (T.isLeaf_inl i).eq_of_adj hv (T.adj_inl_leafAnchor hk i)

/-- The leaf finset of `T` equals the set of external vertices `Fin n`. -/
theorem leafFinset_eq (T : TreeFeynmanGraph n k) :
    T.1.leafFinset = Finset.univ.image Sum.inl := by
  ext v; simp only [SimpleGraph.mem_leafFinset, Finset.mem_image, Finset.mem_univ, true_and]
  rcases v with i | u
  · exact iff_of_true (T.isLeaf_inl i) ⟨i, rfl⟩
  · exact iff_of_false (T.not_isLeaf_inr u) (by simp)

/-- The finset of internal (propagator) edges connecting two internal vertices `.inr u` and
`.inr v`. -/
noncomputable def internalEdges (T : TreeFeynmanGraph n k) : Finset (Sym2 (Fin n ⊕ Fin k)) := by
  classical exact T.1.edgeFinset.filter fun e ↦ ∀ v ∈ e, v.isRight

/-- Membership characterization for `internalEdges`. -/
theorem mem_internalEdges_iff (T : TreeFeynmanGraph n k) {e : Sym2 (Fin n ⊕ Fin k)} :
    e ∈ T.internalEdges ↔ e ∈ T.1.edgeSet ∧ ∀ v ∈ e, v.isRight := by
  classical simp [internalEdges]

private lemma edge_not_mem_internalEdges_iff (T : TreeFeynmanGraph n k) (hk : 1 ≤ k)
    {e : Sym2 (Fin n ⊕ Fin k)} (he : e ∈ T.1.edgeSet) :
    e ∉ T.internalEdges ↔ ∃ i : Fin n, e = s(Sum.inl i, Sum.inr (T.leafAnchor hk i)) := by
  rw [T.mem_internalEdges_iff]; refine ⟨fun h ↦ ?_, ?_⟩
  · have hnot : ¬ ∀ v ∈ e, v.isRight := fun hall ↦ h ⟨he, hall⟩
    push Not at hnot; obtain ⟨i | u, hvmem, hvr⟩ := hnot
    · induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at he; simp only [Sym2.mem_iff] at hvmem
      rcases hvmem with rfl | rfl
      · exact ⟨i, by rw [T.eq_leafAnchor_of_adj hk he]⟩
      · exact ⟨i, by rw [Sym2.eq_swap, T.eq_leafAnchor_of_adj hk he.symm]⟩
    · simp at hvr
  · rintro ⟨i, rfl⟩ ⟨_, hall⟩; have := hall (.inl i) (by simp); simp at this

/-- Propagator count (`counting.tex:484`): when `1 ≤ k`, the number of internal propagator edges
equals `k - 1`. -/
theorem card_internalEdges (T : TreeFeynmanGraph n k) (hk : 1 ≤ k) :
    T.internalEdges.card = k - 1 := by
  classical
  have hsub : T.internalEdges ⊆ T.1.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr (T.mem_internalEdges_iff.mp he).1
  have hdiff : (T.1.edgeFinset \ T.internalEdges).card = (Finset.univ : Finset (Fin n)).card := by
    symm; refine Finset.card_bij (fun (i : Fin n) _ ↦ s(.inl i, .inr (T.leafAnchor hk i)))
      (fun i _ ↦ Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (T.adj_inl_leafAnchor hk i),
        (T.edge_not_mem_internalEdges_iff hk (T.adj_inl_leafAnchor hk i)).mpr ⟨i, rfl⟩⟩)
      (fun i₁ _ i₂ _ hij ↦ by
        have hmem : (Sum.inl i₁ : Fin n ⊕ Fin k) ∈ s(.inl i₂, .inr (T.leafAnchor hk i₂)) := by
          rw [← hij]; simp
        simpa [Sym2.mem_iff] using hmem)
      (fun e he ↦ by
        rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he
        obtain ⟨i, rfl⟩ := (T.edge_not_mem_internalEdges_iff hk he.1).mp he.2; exact ⟨i, by simp⟩)
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [hdiff, Finset.card_fin, T.card_edgeFinset] at hsum; omega

/-- Vertex-degree sum formula (`counting.tex:403, 484`): when `1 ≤ k`, the sum of degrees of all
`k` internal vertices equals `n + 2 * (k - 1)` (equivalently `n + 2 * k - 2`). -/
theorem sum_degree_inr (T : TreeFeynmanGraph n k) [DecidableRel T.1.Adj] (hk : 1 ≤ k) :
    ∑ u : Fin k, T.1.degree (.inr u) = n + 2 * (k - 1) := by
  have hhand := T.1.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, T.card_edgeFinset] at hhand
  have hinl : ∑ i : Fin n, T.1.degree (.inl i) = n := by
    simpa using Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ T.degree_inl i
  rw [hinl] at hhand; omega

/-- Equivalence form of `sum_degree_inr` matching `n + 2 * k - 2` in `counting.tex:403, 411`. -/
theorem sum_degree_inr_eq_sub_two (T : TreeFeynmanGraph n k) [DecidableRel T.1.Adj] (hk : 1 ≤ k) :
    ∑ u : Fin k, T.1.degree (.inr u) = n + 2 * k - 2 := by rw [T.sum_degree_inr hk]; omega

/-- Every isomorphism between tree Feynman diagrams maps external leaves to external leaves. -/
theorem iso_maps_inl {n₁ k₁ n₂ k₂ : ℕ}
    (T₁ : TreeFeynmanGraph n₁ k₁) (T₂ : TreeFeynmanGraph n₂ k₂)
    (φ : T₁.1 ≃g T₂.1) (i : Fin n₁) : ∃ j : Fin n₂, φ (.inl i) = .inl j := by
  have hl : T₂.1.IsLeaf (φ (.inl i)) := (φ.isLeaf_iff (.inl i)).mp (T₁.isLeaf_inl i)
  rcases h : φ (.inl i) with j | u
  · exact ⟨j, rfl⟩
  · exact absurd (h ▸ hl) (T₂.not_isLeaf_inr u)

/-- Every isomorphism between tree Feynman diagrams maps internal vertices to internal vertices.
-/
theorem iso_maps_inr {n₁ k₁ n₂ k₂ : ℕ}
    (T₁ : TreeFeynmanGraph n₁ k₁) (T₂ : TreeFeynmanGraph n₂ k₂)
    (φ : T₁.1 ≃g T₂.1) (u : Fin k₁) : ∃ v : Fin k₂, φ (.inr u) = .inr v := by
  have hnl : ¬ T₂.1.IsLeaf (φ (.inr u)) := fun hl ↦
    T₁.not_isLeaf_inr u ((φ.isLeaf_iff (.inr u)).mpr hl)
  rcases h : φ (.inr u) with j | v
  · exact absurd (h ▸ T₂.isLeaf_inl j) hnl
  · exact ⟨v, rfl⟩

/-- Number of internal vertices adjacent to a vertex `v` in `T`. -/
noncomputable def internalNeighborCount (T : TreeFeynmanGraph n k) (v : Fin n ⊕ Fin k) : ℕ := by
  classical exact (Finset.univ.filter fun u : Fin k ↦ T.1.Adj v (.inr u)).card

/-- Evaluation formula for `internalNeighborCount` using any computable `DecidableRel`
instance. -/
theorem internalNeighborCount_eq (T : TreeFeynmanGraph n k) [DecidableRel T.1.Adj]
    (v : Fin n ⊕ Fin k) :
    T.internalNeighborCount v =
      (Finset.univ.filter fun u : Fin k ↦ T.1.Adj v (.inr u)).card := by
  unfold internalNeighborCount; rw [Finset.filter_congr_decidable]

/-- Any isomorphism between tree Feynman diagrams preserves `internalNeighborCount`. -/
theorem iso_internalNeighborCount_eq {n₁ k₁ n₂ k₂ : ℕ}
    (T₁ : TreeFeynmanGraph n₁ k₁) (T₂ : TreeFeynmanGraph n₂ k₂)
    (φ : T₁.1 ≃g T₂.1) (v : Fin n₁ ⊕ Fin k₁) :
    internalNeighborCount T₂ (φ v) = internalNeighborCount T₁ v := by
  classical
  rw [T₁.internalNeighborCount_eq, T₂.internalNeighborCount_eq]
  symm
  refine Finset.card_bij (fun u _ ↦ (T₁.iso_maps_inr T₂ φ u).choose)
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [← (T₁.iso_maps_inr T₂ φ u).choose_spec]
      exact φ.map_adj_iff.mpr hu)
    (fun u₁ _ u₂ _ heq ↦ Sum.inr.inj <| φ.injective <| by
      rw [(T₁.iso_maps_inr T₂ φ u₁).choose_spec,
        (T₁.iso_maps_inr T₂ φ u₂).choose_spec, heq])
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨u, hs⟩ := T₂.iso_maps_inr T₁ φ.symm w
      have hadj : T₁.1.Adj v (.inr u) := by
        have h' := φ.symm.map_adj_iff.mpr hw
        rwa [φ.symm_apply_apply, hs] at h'
      refine ⟨u, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hadj, ?_⟩
      exact Sum.inr.inj <|
        (T₁.iso_maps_inr T₂ φ u).choose_spec.symm.trans (by rw [← hs, φ.apply_symm_apply]))

end TreeFeynmanGraph

end TreeFeynmanGraphs

/-! ### 2. Subtree Gluing and the 3-Point Star (Section 3.2 & Fig. 5) -/

section Gluing

private def deleteLeafEquiv {n k : ℕ} (i : Fin n) :
    Fin (n - 1) ⊕ Fin k ≃ ↥(({(Sum.inl i : Fin n ⊕ Fin k)}ᶜ : Set (Fin n ⊕ Fin k))) where
  toFun
    | .inl j => ⟨.inl (if j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩), by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; have hv := congrArg Fin.val (Sum.inl.inj h)
      by_cases hji : j.val < i.val <;> simp [hji] at hv <;> omega⟩
    | .inr u => ⟨.inr u, by simp⟩
  invFun
    | ⟨.inl j, hj⟩ =>
      if h : j.val < i.val then .inl ⟨j.val, by have := i.isLt; omega⟩
      else .inl ⟨j.val - 1, by
        have : j.val ≠ i.val := fun e ↦ hj (congrArg Sum.inl (Fin.ext e))
        have := j.isLt; omega⟩
    | ⟨.inr u, _⟩ => .inr u
  left_inv
    | .inl j => by
      dsimp only; by_cases h1 : j.val < i.val
      · simp only [h1, ↓reduceIte, ↓reduceDIte, Fin.eta]
      · have h2 : ¬ j.val + 1 < i.val := by omega
        simp only [h1, ↓reduceIte, Fin.val_mk, h2, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by simp))
    | .inr _ => rfl
  right_inv
    | ⟨.inl j, hj⟩ => by
      have : j.val ≠ i.val := fun e ↦ hj (congrArg Sum.inl (Fin.ext e))
      dsimp only; apply Subtype.ext; by_cases h1 : j.val < i.val
      · simp only [h1, ↓reduceDIte, ↓reduceIte]
      · have h2 : ¬ j.val - 1 < i.val := by omega
        simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext (by simp only; omega))
    | ⟨.inr _, _⟩ => rfl

private def sumSumCommEquiv (A B C D : Type*) : (A ⊕ B) ⊕ (C ⊕ D) ≃ (A ⊕ C) ⊕ (B ⊕ D) where
  toFun
    | .inl (.inl a) => .inl (.inl a) | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl c) => .inl (.inr c) | .inr (.inr d) => .inr (.inr d)
  invFun
    | .inl (.inl a) => .inl (.inl a) | .inr (.inl b) => .inl (.inr b)
    | .inl (.inr c) => .inr (.inl c) | .inr (.inr d) => .inr (.inr d)
  left_inv | .inl (.inl _) | .inl (.inr _) | .inr (.inl _) | .inr (.inr _) => rfl
  right_inv | .inl (.inl _) | .inl (.inr _) | .inr (.inl _) | .inr (.inr _) => rfl

private def glueVertEquiv (n₁ k₁ : ℕ) (i₁ : Fin n₁) (n₂ k₂ : ℕ) (i₂ : Fin n₂) :
    Fin (n₁ - 1 + (n₂ - 1)) ⊕ Fin (k₁ + k₂) ≃
      ↥(({(Sum.inl i₁ : Fin n₁ ⊕ Fin k₁)}ᶜ : Set (Fin n₁ ⊕ Fin k₁))) ⊕
        ↥(({(Sum.inl i₂ : Fin n₂ ⊕ Fin k₂)}ᶜ : Set (Fin n₂ ⊕ Fin k₂))) :=
  ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (sumSumCommEquiv _ _ _ _)).trans
    ((deleteLeafEquiv i₁).sumCongr (deleteLeafEquiv i₂))

private theorem glueRaw_isTree {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) (a₀ : V₁) (b₀ : V₂) :
    ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (.inl a₀) (.inr b₀)).IsTree := by
  classical
  have : Fintype V₁ := Fintype.ofFinite V₁; have : Fintype V₂ := Fintype.ofFinite V₂
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hG₁.connected.sum_sup_edge (v := a₀) (w := b₀) hG₂.connected, ?_⟩
  have hsum : (G₁ ⊕g G₂).edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card := by
    simpa [SimpleGraph.edgeFinset_card, Fintype.card_sum] using
      Fintype.card_congr (SimpleGraph.edgeSetSumEquiv (G := G₁) (H := G₂))
  have hdisj : Disjoint (G₁ ⊕g G₂).edgeFinset
      (SimpleGraph.edge (Sum.inl a₀ : V₁ ⊕ V₂) (.inr b₀)).edgeFinset := by
    rw [SimpleGraph.disjoint_edgeFinset, SimpleGraph.disjoint_left]; intro x y h1 h2
    simp only [SimpleGraph.edge_adj] at h2
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SimpleGraph.not_adj_sum_inl_inr a₀ b₀ h1
    · exact SimpleGraph.not_adj_sum_inl_inr a₀ b₀ h1.symm
  have hedge : (SimpleGraph.edge (Sum.inl a₀ : V₁ ⊕ V₂) (.inr b₀)).edgeFinset =
      {s((Sum.inl a₀ : V₁ ⊕ V₂), .inr b₀)} := by
    ext e; induction e using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.edge_adj,
        Finset.mem_singleton, Sym2.eq_iff, ne_eq]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have h1 := hG₁.card_edgeFinset; have h2 := hG₂.card_edgeFinset
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.edgeFinset_sup, Finset.card_union_of_disjoint hdisj, hsum, hedge,
    Finset.card_singleton, Fintype.card_sum]; omega

private lemma neighborSet_sum_sup_edge_inl {V₁ V₂ : Type*} [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (a₀ : V₁) (b₀ : V₂) (x : V₁) :
    ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (.inl a₀) (.inr b₀)).neighborSet (.inl x) =
      if x = a₀ then insert (.inr b₀) (Sum.inl '' G₁.neighborSet x)
      else Sum.inl '' G₁.neighborSet x := by
  ext z; rw [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  by_cases hx : x = a₀
  · subst hx; simp only [↓reduceIte]; rcases z with x' | y' <;> simp [eq_comm]
  · simp only [hx, ↓reduceIte]; rcases z with x' | y' <;> simp [hx]

private lemma neighborSet_sum_sup_edge_inr {V₁ V₂ : Type*} [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (a₀ : V₁) (b₀ : V₂) (y : V₂) :
    ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (.inl a₀) (.inr b₀)).neighborSet (.inr y) =
      if y = b₀ then insert (.inl a₀) (Sum.inr '' G₂.neighborSet y)
      else Sum.inr '' G₂.neighborSet y := by
  ext z; rw [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  by_cases hy : y = b₀
  · subst hy; simp only [↓reduceIte]; rcases z with x' | y' <;> simp [eq_comm]
  · simp only [hy, ↓reduceIte]; rcases z with x' | y' <;> simp [hy]

private theorem card_neighborSet_compl_leaf {n k : ℕ} (T : TreeFeynmanGraph n k) (hk : 1 ≤ k)
    (i : Fin n) (x : ↥(({(Sum.inl i : Fin n ⊕ Fin k)}ᶜ : Set (Fin n ⊕ Fin k)))) :
    ((T.1.induce {(.inl i)}ᶜ).neighborSet x).ncard =
      if x.1 = .inr (T.leafAnchor hk i) then (T.1.neighborSet x.1).ncard - 1
      else (T.1.neighborSet x.1).ncard := by
  classical
  have himg : Subtype.val '' (T.1.induce ({(.inl i)}ᶜ : Set (Fin n ⊕ Fin k))).neighborSet x =
      T.1.neighborSet x.1 \ {.inl i} := by
    ext y; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subtype.exists,
      Set.mem_compl_iff, Set.mem_singleton_iff, exists_and_right, exists_eq_right, Set.mem_sdiff]
    tauto
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  by_cases hx : x.1 = .inr (T.leafAnchor hk i)
  · have hmem : (.inl i : Fin n ⊕ Fin k) ∈ T.1.neighborSet x.1 := by
      rw [hx, SimpleGraph.mem_neighborSet]; exact (T.adj_inl_leafAnchor hk i).symm
    have hadd := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
    simp only [hx, ↓reduceIte]; rw [hx] at hadd; omega
  · have hnot : (.inl i : Fin n ⊕ Fin k) ∉ T.1.neighborSet x.1 := fun hadj ↦
      hx (T.eq_leafAnchor_of_adj hk hadj.symm)
    simp only [hx, ↓reduceIte, Set.sdiff_singleton_eq_self hnot]

private lemma ncard_neighborSet_compl_add_one {n k : ℕ} (T : TreeFeynmanGraph n k) (hk : 1 ≤ k)
    (i : Fin n) :
    ((T.1.induce ({(.inl i)}ᶜ : Set (Fin n ⊕ Fin k))).neighborSet
        ⟨.inr (T.leafAnchor hk i), by simp⟩).ncard + 1 =
      (T.1.neighborSet (.inr (T.leafAnchor hk i))).ncard := by
  rw [card_neighborSet_compl_leaf T hk i]
  have hmem : (.inl i : Fin n ⊕ Fin k) ∈ T.1.neighborSet (.inr (T.leafAnchor hk i)) :=
    (T.adj_inl_leafAnchor hk i).symm
  have hpos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hmem⟩
  simp only [↓reduceIte]; exact Nat.sub_add_cancel hpos

private theorem ncard_neighborSet_glueRaw {n₁ k₁ n₂ k₂ : ℕ}
    (T₁ : TreeFeynmanGraph n₁ k₁) (i₁ : Fin n₁) (hk₁ : 1 ≤ k₁)
    (T₂ : TreeFeynmanGraph n₂ k₂) (i₂ : Fin n₂) (hk₂ : 1 ≤ k₂) :
    let R₁ := ↥(({(Sum.inl i₁ : Fin n₁ ⊕ Fin k₁)}ᶜ : Set (Fin n₁ ⊕ Fin k₁)))
    let R₂ := ↥(({(Sum.inl i₂ : Fin n₂ ⊕ Fin k₂)}ᶜ : Set (Fin n₂ ⊕ Fin k₂)))
    let G₁ := T₁.1.induce ({(.inl i₁)}ᶜ : Set (Fin n₁ ⊕ Fin k₁))
    let G₂ := T₂.1.induce ({(.inl i₂)}ᶜ : Set (Fin n₂ ⊕ Fin k₂))
    let a₀ : R₁ := ⟨.inr (T₁.leafAnchor hk₁ i₁), by simp⟩
    let b₀ : R₂ := ⟨.inr (T₂.leafAnchor hk₂ i₂), by simp⟩
    let G := (G₁ ⊕g G₂) ⊔ SimpleGraph.edge (.inl a₀) (.inr b₀)
    (∀ x : R₁, (G.neighborSet (.inl x)).ncard = (T₁.1.neighborSet x.1).ncard) ∧
      (∀ y : R₂, (G.neighborSet (.inr y)).ncard = (T₂.1.neighborSet y.1).ncard) := by
  intro R₁ R₂ G₁ G₂ a₀ b₀ G; classical
  have : Finite R₁ := Subtype.finite; have : Finite R₂ := Subtype.finite
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [neighborSet_sum_sup_edge_inl]
    by_cases hx : x = a₀
    · subst hx; simp only [↓reduceIte]
      rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inl_injective]
      exact ncard_neighborSet_compl_add_one T₁ hk₁ i₁
    · have hxv : x.1 ≠ .inr (T₁.leafAnchor hk₁ i₁) := fun h ↦ hx (Subtype.ext h)
      simp only [hx, ↓reduceIte]; rw [Set.ncard_image_of_injective _ Sum.inl_injective]
      change ((T₁.1.induce _).neighborSet x).ncard = _
      rw [card_neighborSet_compl_leaf T₁ hk₁ i₁ x]; simp only [hxv, ↓reduceIte]
  · rw [neighborSet_sum_sup_edge_inr]
    by_cases hy : y = b₀
    · subst hy; simp only [↓reduceIte]
      rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inr_injective]
      exact ncard_neighborSet_compl_add_one T₂ hk₂ i₂
    · have hyv : y.1 ≠ .inr (T₂.leafAnchor hk₂ i₂) := fun h ↦ hy (Subtype.ext h)
      simp only [hy, ↓reduceIte]; rw [Set.ncard_image_of_injective _ Sum.inr_injective]
      change ((T₂.1.induce _).neighborSet y).ncard = _
      rw [card_neighborSet_compl_leaf T₂ hk₂ i₂ y]; simp only [hyv, ↓reduceIte]

/-- Subtree gluing (`counting.tex:489`, Fig. 5): given two tree Feynman diagrams `T₁` and `T₂`
with internal vertices (`1 ≤ k₁`, `1 ≤ k₂`) and chosen external legs `i₁ : Fin n₁`, `i₂ : Fin n₂`,
delete the leaves `.inl i₁` and `.inl i₂` and join their unique internal neighbors by an
internal propagator edge. -/
noncomputable def glueTreeFeynmanGraph {n₁ k₁ n₂ k₂ : ℕ}
    (T₁ : TreeFeynmanGraph n₁ k₁) (i₁ : Fin n₁) (T₂ : TreeFeynmanGraph n₂ k₂) (i₂ : Fin n₂)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) : TreeFeynmanGraph (n₁ - 1 + (n₂ - 1)) (k₁ + k₂) :=
  let G₁ := T₁.1.induce ({(.inl i₁)}ᶜ : Set (Fin n₁ ⊕ Fin k₁))
  let G₂ := T₂.1.induce ({(.inl i₂)}ᶜ : Set (Fin n₂ ⊕ Fin k₂))
  let a₀ : ↥(({(Sum.inl i₁ : Fin n₁ ⊕ Fin k₁)}ᶜ : Set (Fin n₁ ⊕ Fin k₁))) :=
    ⟨.inr (T₁.leafAnchor hk₁ i₁), by simp⟩
  let b₀ : ↥(({(Sum.inl i₂ : Fin n₂ ⊕ Fin k₂)}ᶜ : Set (Fin n₂ ⊕ Fin k₂))) :=
    ⟨.inr (T₂.leafAnchor hk₂ i₂), by simp⟩
  let Graw := (G₁ ⊕g G₂) ⊔ SimpleGraph.edge (.inl a₀) (.inr b₀)
  let e := glueVertEquiv n₁ k₁ i₁ n₂ k₂ i₂
  ⟨Graw.comap e, by
    classical
    let hiso := SimpleGraph.Iso.comap e Graw
    have ht1 : G₁.IsTree := ⟨T₁.isTree.connected.induce_compl_singleton_of_degree_eq_one
      (T₁.degree_inl i₁), T₁.isTree.isAcyclic.induce _⟩
    have ht2 : G₂.IsTree := ⟨T₂.isTree.connected.induce_compl_singleton_of_degree_eq_one
      (T₂.degree_inl i₂), T₂.isTree.isAcyclic.induce _⟩
    have hnc := ncard_neighborSet_glueRaw T₁ i₁ hk₁ T₂ i₂ hk₂
    rw [isSeriesReduced_def]
    refine ⟨hiso.isTree_iff.mpr (glueRaw_isTree ht1 ht2 a₀ b₀), fun j ↦ ?_, fun u ↦ ?_⟩
    · rw [ncard_neighborSet_iso hiso (.inl j)]
      rcases hfj : finSumFinEquiv.symm j with j₁ | j₂
      · have he : hiso (.inl j) = .inl (deleteLeafEquiv i₁ (.inl j₁)) := by
          change e (.inl j) = _; simp [e, glueVertEquiv, sumSumCommEquiv, hfj]
        rw [he, hnc.1, SimpleGraph.ncard_neighborSet]; exact T₁.degree_inl _
      · have he : hiso (.inl j) = .inr (deleteLeafEquiv i₂ (.inl j₂)) := by
          change e (.inl j) = _; simp [e, glueVertEquiv, sumSumCommEquiv, hfj]
        rw [he, hnc.2, SimpleGraph.ncard_neighborSet]; exact T₂.degree_inl _
    · rw [ncard_neighborSet_iso hiso (.inr u)]
      rcases hfu : finSumFinEquiv.symm u with u₁ | u₂
      · have he : hiso (.inr u) = .inl ⟨.inr u₁, by simp⟩ := by
          change e (.inr u) = _; simp [e, glueVertEquiv, sumSumCommEquiv, hfu, deleteLeafEquiv]
        rw [he, hnc.1, SimpleGraph.ncard_neighborSet]; exact T₁.three_le_degree_inr u₁
      · have he : hiso (.inr u) = .inr ⟨.inr u₂, by simp⟩ := by
          change e (.inr u) = _; simp [e, glueVertEquiv, sumSumCommEquiv, hfu, deleteLeafEquiv]
        rw [he, hnc.2, SimpleGraph.ncard_neighborSet]; exact T₂.three_le_degree_inr u₂⟩

/-- Projection from vertices of `glueTreeFeynmanGraph` back into
`(Fin n₁ ⊕ Fin k₁) ⊕ (Fin n₂ ⊕ Fin k₂)`. -/
def glueVertVal (n₁ k₁ : ℕ) (i₁ : Fin n₁) (n₂ k₂ : ℕ) (i₂ : Fin n₂)
    (x : Fin (n₁ - 1 + (n₂ - 1)) ⊕ Fin (k₁ + k₂)) : (Fin n₁ ⊕ Fin k₁) ⊕ (Fin n₂ ⊕ Fin k₂) :=
  Sum.map Subtype.val Subtype.val (glueVertEquiv n₁ k₁ i₁ n₂ k₂ i₂ x)

@[simp]
theorem glueVertVal_inl {n₁ k₁ : ℕ} (i₁ : Fin n₁) {n₂ k₂ : ℕ} (i₂ : Fin n₂)
    (j : Fin (n₁ - 1 + (n₂ - 1))) :
    glueVertVal n₁ k₁ i₁ n₂ k₂ i₂ (.inl j) =
      if h : j.val < n₁ - 1 then
        .inl (.inl (if j.val < i₁.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩))
      else
        .inr (.inl (if j.val - (n₁ - 1) < i₂.val then ⟨j.val - (n₁ - 1), by omega⟩
          else ⟨j.val - (n₁ - 1) + 1, by omega⟩)) := by
  have hinv := (finSumFinEquiv (m := n₁ - 1) (n := n₂ - 1)).apply_symm_apply j
  rcases h : finSumFinEquiv.symm j with j₁ | j₂
  · rw [h] at hinv; have hv : j.val = j₁.val := by rw [← hinv]; rfl
    have hlt : j.val < n₁ - 1 := by omega
    simp only [glueVertVal, glueVertEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      h, sumSumCommEquiv, Equiv.coe_fn_mk, deleteLeafEquiv, hlt, ↓reduceDIte]
    congr 2; simp only [hv]
  · rw [h] at hinv; have hv : j.val = (n₁ - 1) + j₂.val := by rw [← hinv]; rfl
    have hlt : ¬ j.val < n₁ - 1 := by omega
    simp only [glueVertVal, glueVertEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, h, sumSumCommEquiv, Equiv.coe_fn_mk, deleteLeafEquiv, hlt, ↓reduceDIte]
    congr 2; simp only [hv, Nat.add_sub_cancel_left]

@[simp]
theorem glueVertVal_inr {n₁ k₁ : ℕ} (i₁ : Fin n₁) {n₂ k₂ : ℕ} (i₂ : Fin n₂)
    (u : Fin (k₁ + k₂)) :
    glueVertVal n₁ k₁ i₁ n₂ k₂ i₂ (.inr u) =
      if h : u.val < k₁ then .inl (.inr ⟨u.val, h⟩) else .inr (.inr ⟨u.val - k₁, by omega⟩) := by
  have hinv := (finSumFinEquiv (m := k₁) (n := k₂)).apply_symm_apply u
  rcases h : finSumFinEquiv.symm u with u₁ | u₂
  · rw [h] at hinv; have hv : u.val = u₁.val := by rw [← hinv]; rfl
    have hlt : u.val < k₁ := by omega
    simp only [glueVertVal, glueVertEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      h, sumSumCommEquiv, Equiv.coe_fn_mk, deleteLeafEquiv, hlt, ↓reduceDIte]
    exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by simp [hv]))
  · rw [h] at hinv; have hv : u.val = k₁ + u₂.val := by rw [← hinv]; rfl
    have hlt : ¬ u.val < k₁ := by omega
    simp only [glueVertVal, glueVertEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      h, sumSumCommEquiv, Equiv.coe_fn_mk, deleteLeafEquiv, hlt, ↓reduceDIte]
    exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by simp only; omega))

/-- Adjacency characterization for `glueTreeFeynmanGraph`. -/
theorem glueTreeFeynmanGraph_adj_iff {n₁ k₁ n₂ k₂ : ℕ}
    (T₁ : TreeFeynmanGraph n₁ k₁) (i₁ : Fin n₁) (T₂ : TreeFeynmanGraph n₂ k₂) (i₂ : Fin n₂)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : Fin (n₁ - 1 + (n₂ - 1)) ⊕ Fin (k₁ + k₂)) :
    (glueTreeFeynmanGraph T₁ i₁ T₂ i₂ hk₁ hk₂).1.Adj x y ↔
      match glueVertVal n₁ k₁ i₁ n₂ k₂ i₂ x, glueVertVal n₁ k₁ i₁ n₂ k₂ i₂ y with
      | .inl a, .inl a' => T₁.1.Adj a a' | .inr b, .inr b' => T₂.1.Adj b b'
      | .inl a, .inr b => a = .inr (T₁.leafAnchor hk₁ i₁) ∧ b = .inr (T₂.leafAnchor hk₂ i₂)
      | .inr b, .inl a => a = .inr (T₁.leafAnchor hk₁ i₁) ∧ b = .inr (T₂.leafAnchor hk₂ i₂) := by
  change (((T₁.1.induce _ ⊕g T₂.1.induce _) ⊔
      SimpleGraph.edge (.inl ⟨.inr (T₁.leafAnchor hk₁ i₁), _⟩)
        (.inr ⟨.inr (T₂.leafAnchor hk₂ i₂), _⟩)).Adj
      (glueVertEquiv n₁ k₁ i₁ n₂ k₂ i₂ x) (glueVertEquiv n₁ k₁ i₁ n₂ k₂ i₂ y)) ↔ _
  simp only [glueVertVal]
  rcases glueVertEquiv n₁ k₁ i₁ n₂ k₂ i₂ x with a | b <;>
    rcases glueVertEquiv n₁ k₁ i₁ n₂ k₂ i₂ y with a' | b' <;>
    simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, Subtype.ext_iff, and_comm]

/-- Node count formula for gluing (`counting.tex:489`): the glued tree diagram has
`(n₁ + k₁) + (n₂ + k₂) - 2` nodes. -/
theorem glueTreeFeynmanGraph_card_verts {n₁ k₁ n₂ k₂ : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂) :
    Fintype.card (Fin (n₁ - 1 + (n₂ - 1)) ⊕ Fin (k₁ + k₂)) =
      Fintype.card (Fin n₁ ⊕ Fin k₁) + Fintype.card (Fin n₂ ⊕ Fin k₂) - 2 := by
  have := Fin.pos i₁; have := Fin.pos i₂; simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- Edge count formula for gluing: gluing decreases the total edge count by `1`. -/
theorem glueTreeFeynmanGraph_card_edgeFinset {n₁ k₁ n₂ k₂ : ℕ}
    (T₁ : TreeFeynmanGraph n₁ k₁) (i₁ : Fin n₁) (T₂ : TreeFeynmanGraph n₂ k₂) (i₂ : Fin n₂)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    [Fintype (glueTreeFeynmanGraph T₁ i₁ T₂ i₂ hk₁ hk₂).1.edgeSet]
    [Fintype T₁.1.edgeSet] [Fintype T₂.1.edgeSet] :
    (glueTreeFeynmanGraph T₁ i₁ T₂ i₂ hk₁ hk₂).1.edgeFinset.card =
      T₁.1.edgeFinset.card + T₂.1.edgeFinset.card - 1 := by
  rw [(glueTreeFeynmanGraph T₁ i₁ T₂ i₂ hk₁ hk₂).card_edgeFinset, T₁.card_edgeFinset,
    T₂.card_edgeFinset]
  have := Fin.pos i₁; have := Fin.pos i₂; omega

/-- Underlying star graph on `Fin n ⊕ Fin 1` centered at the single internal vertex `.inr 0`. -/
def starGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin 1) :=
  SimpleGraph.starGraph (.inr (0 : Fin 1))

/-- The `n`-point star tree Feynman diagram (`TreeFeynmanGraph n 1`) for `3 ≤ n`. -/
def starGraphFeynman (n : ℕ) (hn : 3 ≤ n) : TreeFeynmanGraph n 1 :=
  ⟨starGraph n, by
    have : Nontrivial (Fin n ⊕ Fin 1) := ⟨⟨.inl ⟨0, by omega⟩, .inr 0, by simp⟩⟩
    have htree : (starGraph n).IsTree :=
      (SimpleGraph.isCompleteCaterpillar_starGraph
        (Sum.inr (0 : Fin 1) : Fin n ⊕ Fin 1)).isCaterpillar.isTree
    rw [isSeriesReduced_def]; refine ⟨htree, fun i ↦ ?_, fun u ↦ ?_⟩
    · have hs : (starGraph n).neighborSet (.inl i) = {(Sum.inr (0 : Fin 1) : Fin n ⊕ Fin 1)} := by
        ext (j | v)
        · simp [SimpleGraph.mem_neighborSet, starGraph]
        · obtain rfl := Fin.eq_zero v; simp [SimpleGraph.mem_neighborSet, starGraph]
      rw [hs, Set.ncard_singleton]
    · obtain rfl := Fin.eq_zero u
      have hs : (starGraph n).neighborSet (.inr 0) = Sum.inl '' Set.univ := by
        ext (j | v)
        · simp [SimpleGraph.mem_neighborSet, starGraph]
        · obtain rfl := Fin.eq_zero v; simp [SimpleGraph.mem_neighborSet, starGraph]
      rw [hs, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]; exact hn⟩

/-- Adjacency characterization for `starGraphFeynman`. -/
@[simp]
theorem starGraphFeynman_adj_iff (n : ℕ) (hn : 3 ≤ n) (x y : Fin n ⊕ Fin 1) :
    (starGraphFeynman n hn).1.Adj x y ↔ (x.isLeft ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y.isLeft) := by
  change (SimpleGraph.starGraph (.inr (0 : Fin 1))).Adj x y ↔ _
  rcases x with i | u <;> rcases y with j | v <;>
    simp [SimpleGraph.starGraph_adj, Fin.eq_zero]

/-- The 3-point star diagram (`TreeFeynmanGraph 3 1`) used in Fig. 5 (`counting.tex:493-560`). -/
def star3 : TreeFeynmanGraph 3 1 := starGraphFeynman 3 (by decide)

@[simp]
theorem star3_adj_iff (x y : Fin 3 ⊕ Fin 1) :
    star3.1.Adj x y ↔ (x.isLeft ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y.isLeft) :=
  starGraphFeynman_adj_iff 3 (by decide) x y

@[simp]
theorem star3_leafAnchor (i : Fin 3) : star3.leafAnchor (by decide) i = 0 :=
  Subsingleton.elim _ _

end Gluing

end Papers.arxiv_2510_24866
