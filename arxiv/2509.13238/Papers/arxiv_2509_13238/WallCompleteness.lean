module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "On the Hardness
   of Order Finding and Equivalence Testing for ROABPs", arXiv:2509.13238,
   https://arxiv.org/abs/2509.13238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13238.WallReduction

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Cut-Metric Helpers and Completeness of the Brick-Slab Wall Reduction

This module establishes the shared cut-size and `F`-cut-rank bounds
(`card_le_cutSize_of_lowerTriangular`, `card_le_cutRankOver_of_lowerTriangular`,
`cutRankOver_le_card_active_rows`), the canonical-edge graph `idxGraph G`, and the completeness
direction (`wallSimpleGraph_completeness`) of the unified brick-slab wall reduction for both
`CutWidth3` and `LinearRankWidth F`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2509_13238

open Finset Cslib.Complexity

namespace WallReduction

/-! ### General Cut-Size and Cut-Rank Bounds -/

section CutMetricLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If every vertex in `P \ R` has no neighbor in `Pᶜ`, then the `F`-cut-rank of `P` is at most
`R.card`. -/
private theorem cutRankOver_le_card_active_rows (F : Type*) [Field F] (G : SimpleGraph V)
    (P R : Finset V) (hact : ∀ a ∈ P, (∃ b ∈ Pᶜ, G.Adj a b) → a ∈ R) :
    G.cutRankOver F (P : Set V) ≤ R.card := by
  classical
  rw [SimpleGraph.cutRankOver_eq_matrix_rank, Matrix.rank_eq_finrank_span_row]
  let Rsub : Finset (P : Set V) := Finset.univ.filter fun u => u.1 ∈ R
  have hRsub_le : Rsub.card ≤ R.card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h => Subtype.ext h)
  have hle : Submodule.span F (Set.range (G.cutMatrix F (P : Set V)).row) ≤
      Submodule.span F (↑(Rsub.image (G.cutMatrix F (P : Set V)).row) :
        Set (((P : Set V)ᶜ : Set V) → F)) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    by_cases hu : u ∈ Rsub
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))
    · have hrow0 : (G.cutMatrix F (P : Set V)).row u = 0 := by
        funext v
        simp only [Matrix.row_apply, SimpleGraph.cutMatrix_apply, Pi.zero_apply]
        have hnadj : ¬ G.Adj u.1 v.1 := by
          intro hadj
          have hvPc : v.1 ∈ Pᶜ := Finset.mem_compl.mpr v.2
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hact u.1 u.2 ⟨v.1, hvPc, hadj⟩⟩)
        simp [hnadj]
      rw [hrow0]
      exact Submodule.zero_mem _
  have hcard := finrank_span_le_card (R := F)
    (s := (↑(Rsub.image (G.cutMatrix F (P : Set V)).row) : Set (((P : Set V)ᶜ : Set V) → F)))
  exact (Submodule.finrank_mono hle).trans
    (hcard.trans (by simpa using (Finset.card_image_le (s := Rsub)).trans hRsub_le))

/-- Lower-triangular crossing witness bound for `cutSize`. -/
theorem card_le_cutSize_of_lowerTriangular (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) {k : ℕ} (a b : Fin k → V) (ha : ∀ i, a i ∈ P) (hb : ∀ i, b i ∈ Pᶜ)
    (hdiag : ∀ i, G.Adj (a i) (b i)) (hlower : ∀ i j : Fin k, i < j → ¬ G.Adj (a i) (b j)) :
    k ≤ cutSize G P := by
  rw [cutSize_eq_card_interedges]
  simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k)))
    (fun i => (a i, b i))
    (fun i _ => by
      simp only [Finset.mem_coe, SimpleGraph.mem_interedges_iff]
      exact ⟨ha i, hb i, hdiag i⟩)
    (fun i _ j _ h => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · have hb_eq : b i = b j := congrArg Prod.snd h
        exact hlower i j hij (hb_eq ▸ hdiag i)
      · have hb_eq : b j = b i := (congrArg Prod.snd h).symm
        exact hlower j i hji (hb_eq ▸ hdiag j))

/-- Lower-triangular crossing witness bound for `cutRankOver F` over EVERY field `F`. -/
theorem card_le_cutRankOver_of_lowerTriangular (F : Type*) [Field F] (G : SimpleGraph V)
    (P : Finset V) {k : ℕ} (a b : Fin k → V) (ha : ∀ i, a i ∈ P) (hb : ∀ i, b i ∈ Pᶜ)
    (hdiag : ∀ i, G.Adj (a i) (b i)) (hlower : ∀ i j : Fin k, i < j → ¬ G.Adj (a i) (b j)) :
    k ≤ G.cutRankOver F (P : Set V) := by
  classical
  rw [SimpleGraph.cutRankOver_eq_matrix_rank]
  let a' : Fin k → (P : Set V) := fun i => ⟨a i, ha i⟩
  let b' : Fin k → ((P : Set V)ᶜ : Set V) := fun j => ⟨b j, Finset.mem_compl.mp (hb j)⟩
  let A : Matrix (Fin k) (Fin k) F :=
    Matrix.of fun i j => G.cutMatrix F (P : Set V) (a' i) (b' j)
  have htri : A.IsLowerTriangular := fun i j hij => by
    simp only [A, Matrix.of_apply, SimpleGraph.cutMatrix_apply, a', b']
    exact ite_eq_right (hlower i j hij)
  have hdiagA : ∀ i : Fin k, A i i = 1 := fun i => by
    simp only [A, Matrix.of_apply, SimpleGraph.cutMatrix_apply, a', b']
    exact ite_eq_left (hdiag i)
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular A htri]
    simp [hdiagA]
  have hrankA : A.rank = k := by
    have hsurj : A.mulVec.Surjective := by
      have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
      intro y
      exact ⟨A⁻¹ *ᵥ y, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]⟩
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
  let restr : (Submodule.span F (Set.range (G.cutMatrix F (P : Set V)).row)) →ₗ[F] (Fin k → F) :=
    (LinearMap.funLeft F F b').domRestrict _
  have hrow : Submodule.span F (Set.range A.row) ≤ LinearMap.range restr := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨(G.cutMatrix F (P : Set V)).row (a' i), Submodule.subset_span ⟨a' i, rfl⟩⟩, ?_⟩
    funext j
    rfl
  rw [← hrankA, Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono hrow).trans (LinearMap.finrank_range_le restr)

end CutMetricLemmas

/-! ### Edge-Cut Correspondence for `canonicalEdges G` -/

section CanonicalEdgeGraph

/-- Simple graph on `Fin G.distinctVertices.length` isomorphic to `G.induced`. -/
@[expose] def idxGraph (G : Cslib.Complexity.Graph) :
    SimpleGraph (Fin G.distinctVertices.length) :=
  G.induced.comap G.vertexEquiv

instance instDecidableRelIdxGraph (G : Cslib.Complexity.Graph) :
    DecidableRel (idxGraph G).Adj := by
  intro i j
  change Decidable (G.toSimpleGraph.Adj (G.vertexEquiv i).1 (G.vertexEquiv j).1)
  exact decidable_of_iff (G.adjBool _ _ = true) (Graph.adjBool_eq_true_iff G _ _)

/-- Graph isomorphism between `G.induced` and the indexed simple graph `idxGraph G`. -/
def idxGraph_iso (G : Cslib.Complexity.Graph) : G.induced ≃g idxGraph G where
  toEquiv := G.vertexEquiv.symm
  map_rel_iff' := by
    intro a b
    change G.induced.Adj (G.vertexEquiv (G.vertexEquiv.symm a))
      (G.vertexEquiv (G.vertexEquiv.symm b)) ↔ G.induced.Adj a b
    simp

private theorem idxGraph_adj_iff (G : Cslib.Complexity.Graph)
    (i j : Fin G.distinctVertices.length) :
    (idxGraph G).Adj i j ↔
      G.toSimpleGraph.Adj (G.distinctVertices.getD i.val 0) (G.distinctVertices.getD j.val 0) := by
  change G.toSimpleGraph.Adj (G.vertexEquiv i).1 (G.vertexEquiv j).1 ↔ _
  rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]

/-- Ordered endpoint pair `(u, v)` (`u < v`) of the `eIdx`-th canonical edge of `G`. -/
def edgeEnds (G : Cslib.Complexity.Graph) (eIdx : Fin (canonicalEdges G).length) :
    Fin G.distinctVertices.length × Fin G.distinctVertices.length :=
  have h := (canonicalEdges_mem_iff G ((canonicalEdges G)[eIdx.val])).mp
    (List.getElem_mem eIdx.isLt)
  (⟨((canonicalEdges G)[eIdx.val]).1, lt_trans h.1 h.2.1⟩,
   ⟨((canonicalEdges G)[eIdx.val]).2, h.2.1⟩)

theorem edgeEnds_fst_val (G : Cslib.Complexity.Graph) (eIdx : Fin (canonicalEdges G).length) :
    (edgeEnds G eIdx).1.val = ((canonicalEdges G)[eIdx.val]).1 := by rfl

theorem edgeEnds_snd_val (G : Cslib.Complexity.Graph) (eIdx : Fin (canonicalEdges G).length) :
    (edgeEnds G eIdx).2.val = ((canonicalEdges G)[eIdx.val]).2 := by rfl

private theorem edgeEnds_lt (G : Cslib.Complexity.Graph) (eIdx : Fin (canonicalEdges G).length) :
    (edgeEnds G eIdx).1.val < (edgeEnds G eIdx).2.val :=
  ((canonicalEdges_mem_iff G ((canonicalEdges G)[eIdx.val])).mp (List.getElem_mem eIdx.isLt)).1

private theorem edgeEnds_adj (G : Cslib.Complexity.Graph) (eIdx : Fin (canonicalEdges G).length) :
    (idxGraph G).Adj (edgeEnds G eIdx).1 (edgeEnds G eIdx).2 := by
  rw [idxGraph_adj_iff]
  exact ((canonicalEdges_mem_iff G ((canonicalEdges G)[eIdx.val])).mp
    (List.getElem_mem eIdx.isLt)).2.2

private theorem edgeEnds_injective (G : Cslib.Complexity.Graph) :
    Function.Injective (edgeEnds G) := by
  intro e₁ e₂ h
  have hpair : (canonicalEdges G)[e₁.val] = (canonicalEdges G)[e₂.val] :=
    Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)
  exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_canonicalEdges G)).mp hpair)

private theorem exists_edgeEnds_of_adj (G : Cslib.Complexity.Graph)
    {u v : Fin G.distinctVertices.length} (h : (idxGraph G).Adj u v) :
    ∃ eIdx : Fin (canonicalEdges G).length,
      ((edgeEnds G eIdx).1 = u ∧ (edgeEnds G eIdx).2 = v) ∨
      ((edgeEnds G eIdx).1 = v ∧ (edgeEnds G eIdx).2 = u) := by
  have hadj : G.toSimpleGraph.Adj (G.distinctVertices.getD u.val 0)
      (G.distinctVertices.getD v.val 0) := (idxGraph_adj_iff G u v).mp h
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h.ne) with hlt | hgt
  · have hmem : (u.val, v.val) ∈ canonicalEdges G :=
      (canonicalEdges_mem_iff G (u.val, v.val)).mpr ⟨hlt, v.isLt, hadj⟩
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨idx, hidx⟩, Or.inl ⟨Fin.ext ?_, Fin.ext ?_⟩⟩
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  · have hmem : (v.val, u.val) ∈ canonicalEdges G :=
      (canonicalEdges_mem_iff G (v.val, u.val)).mpr ⟨hgt, u.isLt, hadj.symm⟩
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨idx, hidx⟩, Or.inr ⟨Fin.ext ?_, Fin.ext ?_⟩⟩
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq

/-- Crossing edges of `U` in `idxGraph G` counted via `Fin (canonicalEdges G).length`. -/
def crossingEdgeIdx (G : Cslib.Complexity.Graph)
    (U : Finset (Fin G.distinctVertices.length)) : Finset (Fin (canonicalEdges G).length) :=
  Finset.univ.filter fun eIdx =>
    ((edgeEnds G eIdx).1 ∈ U ∧ (edgeEnds G eIdx).2 ∉ U) ∨
    ((edgeEnds G eIdx).2 ∈ U ∧ (edgeEnds G eIdx).1 ∉ U)

theorem mem_crossingEdgeIdx {G : Cslib.Complexity.Graph}
    {U : Finset (Fin G.distinctVertices.length)} {eIdx : Fin (canonicalEdges G).length} :
    eIdx ∈ crossingEdgeIdx G U ↔
      ((edgeEnds G eIdx).1 ∈ U ∧ (edgeEnds G eIdx).2 ∉ U) ∨
      ((edgeEnds G eIdx).2 ∈ U ∧ (edgeEnds G eIdx).1 ∉ U) := by
  simp [crossingEdgeIdx]

theorem card_crossingEdgeIdx_eq_cutSize (G : Cslib.Complexity.Graph)
    (U : Finset (Fin G.distinctVertices.length)) :
    (crossingEdgeIdx G U).card = cutSize (idxGraph G) U := by
  rw [cutSize_eq_card_interedges]
  unfold crossingEdgeIdx
  refine Finset.card_bij
    (fun eIdx _ =>
      if (edgeEnds G eIdx).1 ∈ U then ((edgeEnds G eIdx).1, (edgeEnds G eIdx).2)
      else ((edgeEnds G eIdx).2, (edgeEnds G eIdx).1))
    ?_ ?_ ?_
  · intro eIdx he
    have hc := (Finset.mem_filter.mp he).2
    rw [SimpleGraph.mem_interedges_iff]
    split_ifs with h1
    · rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact ⟨h1, Finset.mem_compl.mpr h2, edgeEnds_adj G eIdx⟩
      · exact absurd h1 h2
    · rcases hc with ⟨h1', _⟩ | ⟨h2, _⟩
      · exact absurd h1' h1
      · exact ⟨h2, Finset.mem_compl.mpr h1, (edgeEnds_adj G eIdx).symm⟩
  · intro e₁ h₁ e₂ h₂ heq
    have hc1 := (Finset.mem_filter.mp h₁).2
    have hc2 := (Finset.mem_filter.mp h₂).2
    have hlt1 := edgeEnds_lt G e₁
    have hlt2 := edgeEnds_lt G e₂
    split_ifs at heq with ha1 ha2 ha2
    · exact edgeEnds_injective G heq
    · exfalso
      have hfst : (edgeEnds G e₁).1 = (edgeEnds G e₂).2 := congrArg Prod.fst heq
      have hsnd : (edgeEnds G e₁).2 = (edgeEnds G e₂).1 := congrArg Prod.snd heq
      have h1v := congrArg Fin.val hfst
      have h2v := congrArg Fin.val hsnd
      omega
    · exfalso
      have hfst : (edgeEnds G e₁).2 = (edgeEnds G e₂).1 := congrArg Prod.fst heq
      have hsnd : (edgeEnds G e₁).1 = (edgeEnds G e₂).2 := congrArg Prod.snd heq
      have h1v := congrArg Fin.val hfst
      have h2v := congrArg Fin.val hsnd
      omega
    · exact edgeEnds_injective G (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
  · rintro ⟨u, v⟩ hp
    rw [SimpleGraph.mem_interedges_iff] at hp
    obtain ⟨huU, hvU, hadj⟩ := hp
    rw [Finset.mem_compl] at hvU
    obtain ⟨eIdx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_edgeEnds_of_adj G hadj
    · refine ⟨eIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨h1 ▸ huU, h2 ▸ hvU⟩⟩, ?_⟩
      simp [h1, h2, huU]
    · refine ⟨eIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h2 ▸ huU, h1 ▸ hvU⟩⟩, ?_⟩
      simp [h1, h2, hvU]

end CanonicalEdgeGraph

/-! ### Completeness of the Brick-Slab Wall Layout -/

section Completeness

theorem extRow_inj {C m : ℕ} (hC : 0 < C) {e₁ e₂ : Fin m} {t₁ t₂ : Fin C}
    (h : 2 * (C * e₁.val + t₁.val) = 2 * (C * e₂.val + t₂.val)) :
    e₁ = e₂ ∧ t₁ = t₂ := by
  have hsum : C * e₁.val + t₁.val = C * e₂.val + t₂.val := by omega
  have he : e₁ = e₂ := Fin.ext (by
    have h1 : (C * e₁.val + t₁.val) / C = e₁.val := by
      rw [Nat.mul_add_div hC, Nat.div_eq_of_lt t₁.isLt, add_zero]
    have h2 : (C * e₂.val + t₂.val) / C = e₂.val := by
      rw [Nat.mul_add_div hC, Nat.div_eq_of_lt t₂.isLt, add_zero]
    rw [← h1, ← h2, hsum])
  subst he
  exact ⟨rfl, Fin.ext (by omega)⟩

private theorem not_hasVertEdge_midCol (C m r : ℕ) :
    ¬ hasVertEdge (wingSlabs C m) r (midCol C m) := by
  rintro ⟨q, hq, h | h | h | h⟩ <;> rw [midCol_eq] at h <;> omega

/-- Build the 3-block permutation of `Fin M` placing `A` first, `B` middle, `C` last. -/
private noncomputable def threeBlockPerm {M : ℕ} (A C : Finset (Fin M)) (hAC : Disjoint A C) :
    Fin M ≃ Fin M := by
  classical
  let B : Finset (Fin M) := (Finset.univ \ A) \ C
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxB).1).2 hxA
  have hCB : Disjoint C B := Finset.disjoint_left.mpr fun x hxC hxB =>
    (Finset.mem_sdiff.mp hxB).2 hxC
  have hcard : A.card + B.card + C.card = M := by
    have h1 : A ∪ B ∪ C = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true, B]
      by_cases hA : x ∈ A
      · exact Or.inl (Or.inl hA)
      · by_cases hC : x ∈ C
        · exact Or.inr hC
        · exact Or.inl (Or.inr ⟨hA, hC⟩)
    have hdisjAB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hCB.symm⟩
    have hc := congrArg Finset.card h1
    rw [Finset.card_union_of_disjoint hdisjAB_C, Finset.card_union_of_disjoint hAB,
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (by simp)).symm
  let eC : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin M → Fin M := fun i =>
    if h1 : i.val < A.card then (eA ⟨i.val, h1⟩).1
    else if h2 : i.val < A.card + B.card then (eB ⟨i.val - A.card, by omega⟩).1
    else (eC ⟨i.val - (A.card + B.card), by omega⟩).1
  have hfinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi1 hj1 hj2 hi2 hj1' hj2'
    · exact Fin.ext (Fin.mk.inj (eA.injective (Subtype.ext hij)))
    · exact absurd (hij ▸ (eA _).2) (Finset.disjoint_right.mp hAB (eB _).2)
    · exact absurd (hij ▸ (eA _).2) (Finset.disjoint_right.mp hAC (eC _).2)
    · exact absurd (hij ▸ (eB _).2) (Finset.disjoint_left.mp hAB (eA _).2)
    · have := Fin.mk.inj (eB.injective (Subtype.ext hij)); exact Fin.ext (by omega)
    · exact absurd (hij ▸ (eB _).2) (Finset.disjoint_left.mp hCB (eC _).2)
    · exact absurd (hij ▸ (eC _).2) (Finset.disjoint_left.mp hAC (eA _).2)
    · exact absurd (hij ▸ (eC _).2) (Finset.disjoint_right.mp hCB (eB _).2)
    · have := Fin.mk.inj (eC.injective (Subtype.ext hij)); exact Fin.ext (by omega)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)

private theorem threeBlockPerm_mem_left {M : ℕ} (A C : Finset (Fin M)) (hAC : Disjoint A C)
    (r : Fin M) : ((threeBlockPerm A C hAC).symm r).val < A.card ↔ r ∈ A := by
  classical
  set e := threeBlockPerm A C hAC
  have hmem : ∀ i : Fin M, i.val < A.card → e i ∈ A := by
    intro i hi
    change (if h1 : i.val < A.card then _ else _) ∈ A
    rw [dite_eq_left hi]
    exact Subtype.prop _
  have hnotmem : ∀ i : Fin M, ¬ i.val < A.card → e i ∉ A := by
    intro i hi
    set B : Finset (Fin M) := (Finset.univ \ A) \ C
    change (if h1 : i.val < A.card then _
      else if h2 : i.val < A.card + B.card then _ else _) ∉ A
    rw [dite_eq_right hi]
    split_ifs with h2
    · intro hA
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Subtype.prop _)).1).2 hA
    · intro hA
      exact Finset.disjoint_left.mp hAC hA (Subtype.prop _)
  constructor
  · intro h
    simpa [e.apply_symm_apply r] using hmem (e.symm r) h
  · intro hA
    by_contra hlt
    exact hnotmem (e.symm r) hlt (by simpa [e.apply_symm_apply r] using hA)

private theorem threeBlockPerm_notMem_right {M : ℕ} (A C : Finset (Fin M)) (hAC : Disjoint A C)
    {r : Fin M} (hr : ((threeBlockPerm A C hAC).symm r).val < A.card) : r ∉ C :=
  Finset.disjoint_left.mp hAC ((threeBlockPerm_mem_left A C hAC r).mp hr)

private def wallLeftRows (C : ℕ) (G : Cslib.Complexity.Graph)
    (π : Fin G.distinctVertices.length ≃ Fin G.distinctVertices.length)
    (v : Fin G.distinctVertices.length) : Finset (Fin (wallHeight C (canonicalEdges G).length)) :=
  Finset.univ.filter fun r =>
    ∃ (eIdx : Fin (canonicalEdges G).length) (t : Fin C), r.val = 2 * (C * eIdx.val + t.val) ∧
      (((edgeEnds G eIdx).1 = v ∧ (π.symm (edgeEnds G eIdx).2).val < (π.symm v).val) ∨
       ((edgeEnds G eIdx).2 = v ∧ (π.symm (edgeEnds G eIdx).1).val < (π.symm v).val))

private def wallRightRows (C : ℕ) (G : Cslib.Complexity.Graph)
    (π : Fin G.distinctVertices.length ≃ Fin G.distinctVertices.length)
    (v : Fin G.distinctVertices.length) : Finset (Fin (wallHeight C (canonicalEdges G).length)) :=
  Finset.univ.filter fun r =>
    ∃ (eIdx : Fin (canonicalEdges G).length) (t : Fin C), r.val = 2 * (C * eIdx.val + t.val) ∧
      (((edgeEnds G eIdx).1 = v ∧ (π.symm v).val < (π.symm (edgeEnds G eIdx).2).val) ∨
       ((edgeEnds G eIdx).2 = v ∧ (π.symm v).val < (π.symm (edgeEnds G eIdx).1).val))

private theorem wallLeftRows_disjoint_rightRows {C : ℕ} (hC : 0 < C) (G : Cslib.Complexity.Graph)
    (π : Fin G.distinctVertices.length ≃ Fin G.distinctVertices.length)
    (v : Fin G.distinctVertices.length) :
    Disjoint (wallLeftRows C G π v) (wallRightRows C G π v) := by
  rw [Finset.disjoint_left]
  intro r hL hR
  obtain ⟨e1, t1, hr1, hc1⟩ := (Finset.mem_filter.mp hL).2
  obtain ⟨e2, t2, hr2, hc2⟩ := (Finset.mem_filter.mp hR).2
  obtain ⟨rfl, rfl⟩ := extRow_inj hC (hr1.symm.trans hr2)
  have hlt := edgeEnds_lt G e1
  rcases hc1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hc2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · omega
  · exact absurd (h1a.trans h2a.symm) (Fin.ne_of_lt hlt)
  · exact absurd (h2a.trans h1a.symm) (Fin.ne_of_lt hlt)
  · omega

private noncomputable def wallRowPerm {C : ℕ} (hC : 0 < C) (G : Cslib.Complexity.Graph)
    (π : Fin G.distinctVertices.length ≃ Fin G.distinctVertices.length)
    (v : Fin G.distinctVertices.length) :
    Fin (wallHeight C (canonicalEdges G).length) ≃ Fin (wallHeight C (canonicalEdges G).length) :=
  threeBlockPerm (wallLeftRows C G π v) (wallRightRows C G π v)
    (wallLeftRows_disjoint_rightRows hC G π v)

private noncomputable def wallLayout0 {C : ℕ} (hC : 0 < C) (G : Cslib.Complexity.Graph)
    (π : Fin G.distinctVertices.length ≃ Fin G.distinctVertices.length) :
    Fin (G.distinctVertices.length *
      (wallHeight C (canonicalEdges G).length * wallCols C (canonicalEdges G).length)) ≃
      WallVert G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
        (wallCols C (canonicalEdges G).length) := by
  let n := G.distinctVertices.length
  let m := (canonicalEdges G).length
  let M := wallHeight C m
  let L := wallCols C m
  let S := midCol C m
  have hMpos : 0 < M := wallHeight_pos C m
  have hLpos : 0 < L := wallCols_pos C m
  have hMLpos : 0 < M * L := Nat.mul_pos hMpos hLpos
  let rowPerm := wallRowPerm hC G π
  exact
    { toFun := fun idx =>
        let i : Fin n := ⟨idx.val / (M * L), (Nat.div_lt_iff_lt_mul hMLpos).mpr idx.isLt⟩
        let rem := idx.val % (M * L)
        have hrem : rem < M * L := Nat.mod_lt _ hMLpos
        let c : Fin L := ⟨rem / M, (Nat.div_lt_iff_lt_mul hMpos).mpr (by rw [mul_comm]; exact hrem)⟩
        let j : Fin M := ⟨rem % M, Nat.mod_lt _ hMpos⟩
        let v := π i
        (v, if c.val = S then rowPerm v j else j, c)
      invFun := fun a =>
        let i := π.symm a.1
        let j := if a.2.2.val = S then (rowPerm a.1).symm a.2.1 else a.2.1
        ⟨i.val * (M * L) + a.2.2.val * M + j.val, by
          have h1 : a.2.2.val * M + j.val < L * M := by
            have hle : (a.2.2.val + 1) * M ≤ L * M := Nat.mul_le_mul_right M a.2.2.isLt
            nlinarith only [hle, j.isLt]
          have h2 : (i.val + 1) * (M * L) ≤ n * (M * L) := Nat.mul_le_mul_right (M * L) i.isLt
          nlinarith only [h1, h2, Nat.mul_comm L M]⟩
      left_inv := fun idx => by
        dsimp only
        have hperm : ∀ (v : Fin n) (c : ℕ) (j : Fin M),
            (if c = S then (rowPerm v).symm (if c = S then rowPerm v j else j)
              else (if c = S then rowPerm v j else j)) = j := by
          intro v c j; split_ifs <;> simp
        apply Fin.ext
        dsimp only
        rw [Equiv.symm_apply_apply, hperm]
        have h1 := Nat.div_add_mod (idx.val % (M * L)) M
        have h2 := Nat.div_add_mod idx.val (M * L)
        nlinarith only [h1, h2]
      right_inv := fun a => by
        dsimp only
        set i := π.symm a.1
        set j := if a.2.2.val = S then (rowPerm a.1).symm a.2.1 else a.2.1
        have hrem_lt : a.2.2.val * M + j.val < M * L := by
          have hle : (a.2.2.val + 1) * M ≤ L * M := Nat.mul_le_mul_right M a.2.2.isLt
          nlinarith only [hle, j.isLt, Nat.mul_comm L M]
        have hdiv1 : (i.val * (M * L) + a.2.2.val * M + j.val) / (M * L) = i.val := by
          rw [add_assoc, Nat.mul_comm i.val, Nat.mul_add_div hMLpos, Nat.div_eq_of_lt hrem_lt,
            add_zero]
        have hmod1 : (i.val * (M * L) + a.2.2.val * M + j.val) % (M * L) =
            a.2.2.val * M + j.val := by
          rw [add_assoc, Nat.mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
        have hdiv2 : (a.2.2.val * M + j.val) / M = a.2.2.val := by
          rw [Nat.mul_comm a.2.2.val, Nat.mul_add_div hMpos, Nat.div_eq_of_lt j.isLt, add_zero]
        have hmod2 : (a.2.2.val * M + j.val) % M = j.val := by
          rw [Nat.mul_comm a.2.2.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have htot_lt : i.val * (M * L) + a.2.2.val * M + j.val < n * (M * L) := by
          have hle : (i.val + 1) * (M * L) ≤ n * (M * L) := Nat.mul_le_mul_right (M * L) i.isLt
          nlinarith only [hle, hrem_lt]
        have hv : π ⟨(i.val * (M * L) + a.2.2.val * M + j.val) / (M * L),
            (Nat.div_lt_iff_lt_mul hMLpos).mpr htot_lt⟩ = a.1 := by
          have : (⟨(i.val * (M * L) + a.2.2.val * M + j.val) / (M * L),
              (Nat.div_lt_iff_lt_mul hMLpos).mpr htot_lt⟩ : Fin n) = i := Fin.ext hdiv1
          rw [this]; exact π.apply_symm_apply a.1
        have hcol_val : (i.val * (M * L) + a.2.2.val * M + j.val) % (M * L) / M = a.2.2.val := by
          rw [hmod1, hdiv2]
        have hrow_val : (i.val * (M * L) + a.2.2.val * M + j.val) % (M * L) % M = j.val := by
          rw [hmod1, hmod2]
        refine Prod.ext hv (Prod.ext ?_ (Fin.ext hcol_val))
        change (if (i.val * (M * L) + a.2.2.val * M + j.val) % (M * L) / M = S then
            rowPerm (π ⟨(i.val * (M * L) + a.2.2.val * M + j.val) / (M * L),
              (Nat.div_lt_iff_lt_mul hMLpos).mpr htot_lt⟩)
              ⟨(i.val * (M * L) + a.2.2.val * M + j.val) % (M * L) % M, Nat.mod_lt _ hMpos⟩
          else ⟨(i.val * (M * L) + a.2.2.val * M + j.val) % (M * L) % M, Nat.mod_lt _ hMpos⟩) =
          a.2.1
        rw [hv, hcol_val]
        have hj_eq : (⟨(i.val * (M * L) + a.2.2.val * M + j.val) % (M * L) % M,
            Nat.mod_lt _ hMpos⟩ : Fin M) = j := Fin.ext hrow_val
        rw [hj_eq]
        dsimp only [j]
        split_ifs <;> simp }

private noncomputable def wallLayoutEquiv {C : ℕ} (hC : 0 < C) (G : Cslib.Complexity.Graph)
    (π : Fin G.distinctVertices.length ≃ Fin G.distinctVertices.length) :
    Fin (Fintype.card (WallVert G.distinctVertices.length
      (wallHeight C (canonicalEdges G).length) (wallCols C (canonicalEdges G).length))) ≃
      WallVert G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
        (wallCols C (canonicalEdges G).length) :=
  (finCongr (card_wallVert G.distinctVertices.length
    (wallHeight C (canonicalEdges G).length) (wallCols C (canonicalEdges G).length))).trans
    (wallLayout0 hC G π)

private theorem wallLayoutEquiv_symm_val {C : ℕ} (hC : 0 < C) (G : Cslib.Complexity.Graph)
    (π : Fin G.distinctVertices.length ≃ Fin G.distinctVertices.length)
    (a : WallVert G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
      (wallCols C (canonicalEdges G).length)) :
    ((wallLayoutEquiv hC G π).symm a).val =
      (π.symm a.1).val *
        (wallHeight C (canonicalEdges G).length * wallCols C (canonicalEdges G).length) +
      a.2.2.val * wallHeight C (canonicalEdges G).length +
      (if a.2.2.val = midCol C (canonicalEdges G).length then
        (wallRowPerm hC G π a.1).symm a.2.1 else a.2.1).val := by
  simp [wallLayoutEquiv, wallLayout0, finCongr_symm, finCongr_apply]

private theorem mem_layoutPrefix_wallLayoutEquiv_iff {C : ℕ} (hC : 0 < C)
    (G : Cslib.Complexity.Graph)
    (π : Fin G.distinctVertices.length ≃ Fin G.distinctVertices.length)
    {k : ℕ} (a : WallVert G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
      (wallCols C (canonicalEdges G).length)) :
    a ∈ layoutPrefix (wallLayoutEquiv hC G π) k ↔
      (π.symm a.1).val <
        k / (wallHeight C (canonicalEdges G).length * wallCols C (canonicalEdges G).length) ∨
      ((π.symm a.1).val =
        k / (wallHeight C (canonicalEdges G).length * wallCols C (canonicalEdges G).length) ∧
        (a.2.2.val <
          (k % (wallHeight C (canonicalEdges G).length * wallCols C (canonicalEdges G).length)) /
            wallHeight C (canonicalEdges G).length ∨
          (a.2.2.val =
            (k % (wallHeight C (canonicalEdges G).length * wallCols C (canonicalEdges G).length)) /
              wallHeight C (canonicalEdges G).length ∧
            (if a.2.2.val = midCol C (canonicalEdges G).length then
              (wallRowPerm hC G π a.1).symm a.2.1 else a.2.1).val <
              (k % (wallHeight C (canonicalEdges G).length *
                wallCols C (canonicalEdges G).length)) %
                wallHeight C (canonicalEdges G).length))) := by
  let m := (canonicalEdges G).length
  let M := wallHeight C m
  let L := wallCols C m
  let S := midCol C m
  have hMpos : 0 < M := wallHeight_pos C m
  have hLpos : 0 < L := wallCols_pos C m
  have hMLpos : 0 < M * L := Nat.mul_pos hMpos hLpos
  set i0 := k / (M * L)
  set c0 := (k % (M * L)) / M
  set r0 := (k % (M * L)) % M
  set j_a := (if a.2.2.val = S then (wallRowPerm hC G π a.1).symm a.2.1 else a.2.1).val
  rw [mem_layoutPrefix, wallLayoutEquiv_symm_val]
  have hkeq : k = i0 * (M * L) + c0 * M + r0 := by
    have h1 : c0 * M + r0 = k % (M * L) := by
      rw [Nat.mul_comm c0 M]; exact Nat.div_add_mod (k % (M * L)) M
    have h2 : i0 * (M * L) + k % (M * L) = k := by
      rw [Nat.mul_comm i0 (M * L)]; exact Nat.div_add_mod k (M * L)
    omega
  have hj_lt : j_a < M := by dsimp only [j_a]; split_ifs <;> exact Fin.isLt _
  have hr0_lt : r0 < M := Nat.mod_lt _ hMpos
  have hc0_lt : c0 < L := by
    have hrem : k % (M * L) < L * M := by rw [Nat.mul_comm L M]; exact Nat.mod_lt _ hMLpos
    exact (Nat.div_lt_iff_lt_mul hMpos).mpr hrem
  have hrem_a : a.2.2.val * M + j_a < M * L := by
    have hle : (a.2.2.val + 1) * M ≤ L * M := Nat.mul_le_mul_right M a.2.2.isLt
    nlinarith only [hle, hj_lt, Nat.mul_comm L M]
  have hrem_k : c0 * M + r0 < M * L := by
    have hle : (c0 + 1) * M ≤ L * M := Nat.mul_le_mul_right M hc0_lt
    nlinarith only [hle, hr0_lt, Nat.mul_comm L M]
  rw [hkeq]
  change (π.symm a.1).val * (M * L) + a.2.2.val * M + j_a < i0 * (M * L) + c0 * M + r0 ↔ _
  constructor
  · intro h
    by_cases h1 : (π.symm a.1).val < i0
    · exact Or.inl h1
    · have h1eq : (π.symm a.1).val = i0 := by
        by_contra hne
        have hgt : i0 + 1 ≤ (π.symm a.1).val := by omega
        have hle := Nat.mul_le_mul_right (M * L) hgt
        nlinarith only [hle, hrem_k, h]
      right
      refine ⟨h1eq, ?_⟩
      rw [h1eq] at h
      have hrem_lt : a.2.2.val * M + j_a < c0 * M + r0 := by omega
      by_cases h2 : a.2.2.val < c0
      · exact Or.inl h2
      · have h2eq : a.2.2.val = c0 := by
          by_contra hne
          have hgt : c0 + 1 ≤ a.2.2.val := by omega
          have hle := Nat.mul_le_mul_right M hgt
          nlinarith only [hle, hr0_lt, hrem_lt]
        exact Or.inr ⟨h2eq, by rw [h2eq] at hrem_lt; omega⟩
  · rintro (h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩)
    · have hle : ((π.symm a.1).val + 1) * (M * L) ≤ i0 * (M * L) :=
        Nat.mul_le_mul_right (M * L) h1
      have hstep : (π.symm a.1).val * (M * L) + M * L = ((π.symm a.1).val + 1) * (M * L) := by
        ring
      omega
    · rw [h1]
      have hle : (a.2.2.val + 1) * M ≤ c0 * M := Nat.mul_le_mul_right M h2
      have hstep : a.2.2.val * M + M = (a.2.2.val + 1) * M := by ring
      omega
    · rw [h1]
      have hmul : a.2.2.val * M = c0 * M := congrArg (· * M) h2
      omega

private theorem mem_wallLayout_prefix_iff {C : ℕ} (hC : 0 < C) (G : Cslib.Complexity.Graph)
    (π : Fin G.distinctVertices.length ≃ Fin G.distinctVertices.length)
    {k i0 c0 r0 : ℕ}
    (hi0 : i0 = k / (wallHeight C (canonicalEdges G).length * wallCols C (canonicalEdges G).length))
    (hc0 : c0 = (k % (wallHeight C (canonicalEdges G).length *
      wallCols C (canonicalEdges G).length)) / wallHeight C (canonicalEdges G).length)
    (hr0 : r0 = (k % (wallHeight C (canonicalEdges G).length *
      wallCols C (canonicalEdges G).length)) % wallHeight C (canonicalEdges G).length)
    (x : WallVert G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
      (wallCols C (canonicalEdges G).length)) :
    x ∈ layoutPrefix (wallLayoutEquiv hC G π) k ↔
      (π.symm x.1).val < i0 ∨
      ((π.symm x.1).val = i0 ∧
        (x.2.2.val < c0 ∨
          (x.2.2.val = c0 ∧
            (if x.2.2.val = midCol C (canonicalEdges G).length then
              (wallRowPerm hC G π x.1).symm x.2.1 else x.2.1).val < r0))) := by
  subst hi0 hc0 hr0
  exact mem_layoutPrefix_wallLayoutEquiv_iff hC G π x

private theorem wallLayoutEquiv_ext_cross {C : ℕ} (hC : 0 < C) (G : Cslib.Complexity.Graph)
    (π0 : Fin (Fintype.card (Fin G.distinctVertices.length)) ≃ Fin G.distinctVertices.length)
    {k : ℕ} (hk : k < G.distinctVertices.length *
      (wallHeight C (canonicalEdges G).length * wallCols C (canonicalEdges G).length)) :
    let n := G.distinctVertices.length
    let es := canonicalEdges G
    let m := es.length
    let M := wallHeight C m
    let L := wallCols C m
    let S := midCol C m
    let π : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans π0
    let hMLpos : 0 < M * L := Nat.mul_pos (wallHeight_pos C m) (wallCols_pos C m)
    let i0 := k / (M * L)
    let c0 := (k % (M * L)) / M
    let r0 := (k % (M * L)) % M
    let v0 : Fin n := π ⟨i0, (Nat.div_lt_iff_lt_mul hMLpos).mpr hk⟩
    let U_idx := if c0 < S ∨ (c0 = S ∧ r0 ≤ (wallLeftRows C G π v0).card) then i0 else i0 + 1
    let U := layoutPrefix π0 U_idx
    U_idx ≤ n ∧
    ∀ a b : WallVert n M L,
      a ∈ layoutPrefix (wallLayoutEquiv hC G π) k →
      b ∈ (layoutPrefix (wallLayoutEquiv hC G π) k)ᶜ →
      a.2.2.val = S → b.2.2.val = S → a.2.1 = b.2.1 →
      ∀ (eIdx : Fin m) (t : Fin C),
        a.2.1.val = 2 * (C * eIdx.val + t.val) →
        ((a.1.val = (es[eIdx.val]).1 ∧ b.1.val = (es[eIdx.val]).2) ∨
         (a.1.val = (es[eIdx.val]).2 ∧ b.1.val = (es[eIdx.val]).1)) →
        eIdx ∈ crossingEdgeIdx G U ∧ a.1 ∈ U := by
  classical
  intro n es m M L S π hMLpos i0 c0 r0 v0 U_idx U
  have hi0_lt : i0 < n := (Nat.div_lt_iff_lt_mul hMLpos).mpr hk
  have hpref_eq : ∀ i : ℕ,
      (Finset.univ.filter fun u : Fin n => (π.symm u).val < i) = layoutPrefix π0 i := by
    intro i; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_layoutPrefix, π,
      Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
  refine ⟨by dsimp only [U_idx]; split_ifs <;> omega, ?_⟩
  intro a b haP hbPc haS hbS hr_eq eIdx t hrow hends
  have hbP : b ∉ layoutPrefix (wallLayoutEquiv hC G π) k := Finset.mem_compl.mp hbPc
  have hmem_iff := mem_wallLayout_prefix_iff hC G π (k := k) (i0 := i0) (c0 := c0) (r0 := r0)
    rfl rfl rfl
  rw [hmem_iff a] at haP
  rw [hmem_iff b] at hbP
  have ha_end : (edgeEnds G eIdx).1 = a.1 ∧ (edgeEnds G eIdx).2 = b.1 ∨
      (edgeEnds G eIdx).1 = b.1 ∧ (edgeEnds G eIdx).2 = a.1 := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
    · exact Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩
  have hv0_symm : (π.symm v0).val = i0 := by simp [v0]
  have hU_mem : ∀ z : Fin n, z ∈ U ↔ (π.symm z).val < U_idx := fun z => by
    dsimp only [U]; rw [← hpref_eq U_idx, Finset.mem_filter]; simp
  have hne_ab : a.1 ≠ b.1 := by
    have hlt := edgeEnds_lt G eIdx
    intro heq
    rcases ha_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (congrArg Fin.val (h1.trans (heq.trans h2.symm))) (Nat.ne_of_lt hlt)
    · exact absurd (congrArg Fin.val (h1.trans (heq.symm.trans h2.symm))) (Nat.ne_of_lt hlt)
  have hne_symm : (π.symm a.1).val ≠ (π.symm b.1).val := fun h =>
    hne_ab (π.symm.injective (Fin.ext h))
  by_cases hcond : c0 < S ∨ (c0 = S ∧ r0 ≤ (wallLeftRows C G π v0).card)
  · have hU_eq : U_idx = i0 := ite_eq_left hcond
    have ha_lt : (π.symm a.1).val < i0 := by
      rcases haP with hlt | ⟨heq, hlt_c | ⟨heq_c, hlt_r⟩⟩
      · exact hlt
      · rcases hcond with hc_lt | ⟨hc_eq, _⟩ <;> omega
      · rcases hcond with hc_lt | ⟨hc_eq, hr_le⟩
        · omega
        · exfalso
          have hav0 : a.1 = v0 := π.symm.injective (Fin.ext (heq.trans hv0_symm.symm))
          have hperm_lt : ((wallRowPerm hC G π v0).symm a.2.1).val <
              (wallLeftRows C G π v0).card := by
            rw [ite_eq_left haS, hav0] at hlt_r; omega
          have hleft : a.2.1 ∈ wallLeftRows C G π v0 :=
            (threeBlockPerm_mem_left (wallLeftRows C G π v0) (wallRightRows C G π v0)
              (wallLeftRows_disjoint_rightRows hC G π v0) a.2.1).mp hperm_lt
          obtain ⟨e2, t2, hr2, hc2⟩ := (Finset.mem_filter.mp hleft).2
          obtain ⟨rfl, rfl⟩ := extRow_inj hC (hrow.symm.trans hr2)
          have hblt : (π.symm b.1).val < i0 := by
            have hlt_e := edgeEnds_lt G eIdx
            rcases ha_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · rw [h2, hv0_symm] at h4; exact h4
            · exact absurd (h1.trans (hav0.trans h3.symm)) (Fin.ne_of_lt hlt_e)
            · exact absurd (h3.trans (hav0.symm.trans h2.symm)) (Fin.ne_of_lt hlt_e)
            · rw [h1, hv0_symm] at h4; exact h4
          exact hbP (Or.inl hblt)
    have hb_ge : i0 ≤ (π.symm b.1).val := by
      by_contra hlt; push Not at hlt; exact hbP (Or.inl hlt)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (hU_mem a.1).mpr (by omega)⟩
    rcases ha_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hU_mem _).mpr (by rw [h1, hU_eq]; exact ha_lt),
        fun hm => by have := (hU_mem _).mp hm; rw [h2, hU_eq] at this; omega⟩
    · exact Or.inr ⟨(hU_mem _).mpr (by rw [h2, hU_eq]; exact ha_lt),
        fun hm => by have := (hU_mem _).mp hm; rw [h1, hU_eq] at this; omega⟩
  · have hU_eq : U_idx = i0 + 1 := ite_eq_right hcond
    have ha_le : (π.symm a.1).val ≤ i0 := by
      rcases haP with hlt | ⟨heq, _⟩ <;> omega
    have hb_gt : i0 < (π.symm b.1).val := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hblt | hbeq
      · exact hbP (Or.inl hblt)
      · have halt : (π.symm a.1).val < i0 := by omega
        have hbv0 : b.1 = v0 := π.symm.injective (Fin.ext (hbeq.trans hv0_symm.symm))
        by_cases hcgt : S < c0
        · exact hbP (Or.inr ⟨hbeq, Or.inl (by omega)⟩)
        · have hc_eq : c0 = S := by push Not at hcond; omega
          have hr_gt : (wallLeftRows C G π v0).card < r0 := by push Not at hcond; omega
          have hb_left : b.2.1 ∈ wallLeftRows C G π v0 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, eIdx, t, hr_eq ▸ hrow, ?_⟩
            rcases ha_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨h2.trans hbv0, by rw [h1, hv0_symm]; exact halt⟩
            · exact Or.inl ⟨h1.trans hbv0, by rw [h2, hv0_symm]; exact halt⟩
          have hlt_perm : ((wallRowPerm hC G π v0).symm b.2.1).val <
              (wallLeftRows C G π v0).card :=
            (threeBlockPerm_mem_left (wallLeftRows C G π v0) (wallRightRows C G π v0)
              (wallLeftRows_disjoint_rightRows hC G π v0) b.2.1).mpr hb_left
          exact hbP (Or.inr ⟨hbeq, Or.inr ⟨by omega, by rw [ite_eq_left hbS, hbv0]; omega⟩⟩)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (hU_mem a.1).mpr (by omega)⟩
    rcases ha_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hU_mem _).mpr (by rw [h1, hU_eq]; omega),
        fun hm => by have := (hU_mem _).mp hm; rw [h2, hU_eq] at this; omega⟩
    · exact Or.inr ⟨(hU_mem _).mpr (by rw [h2, hU_eq]; omega),
        fun hm => by have := (hU_mem _).mp hm; rw [h1, hU_eq] at this; omega⟩

private theorem wallSimpleGraph_cutwidth_le (C : ℕ) (hC : 0 < C) (G : Cslib.Complexity.Graph)
    {w : ℕ}
    (π0 : Fin (Fintype.card (Fin G.distinctVertices.length)) ≃ Fin G.distinctVertices.length)
    (hπ0 : cutwidthOfOrder (idxGraph G) π0 ≤ w) :
    let n := G.distinctVertices.length
    let es := canonicalEdges G
    let hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n := fun e he =>
      let h := (canonicalEdges_mem_iff G e).mp he; ⟨h.1, h.2.1⟩
    cutwidth (wallSimpleGraph C n es hes) ≤ wallHeight C es.length + C * w + 1 := by
  classical
  intro n es hes
  let W := wallSimpleGraph C n es hes
  let m := es.length
  let M := wallHeight C m
  let Q := wingSlabs C m
  let L := wallCols C m
  let S := midCol C m
  have hMpos : 0 < M := wallHeight_pos C m
  have hLpos : 0 < L := wallCols_pos C m
  have hMLpos : 0 < M * L := Nat.mul_pos hMpos hLpos
  let π : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans π0
  have hπ_cut : ∀ i ≤ n, cutSize (idxGraph G) (layoutPrefix π0 i) ≤ w := fun i hi =>
    (cutSize_layoutPrefix_le_cutwidthOfOrder (idxGraph G) π0 (by simpa using hi)).trans hπ0
  let wallLayout := wallLayoutEquiv hC G π
  have hcardW : Fintype.card (WallVert n M L) = n * (M * L) := card_wallVert n M L
  rw [cutwidth_le_iff]
  refine ⟨wallLayout, (cutwidthOfOrder_le_iff W wallLayout).mpr fun k hk => ?_⟩
  rw [hcardW] at hk
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · rw [← hcardW, layoutPrefix_card wallLayout, cutSize_univ]; omega
  · set P := layoutPrefix wallLayout k
    set i0 := k / (M * L)
    set c0 := (k % (M * L)) / M
    set r0 := (k % (M * L)) % M
    set v0 : Fin n := π ⟨i0, (Nat.div_lt_iff_lt_mul hMLpos).mpr hk_lt⟩
    have hv0_symm : (π.symm v0).val = i0 := by simp [v0]
    let U_idx := if c0 < S ∨ (c0 = S ∧ r0 ≤ (wallLeftRows C G π v0).card) then i0 else i0 + 1
    let U := layoutPrefix π0 U_idx
    have hhext := wallLayoutEquiv_ext_cross hC G π0 hk_lt
    have hmem_iff := mem_wallLayout_prefix_iff hC G π (k := k) (i0 := i0) (c0 := c0) (r0 := r0)
      rfl rfl rfl
    let E_all := W.interedges P Pᶜ
    let E_h := E_all.filter fun p => p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2.1
    let E_v := E_all.filter fun p => p.1.1 = p.2.1 ∧ p.1.2.2 = p.2.2.2
    let E_e := E_all.filter fun p => p.1.1 ≠ p.2.1
    have hsub_E : E_all ⊆ E_h ∪ E_v ∪ E_e := by
      intro p hp
      simp only [E_h, E_v, E_e, Finset.mem_union, Finset.mem_filter]
      have hadj := (W.mem_interedges_iff.mp hp).2.2
      rcases hadj with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, _, eIdx, _, _, he⟩
      · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
      · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
      · have hlt := hes (es[eIdx.val]) (List.getElem_mem eIdx.isLt)
        refine Or.inr ⟨hp, fun h1 => ?_⟩
        rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact absurd (congrArg Fin.val h1) (by omega)
    have hEh_le : E_h.card ≤ M := by
      have hinj := Finset.card_le_card_of_injOn (s := E_h) (t := (Finset.univ : Finset (Fin M)))
        (fun p => p.1.2.1) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
      · simpa using hinj
      · intro p hp q hq hreq
        simp only [Finset.mem_coe, E_h, E_all, Finset.mem_filter,
          SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hp hq
        have hclass : ∀ x : WallVert n M L × WallVert n M L,
            x.1 ∈ P → x.2 ∉ P → W.Adj x.1 x.2 → x.1.1 = x.2.1 → x.1.2.1 = x.2.2.1 →
            x.1.1 = v0 ∧
            ((x.1.2.2.val = c0 ∧ x.2.2.2.val = c0 + 1 ∧ (v0, x.1.2.1, x.1.2.2) ∈ P) ∨
             (x.1.2.2.val + 1 = c0 ∧ x.2.2.2.val = c0 ∧ (v0, x.1.2.1, x.2.2.2) ∉ P)) := by
          intro x hx1 hx2 hxadj hx1eq hxreq
          have hcol : x.1.2.2.val + 1 = x.2.2.2.val ∨ x.2.2.2.val + 1 = x.1.2.2.val := by
            rcases hxadj with ⟨_, _, h⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, eIdx, _, _, he⟩
            · exact h
            · omega
            · omega
            · have hlt := hes (es[eIdx.val]) (List.getElem_mem eIdx.isLt)
              rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
                exact absurd (congrArg Fin.val hx1eq) (by omega)
          have hx1m := (hmem_iff x.1).mp hx1
          have hx2m : ¬ _ := fun h => hx2 ((hmem_iff x.2).mpr h)
          have hv : (π.symm x.1.1).val = i0 := by
            rcases hx1m with hlt | ⟨heq, _⟩
            · exact absurd (Or.inl (hx1eq ▸ hlt)) hx2m
            · exact heq
          have hv0' : x.1.1 = v0 := π.symm.injective (Fin.ext (hv.trans hv0_symm.symm))
          refine ⟨hv0', ?_⟩
          rcases hx1m with hlt | ⟨_, hclt | ⟨hceq, _⟩⟩
          · omega
          · have h2ge : c0 ≤ x.2.2.2.val := by
              by_contra hlt2; push Not at hlt2
              exact hx2m (Or.inr ⟨hx1eq ▸ hv, Or.inl hlt2⟩)
            right
            have hstep : x.1.2.2.val + 1 = c0 ∧ x.2.2.2.val = c0 := by omega
            refine ⟨hstep.1, hstep.2, ?_⟩
            have : (v0, x.1.2.1, x.2.2.2) = x.2 :=
              Prod.ext (hv0'.symm.trans hx1eq) (Prod.ext hxreq rfl)
            rwa [this]
          · have h2ge : c0 ≤ x.2.2.2.val := by
              by_contra hlt2; push Not at hlt2
              exact hx2m (Or.inr ⟨hx1eq ▸ hv, Or.inl hlt2⟩)
            left
            have hstep : x.2.2.2.val = c0 + 1 := by omega
            refine ⟨hceq, hstep, ?_⟩
            have : (v0, x.1.2.1, x.1.2.2) = x.1 := Prod.ext hv0'.symm rfl
            rwa [this]
        obtain ⟨hpv, hpc⟩ := hclass p hp.1.1 hp.1.2.1 hp.1.2.2 hp.2.1 hp.2.2
        obtain ⟨hqv, hqc⟩ := hclass q hq.1.1 hq.1.2.1 hq.1.2.2 hq.2.1 hq.2.2
        rcases hpc with ⟨hp1c, hp2c, hpm⟩ | ⟨hp1c, hp2c, hpm⟩ <;>
        rcases hqc with ⟨hq1c, hq2c, hqm⟩ | ⟨hq1c, hq2c, hqm⟩
        · exact Prod.ext
            (Prod.ext (hpv.trans hqv.symm) (Prod.ext hreq (Fin.ext (hp1c.trans hq1c.symm))))
            (Prod.ext (hp.2.1.symm.trans (hpv.trans (hqv.symm.trans hq.2.1)))
              (Prod.ext (hp.2.2.symm.trans (hreq.trans hq.2.2)) (Fin.ext (hp2c.trans hq2c.symm))))
        · exfalso
          have heq_v : (v0, p.1.2.1, p.1.2.2) = (v0, q.1.2.1, q.2.2.2) :=
            Prod.ext rfl (Prod.ext hreq (Fin.ext (hp1c.trans hq2c.symm)))
          exact hqm (heq_v ▸ hpm)
        · exfalso
          have heq_v : (v0, q.1.2.1, q.1.2.2) = (v0, p.1.2.1, p.2.2.2) :=
            Prod.ext rfl (Prod.ext hreq.symm (Fin.ext (hq1c.trans hp2c.symm)))
          exact hpm (heq_v ▸ hqm)
        · exact Prod.ext
            (Prod.ext (hpv.trans hqv.symm) (Prod.ext hreq (Fin.ext (by omega))))
            (Prod.ext (hp.2.1.symm.trans (hpv.trans (hqv.symm.trans hq.2.1)))
              (Prod.ext (hp.2.2.symm.trans (hreq.trans hq.2.2)) (Fin.ext (hp2c.trans hq2c.symm))))
    have hEv_le : E_v.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun p hp q hq => ?_
      have hv_uniq : ∀ x ∈ E_v,
          x.1.1 = v0 ∧ x.2.1 = v0 ∧ x.1.2.2.val = c0 ∧ x.2.2.2.val = c0 ∧
          x.1.2.1.val + 1 = r0 ∧ x.2.2.1.val = r0 := by
        intro x hx
        simp only [E_v, E_all, Finset.mem_filter, SimpleGraph.mem_interedges_iff,
          Finset.mem_compl] at hx
        obtain ⟨⟨hx1, hx2, hxadj⟩, hx1eq, hxceq⟩ := hx
        have hvert : (x.1.2.1.val + 1 = x.2.2.1.val ∧ hasVertEdge Q x.1.2.1.val x.1.2.2.val) ∨
            (x.2.2.1.val + 1 = x.1.2.1.val ∧ hasVertEdge Q x.2.2.1.val x.1.2.2.val) := by
          rcases hxadj with ⟨_, _, h | h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, eIdx, _, _, he⟩
          · omega
          · omega
          · exact h
          · have hlt := hes (es[eIdx.val]) (List.getElem_mem eIdx.isLt)
            rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
              exact absurd (congrArg Fin.val hx1eq) (by omega)
        have hneS : x.1.2.2.val ≠ S := fun hS => by
          rcases hvert with ⟨_, hv⟩ | ⟨_, hv⟩ <;> exact not_hasVertEdge_midCol C m _ (hS ▸ hv)
        have hx1m := (hmem_iff x.1).mp hx1
        have hx2m : ¬ _ := fun h => hx2 ((hmem_iff x.2).mpr h)
        have hv : (π.symm x.1.1).val = i0 := by
          rcases hx1m with hlt | ⟨heq, _⟩
          · exact absurd (Or.inl (hx1eq ▸ hlt)) hx2m
          · exact heq
        have hv0' : x.1.1 = v0 := π.symm.injective (Fin.ext (hv.trans hv0_symm.symm))
        have hceq' : x.1.2.2.val = c0 := by
          rcases hx1m with hlt | ⟨_, hclt | ⟨hceq1, _⟩⟩
          · omega
          · exact absurd (Or.inr ⟨hx1eq ▸ hv,
            Or.inl (by rw [← congrArg Fin.val hxceq]; exact hclt)⟩) hx2m
          · exact hceq1
        have hr1_lt : x.1.2.1.val < r0 := by
          rcases hx1m with hlt | ⟨_, hclt | ⟨_, hr1⟩⟩
          · omega
          · omega
          · rwa [ite_eq_right hneS] at hr1
        have hr2_ge : r0 ≤ x.2.2.1.val := by
          by_contra hlt2; push Not at hlt2
          have h2neS : x.2.2.2.val ≠ S := by rw [← congrArg Fin.val hxceq]; exact hneS
          exact hx2m (Or.inr ⟨hx1eq ▸ hv, Or.inr ⟨by rw [← congrArg Fin.val hxceq]; exact hceq',
            by rw [ite_eq_right h2neS]; exact hlt2⟩⟩)
        refine ⟨hv0', hx1eq.symm.trans hv0', hceq', (congrArg Fin.val hxceq).symm.trans hceq',
          ?_, ?_⟩
        · rcases hvert with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        · rcases hvert with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hv_uniq p hp
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hv_uniq q hq
      exact Prod.ext
        (Prod.ext (p1.trans q1.symm)
          (Prod.ext (Fin.ext (Nat.succ.inj (p5.trans q5.symm))) (Fin.ext (p3.trans q3.symm))))
        (Prod.ext (p2.trans q2.symm) (Prod.ext (Fin.ext (p6.trans q6.symm))
          (Fin.ext (p4.trans q4.symm))))
    have hEe_le : E_e.card ≤ C * w := by
      by_cases hm0 : m = 0
      · have hempty : E_e = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
          simp only [E_e, E_all, Finset.mem_filter, SimpleGraph.mem_interedges_iff] at hp
          rcases hp.1.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, eIdx, _⟩
          · exact hp.2 h1
          · exact hp.2 h1
          · exact absurd eIdx.isLt (by omega)
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        have hpair_le :
            E_e.card ≤ (crossingEdgeIdx G U ×ˢ (Finset.univ : Finset (Fin C))).card := by
          refine Finset.card_le_card_of_injOn
            (fun p =>
              (⟨((p.1.2.1.val / 2) / C) % m, Nat.mod_lt _ hmpos⟩,
               ⟨(p.1.2.1.val / 2) % C, Nat.mod_lt _ hC⟩))
            ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, E_e, E_all, Finset.mem_filter,
              SimpleGraph.mem_interedges_iff] at hp
            rcases hp.1.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨haS, hbS, hreq, eIdx, t, hrow, hends⟩
            · exact absurd h1 hp.2
            · exact absurd h1 hp.2
            · have hdiv : p.1.2.1.val / 2 = C * eIdx.val + t.val := by omega
              have he_eq : (⟨((p.1.2.1.val / 2) / C) % m, Nat.mod_lt _ hmpos⟩ : Fin m) = eIdx :=
                Fin.ext (by
                  dsimp only
                  rw [hdiv, Nat.mul_add_div hC, Nat.div_eq_of_lt t.isLt, add_zero,
                    Nat.mod_eq_of_lt eIdx.isLt])
              rw [Finset.mem_coe, Finset.mem_product]
              dsimp only
              rw [he_eq]
              exact ⟨(hhext.2 p.1 p.2 hp.1.1 hp.1.2.1 haS hbS hreq eIdx t hrow hends).1,
                Finset.mem_univ _⟩
          · intro p hp q hq heq
            simp only [Finset.mem_coe, E_e, E_all, Finset.mem_filter,
              SimpleGraph.mem_interedges_iff] at hp hq
            rcases hp.1.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hp1S, hp2S, hpr, ep, tp, hprow, hpe⟩
            · exact absurd h1 hp.2
            · exact absurd h1 hp.2
            rcases hq.1.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hq1S, hq2S, hqr, eq_, tq, hqrow, hqe⟩
            · exact absurd h1 hq.2
            · exact absurd h1 hq.2
            have hpdiv : p.1.2.1.val / 2 = C * ep.val + tp.val := by omega
            have hqdiv : q.1.2.1.val / 2 = C * eq_.val + tq.val := by omega
            have hep_eq : ep = eq_ := Fin.ext (by
              have h1 := congrArg (fun x => x.1.val) heq
              dsimp only at h1
              rw [hpdiv, hqdiv, Nat.mul_add_div hC, Nat.mul_add_div hC,
                Nat.div_eq_of_lt tp.isLt, Nat.div_eq_of_lt tq.isLt, add_zero, add_zero,
                Nat.mod_eq_of_lt ep.isLt, Nat.mod_eq_of_lt eq_.isLt] at h1
              exact h1)
            have htp_eq : tp = tq := Fin.ext (by
              have h2 := congrArg (fun x => x.2.val) heq
              dsimp only at h2
              rw [hpdiv, hqdiv, Nat.mul_add_mod, Nat.mul_add_mod,
                Nat.mod_eq_of_lt tp.isLt, Nat.mod_eq_of_lt tq.isLt] at h2
              exact h2)
            subst hep_eq; subst htp_eq
            have hrow_eq : p.1.2.1 = q.1.2.1 := Fin.ext (hprow.trans hqrow.symm)
            have hcol1 : p.1.2.2 = q.1.2.2 := Fin.ext (hp1S.trans hq1S.symm)
            have hcol2 : p.2.2.2 = q.2.2.2 := Fin.ext (hp2S.trans hq2S.symm)
            rcases hpe with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;> rcases hqe with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
            · exact Prod.ext
                (Prod.ext (Fin.ext (hp1.trans hq1.symm)) (Prod.ext hrow_eq hcol1))
                (Prod.ext (Fin.ext (hp2.trans hq2.symm))
                  (Prod.ext (hpr.symm.trans (hrow_eq.trans hqr)) hcol2))
            · exfalso
              have hp1q2 : p.1 = q.2 :=
                Prod.ext (Fin.ext (hp1.trans hq2.symm))
                  (Prod.ext (hrow_eq.trans hqr) (Fin.ext (hp1S.trans hq2S.symm)))
              exact Finset.mem_compl.mp hq.1.2.1 (hp1q2 ▸ hp.1.1)
            · exfalso
              have hp1q2 : p.1 = q.2 :=
                Prod.ext (Fin.ext (hp1.trans hq2.symm))
                  (Prod.ext (hrow_eq.trans hqr) (Fin.ext (hp1S.trans hq2S.symm)))
              exact Finset.mem_compl.mp hq.1.2.1 (hp1q2 ▸ hp.1.1)
            · exact Prod.ext
                (Prod.ext (Fin.ext (hp1.trans hq1.symm)) (Prod.ext hrow_eq hcol1))
                (Prod.ext (Fin.ext (hp2.trans hq2.symm))
                  (Prod.ext (hpr.symm.trans (hrow_eq.trans hqr)) hcol2))
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
          card_crossingEdgeIdx_eq_cutSize] at hpair_le
        have hcutU : cutSize (idxGraph G) U ≤ w := hπ_cut U_idx hhext.1
        calc E_e.card ≤ cutSize (idxGraph G) U * C := hpair_le
          _ = C * cutSize (idxGraph G) U := Nat.mul_comm _ _
          _ ≤ C * w := Nat.mul_le_mul_left C hcutU
    rw [cutSize_eq_card_interedges]
    change E_all.card ≤ M + C * w + 1
    calc E_all.card ≤ (E_h ∪ E_v ∪ E_e).card := Finset.card_le_card hsub_E
      _ ≤ (E_h ∪ E_v).card + E_e.card := Finset.card_union_le _ _
      _ ≤ E_h.card + E_v.card + E_e.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ M + 1 + C * w := Nat.add_le_add (Nat.add_le_add hEh_le hEv_le) hEe_le
      _ = M + C * w + 1 := Nat.add_right_comm M 1 (C * w)

private theorem wallSimpleGraph_linearRankWidth_le (G : Cslib.Complexity.Graph) {w : ℕ}
    (π0 : Fin (Fintype.card (Fin G.distinctVertices.length)) ≃ Fin G.distinctVertices.length)
    (hπ0 : cutwidthOfOrder (idxGraph G) π0 ≤ w) (F : Type*) [Field F] :
    let n := G.distinctVertices.length
    let es := canonicalEdges G
    let hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n := fun e he =>
      let h := (canonicalEdges_mem_iff G e).mp he; ⟨h.1, h.2.1⟩
    linearRankWidth F (wallSimpleGraph 1 n es hes) ≤ wallHeight 1 es.length + w := by
  classical
  intro n es hes
  have hC : 0 < 1 := Nat.one_pos
  let W := wallSimpleGraph 1 n es hes
  let m := es.length
  let M := wallHeight 1 m
  let L := wallCols 1 m
  let S := midCol 1 m
  have hMpos : 0 < M := wallHeight_pos 1 m
  have hLpos : 0 < L := wallCols_pos 1 m
  have hMLpos : 0 < M * L := Nat.mul_pos hMpos hLpos
  let π : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans π0
  have hπ_cut : ∀ i ≤ n, cutSize (idxGraph G) (layoutPrefix π0 i) ≤ w := fun i hi =>
    (cutSize_layoutPrefix_le_cutwidthOfOrder (idxGraph G) π0 (by simpa using hi)).trans hπ0
  let wallLayout := wallLayoutEquiv hC G π
  have hcardW : Fintype.card (WallVert n M L) = n * (M * L) := card_wallVert n M L
  rw [linearRankWidth_le_iff]
  refine ⟨wallLayout, (linearRankWidthOfOrder_le_iff F W wallLayout).mpr fun k hk => ?_⟩
  rw [hcardW] at hk
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · rw [← hcardW, layoutPrefix_card wallLayout]
    simp [SimpleGraph.cutRankOver_univ]
  · set P := layoutPrefix wallLayout k
    set i0 := k / (M * L)
    set c0 := (k % (M * L)) / M
    set r0 := (k % (M * L)) % M
    have hc0_lt : c0 < L := by
      have hrem : k % (M * L) < L * M := by rw [Nat.mul_comm L M]; exact Nat.mod_lt _ hMLpos
      exact (Nat.div_lt_iff_lt_mul hMpos).mpr hrem
    set v0 : Fin n := π ⟨i0, (Nat.div_lt_iff_lt_mul hMLpos).mpr hk_lt⟩
    have hv0_symm : (π.symm v0).val = i0 := by simp [v0]
    let U_idx := if c0 < S ∨ (c0 = S ∧ r0 ≤ (wallLeftRows 1 G π v0).card) then i0 else i0 + 1
    let U := layoutPrefix π0 U_idx
    have hhext := wallLayoutEquiv_ext_cross hC G π0 hk_lt
    have hS_lt : S < L := midCol_lt_wallCols 1 m
    let R_wall : Finset (WallVert n M L) :=
      Finset.univ.image fun r : Fin M =>
        if (v0, r, ⟨c0, hc0_lt⟩) ∈ P then (v0, r, ⟨c0, hc0_lt⟩)
        else (v0, r, ⟨c0 - 1, by omega⟩)
    let R_ext : Finset (WallVert n M L) :=
      (crossingEdgeIdx G U).image fun eIdx =>
        (if (edgeEnds G eIdx).1 ∈ U then (edgeEnds G eIdx).1 else (edgeEnds G eIdx).2,
         ⟨2 * eIdx.val, by
           have he : eIdx.val < m := eIdx.isLt
           have hM : M = 3 * 1 * m + 4 := wallHeight_eq 1 m
           omega⟩,
         ⟨S, hS_lt⟩)
    have hRwall_le : R_wall.card ≤ M := by
      calc R_wall.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
        _ = M := Fintype.card_fin M
    have hRext_le : R_ext.card ≤ w := by
      calc R_ext.card ≤ (crossingEdgeIdx G U).card := Finset.card_image_le
        _ = cutSize (idxGraph G) U := card_crossingEdgeIdx_eq_cutSize G U
        _ ≤ w := hπ_cut U_idx hhext.1
    have hsum_le : R_wall.card + R_ext.card ≤ M + w := Nat.add_le_add hRwall_le hRext_le
    refine (cutRankOver_le_card_active_rows F W P (R_wall ∪ R_ext) ?_).trans
      ((Finset.card_union_le R_wall R_ext).trans hsum_le)
    intro a haP ⟨b, hbPc, hadj⟩
    have hbP : b ∉ P := Finset.mem_compl.mp hbPc
    have hmem_iff := mem_wallLayout_prefix_iff hC G π (k := k) (i0 := i0) (c0 := c0) (r0 := r0)
      rfl rfl rfl
    have ha_m := (hmem_iff a).mp haP
    have hb_m : ¬ _ := fun h => hbP ((hmem_iff b).mpr h)
    rw [Finset.mem_union]
    rcases hadj with ⟨h1, h2, hcol⟩ | ⟨h1, h2, hvert⟩ | ⟨haS, hbS, hreq, eIdx, t, hrow, hends⟩
    · left
      have hv : (π.symm a.1).val = i0 := by
        rcases ha_m with hlt | ⟨heq, _⟩
        · exact absurd (Or.inl (h1 ▸ hlt)) hb_m
        · exact heq
      have hav0 : a.1 = v0 := π.symm.injective (Fin.ext (hv.trans hv0_symm.symm))
      refine Finset.mem_image.mpr ⟨a.2.1, Finset.mem_univ _, ?_⟩
      rcases ha_m with hlt | ⟨_, hclt | ⟨hceq, _⟩⟩
      · omega
      · have hbge : c0 ≤ b.2.2.val := by
          by_contra hlt2; push Not at hlt2; exact hb_m (Or.inr ⟨h1 ▸ hv, Or.inl hlt2⟩)
        have hstep : a.2.2.val + 1 = c0 ∧ b.2.2.val = c0 := by rcases hcol with h | h <;> omega
        have hnotP : (v0, a.2.1, ⟨c0, hc0_lt⟩) ∉ P := by
          have : (v0, a.2.1, ⟨c0, hc0_lt⟩) = b :=
            Prod.ext (hav0.symm.trans h1) (Prod.ext h2 (Fin.ext hstep.2.symm))
          rwa [this]
        rw [ite_eq_right hnotP]
        exact Prod.ext hav0.symm (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
      · have hinP : (v0, a.2.1, ⟨c0, hc0_lt⟩) ∈ P := by
          have : (v0, a.2.1, ⟨c0, hc0_lt⟩) = a :=
            Prod.ext hav0.symm (Prod.ext rfl (Fin.ext hceq.symm))
          rwa [this]
        rw [ite_eq_left hinP]
        exact Prod.ext hav0.symm (Prod.ext rfl (Fin.ext hceq.symm))
    · left
      have hv : (π.symm a.1).val = i0 := by
        rcases ha_m with hlt | ⟨heq, _⟩
        · exact absurd (Or.inl (h1 ▸ hlt)) hb_m
        · exact heq
      have hav0 : a.1 = v0 := π.symm.injective (Fin.ext (hv.trans hv0_symm.symm))
      have hceq : a.2.2.val = c0 := by
        rcases ha_m with hlt | ⟨_, hclt | ⟨hceq1, _⟩⟩
        · omega
        · exact absurd (Or.inr ⟨h1 ▸ hv, Or.inl (by rw [← congrArg Fin.val h2]; exact hclt)⟩) hb_m
        · exact hceq1
      refine Finset.mem_image.mpr ⟨a.2.1, Finset.mem_univ _, ?_⟩
      have hinP : (v0, a.2.1, ⟨c0, hc0_lt⟩) ∈ P := by
        have : (v0, a.2.1, ⟨c0, hc0_lt⟩) = a :=
          Prod.ext hav0.symm (Prod.ext rfl (Fin.ext hceq.symm))
        rwa [this]
      rw [ite_eq_left hinP]
      exact Prod.ext hav0.symm (Prod.ext rfl (Fin.ext hceq.symm))
    · right
      have hres := hhext.2 a b haP hbPc haS hbS hreq eIdx t hrow hends
      have haU : a.1 ∈ U := hres.2
      have hcross := (Finset.mem_filter.mp hres.1).2
      have ht0 : t.val = 0 := by have := t.isLt; omega
      have hrow' : a.2.1.val = 2 * eIdx.val := by rw [hrow, ht0]; omega
      have ha_sel :
          (if (edgeEnds G eIdx).1 ∈ U then (edgeEnds G eIdx).1 else (edgeEnds G eIdx).2) =
          a.1 := by
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have he1 : (edgeEnds G eIdx).1 = a.1 := Fin.ext h1.symm
          rw [he1, ite_eq_left haU]
        · have he2 : (edgeEnds G eIdx).2 = a.1 := Fin.ext h1.symm
          have he1not : (edgeEnds G eIdx).1 ∉ U := by
            rcases hcross with ⟨_, h2not⟩ | ⟨_, h1not⟩
            · exact absurd (he2 ▸ haU) h2not
            · exact h1not
          rw [ite_eq_right he1not, he2]
      refine Finset.mem_image.mpr ⟨eIdx, hres.1, ?_⟩
      exact Prod.ext ha_sel (Prod.ext (Fin.ext hrow'.symm) (Fin.ext haS.symm))

/-- Completeness for both `cutwidth` (general `C ≥ 1`) and `linearRankWidth F` (`C = 1`). -/
theorem wallSimpleGraph_completeness (C : ℕ) (hC : 0 < C) (G : Cslib.Complexity.Graph)
    {w : ℕ} (hw : cutwidth (idxGraph G) ≤ w) :
    let n := G.distinctVertices.length
    let es := canonicalEdges G
    let hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n := fun e he =>
      let h := (canonicalEdges_mem_iff G e).mp he; ⟨h.1, h.2.1⟩
    let W := wallSimpleGraph C n es hes
    let M := wallHeight C es.length
    cutwidth W ≤ M + C * w + 1 ∧
      (C = 1 → ∀ (F : Type*) [Field F], linearRankWidth F W ≤ M + w) := by
  obtain ⟨π0, hπ0⟩ := (cutwidth_le_iff (idxGraph G)).mp hw
  refine ⟨wallSimpleGraph_cutwidth_le C hC G π0 hπ0, ?_⟩
  rintro rfl F _
  exact wallSimpleGraph_linearRankWidth_le G π0 hπ0 F

end Completeness


end WallReduction

end Papers.arxiv_2509_13238
