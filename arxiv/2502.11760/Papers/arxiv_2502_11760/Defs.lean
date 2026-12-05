module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S, "An
   edge labeling of graphs from Rados partition regularity condition", arXiv:2502.11760,
   https://arxiv.org/abs/2502.11760v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Core Definitions for AR-Labelings of Graphs

Formalizes the foundational definitions of AR-vertices, AR-labelings, AR-graphs, and the
AR-index of a finite simple graph from Section 1.1 and Section 7 of Manattu and Lakshmanan S
(`arXiv:2502.11760`), together with basic structural equivalences and monotonicity properties.

## Main declarations

- `Papers.arxiv_2502_11760.DistinctSubsetSums`: Predicate asserting that all $2^{|A|}$ subsets of
  a finite set `A : Finset ℕ` have pairwise distinct sums.
- `Papers.arxiv_2502_11760.IsARVertex`: Predicate asserting that a vertex `v` in a locally finite
  simple graph `G` has distinct edge-weight subset sums under `f : G.EdgeLabeling ℕ`.
- `Papers.arxiv_2502_11760.IsARLabeling`: Predicate asserting that `f : G.EdgeLabeling ℕ` is
  injective and every vertex of `G` is an AR-vertex under `f`.
- `Papers.arxiv_2502_11760.IsARLabelingWithBound`: Predicate asserting that `f` is an AR-labeling
  with all edge labels in `{1, ..., k}`.
- `Papers.arxiv_2502_11760.IsARGraph`: Predicate asserting that a finite simple graph admits an
  AR-labeling into `{1, ..., #G.edgeFinset}`.
- `Papers.arxiv_2502_11760.arIndex`: The AR-index `ARI(G)`, the least `k` for which `G` admits an
  AR-labeling into `{1, ..., k}`.

## Source correspondence

- `An_Edge_Labeling_arxiv.tex:76-78`: Definition 1.1 (`IsARVertex`, `DistinctSubsetSums`).
- `An_Edge_Labeling_arxiv.tex:79-81`: Definition 1.2 (`IsARLabeling`).
- `An_Edge_Labeling_arxiv.tex:83-85`: Definition 1.3 (`IsARGraph`).
- `An_Edge_Labeling_arxiv.tex:494-496`: Definition 7.1 (`arIndex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11760

open Finset SimpleGraph

/-- A finite set `A : Finset ℕ` has distinct subset sums if the sum map `S ↦ ∑ x ∈ S, x` is
injective on `A.powerset`. -/
def DistinctSubsetSums (A : Finset ℕ) : Prop :=
  Set.InjOn (fun S : Finset ℕ ↦ ∑ x ∈ S, x) (A.powerset : Set (Finset ℕ))

lemma distinctSubsetSums_def (A : Finset ℕ) :
    DistinctSubsetSums A ↔
      Set.InjOn (fun S : Finset ℕ ↦ ∑ x ∈ S, x) (A.powerset : Set (Finset ℕ)) :=
  Iff.rfl

/-- `DistinctSubsetSums A` is equivalent to pairwise distinctness of all $2^{|A|}$ subset sums
indexed by subsets `S ⊆ A`. -/
lemma distinctSubsetSums_iff {A : Finset ℕ} :
    DistinctSubsetSums A ↔ ∀ S ⊆ A, ∀ T ⊆ A, (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T := by
  simp [distinctSubsetSums_def, Set.InjOn]

@[simp]
lemma distinctSubsetSums_empty : DistinctSubsetSums ∅ := by
  rw [distinctSubsetSums_iff]
  intro S hS T hT _
  rw [subset_empty.mp hS, subset_empty.mp hT]

/-- Every element of a set with distinct subset sums is strictly positive (since `∅` and `{a}`
have distinct sums). -/
lemma pos_of_mem_distinctSubsetSums {A : Finset ℕ} (hA : DistinctSubsetSums A) {a : ℕ}
    (ha : a ∈ A) : 0 < a := by
  by_contra h0
  simp only [not_lt, Nat.le_zero] at h0
  subst h0
  have hsub := distinctSubsetSums_iff.mp hA ∅ (empty_subset _) {0}
    (singleton_subset_iff.mpr ha) (by simp)
  exact singleton_ne_empty 0 hsub.symm

/-- Subsets of a set with distinct subset sums also have distinct subset sums. -/
lemma DistinctSubsetSums.subset {A B : Finset ℕ} (hB : DistinctSubsetSums B) (hAB : A ⊆ B) :
    DistinctSubsetSums A := by
  rw [distinctSubsetSums_iff] at hB ⊢
  intro S hS T hT hsum
  exact hB S (hS.trans hAB) T (hT.trans hAB) hsum

/-- A vertex `v` in a simple graph `G` is an AR-vertex under `f : G.EdgeLabeling ℕ` if every
finite subset of edges incident on `v` has a distinct sum of edge labels. -/
def IsARVertex {V : Type*} (G : SimpleGraph V) (f : G.EdgeLabeling ℕ) (v : V) : Prop :=
  ∀ S : Finset {e : Sym2 V // e ∈ G.incidenceSet v},
    ∀ T : Finset {e : Sym2 V // e ∈ G.incidenceSet v},
      (∑ e ∈ S, f ⟨e.1, G.incidenceSet_subset v e.2⟩) =
        (∑ e ∈ T, f ⟨e.1, G.incidenceSet_subset v e.2⟩) → S = T

lemma isARVertex_def {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ} {v : V} :
    IsARVertex G f v ↔
      ∀ S : Finset {e : Sym2 V // e ∈ G.incidenceSet v},
        ∀ T : Finset {e : Sym2 V // e ∈ G.incidenceSet v},
          (∑ e ∈ S, f ⟨e.1, G.incidenceSet_subset v e.2⟩) =
            (∑ e ∈ T, f ⟨e.1, G.incidenceSet_subset v e.2⟩) → S = T :=
  Iff.rfl

/-- An edge labeling `f : G.EdgeLabeling ℕ` is an AR-labeling of `G` if `f` is injective and every
vertex of `G` is an AR-vertex under `f`. -/
def IsARLabeling {V : Type*} (G : SimpleGraph V) (f : G.EdgeLabeling ℕ) : Prop :=
  Function.Injective f ∧ ∀ v : V, IsARVertex G f v

lemma isARLabeling_def {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ} :
    IsARLabeling G f ↔ Function.Injective f ∧ ∀ v : V, IsARVertex G f v :=
  Iff.rfl

/-- Under an injective edge labeling `f`, a vertex `v` is an AR-vertex iff the finset of edge
labels incident on `v` has `DistinctSubsetSums`. -/
theorem isARVertex_iff_distinctSubsetSums {V : Type*} {G : SimpleGraph V}
    {f : G.EdgeLabeling ℕ} (hinj : Function.Injective f) {v : V} [Fintype (G.incidenceSet v)] :
    IsARVertex G f v ↔
      DistinctSubsetSums ((univ : Finset {e : Sym2 V // e ∈ G.incidenceSet v}).image
        fun e ↦ f ⟨e.1, G.incidenceSet_subset v e.2⟩) := by
  classical
  let g : {e : Sym2 V // e ∈ G.incidenceSet v} → ℕ :=
    fun e ↦ f ⟨e.1, G.incidenceSet_subset v e.2⟩
  have hginj : Function.Injective g := by
    intro a b hab
    exact Subtype.ext (Subtype.mk.inj (hinj hab))
  rw [isARVertex_def, distinctSubsetSums_iff]
  constructor
  · intro hv A hA B hB hsum
    let SA := (univ : Finset {e : Sym2 V // e ∈ G.incidenceSet v}).filter fun e ↦ g e ∈ A
    let SB := (univ : Finset {e : Sym2 V // e ∈ G.incidenceSet v}).filter fun e ↦ g e ∈ B
    have hA_eq : A = SA.image g := by
      ext x
      simp only [SA, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · obtain ⟨e, _, rfl⟩ := mem_image.mp (hA hx)
        exact ⟨e, hx, rfl⟩
      · rintro ⟨e, hx, rfl⟩
        exact hx
    have hB_eq : B = SB.image g := by
      ext x
      simp only [SB, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · obtain ⟨e, _, rfl⟩ := mem_image.mp (hB hx)
        exact ⟨e, hx, rfl⟩
      · rintro ⟨e, hx, rfl⟩
        exact hx
    have hsumA : (∑ x ∈ A, x) = ∑ e ∈ SA, g e := by
      rw [hA_eq, sum_image (fun _ _ _ _ h ↦ hginj h)]
    have hsumB : (∑ x ∈ B, x) = ∑ e ∈ SB, g e := by
      rw [hB_eq, sum_image (fun _ _ _ _ h ↦ hginj h)]
    have hSASB : SA = SB := hv SA SB (hsumA.symm.trans (hsum.trans hsumB))
    rw [hA_eq, hB_eq, hSASB]
  · intro hA S T hsum
    have hsubS : S.image g ⊆ univ.image g := image_subset_image (subset_univ S)
    have hsubT : T.image g ⊆ univ.image g := image_subset_image (subset_univ T)
    have hsumS : (∑ x ∈ S.image g, x) = ∑ e ∈ S, g e := sum_image (fun _ _ _ _ h ↦ hginj h)
    have hsumT : (∑ x ∈ T.image g, x) = ∑ e ∈ T, g e := sum_image (fun _ _ _ _ h ↦ hginj h)
    have himg : S.image g = T.image g :=
      hA (S.image g) hsubS (T.image g) hsubT (hsumS.trans (hsum.trans hsumT.symm))
    exact Finset.image_injective hginj himg

/-- Equivalent formulation of `IsARVertex` via neighbors `G.neighborSet v`: under an injective
edge labeling `f`, `v` is an AR-vertex iff the set of labels on edges `{s(v, w) | w ∈ N(v)}` has
`DistinctSubsetSums`. -/
theorem isARVertex_iff_neighborLabels {V : Type*} {G : SimpleGraph V}
    {f : G.EdgeLabeling ℕ} (hinj : Function.Injective f) {v : V} [Fintype (G.neighborSet v)] :
    IsARVertex G f v ↔
      DistinctSubsetSums ((univ : Finset (G.neighborSet v)).image
        fun w ↦ f ⟨s(v, w.1), w.2⟩) := by
  classical
  rw [isARVertex_iff_distinctSubsetSums hinj]
  suffices h : ((univ : Finset {e : Sym2 V // e ∈ G.incidenceSet v}).image
      fun e ↦ f ⟨e.1, G.incidenceSet_subset v e.2⟩) =
      ((univ : Finset (G.neighborSet v)).image fun w ↦ f ⟨s(v, w.1), w.2⟩) by
    rw [h]
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.inductionOn with
    | hf a b =>
      rcases G.mk'_mem_incidenceSet_iff.mp he with ⟨hab, rfl | rfl⟩
      · exact ⟨⟨b, hab⟩, rfl⟩
      · refine ⟨⟨a, hab.symm⟩, ?_⟩
        exact congrArg f (Subtype.ext Sym2.eq_swap)
  · rintro ⟨⟨w, hw⟩, rfl⟩
    exact ⟨⟨s(v, w), (G.mem_incidenceSet v w).mpr hw⟩, rfl⟩

/-- Every edge label under an AR-labeling is strictly positive (`1 ≤ f e`). -/
lemma pos_of_isARLabeling {V : Type*} {G : SimpleGraph V}
    {f : G.EdgeLabeling ℕ} (hf : IsARLabeling G f) (e : G.edgeSet) : 0 < f e := by
  by_contra h0
  simp only [not_lt, Nat.le_zero] at h0
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf u v =>
    have hinc : s(u, v) ∈ G.incidenceSet u := (G.mem_incidenceSet u v).mpr he
    have hneq := hf.2 u ∅ {⟨s(u, v), hinc⟩} (by simp [h0])
    exact singleton_ne_empty _ hneq.symm

/-- An AR-labeling `f : G.EdgeLabeling ℕ` with bound `k` is an AR-labeling whose values all lie in
`{1, ..., k}`. -/
def IsARLabelingWithBound {V : Type*} (G : SimpleGraph V)
    (f : G.EdgeLabeling ℕ) (k : ℕ) : Prop :=
  IsARLabeling G f ∧ ∀ e : G.edgeSet, 1 ≤ f e ∧ f e ≤ k

lemma isARLabelingWithBound_def {V : Type*} {G : SimpleGraph V}
    {f : G.EdgeLabeling ℕ} {k : ℕ} :
    IsARLabelingWithBound G f k ↔ IsARLabeling G f ∧ ∀ e : G.edgeSet, 1 ≤ f e ∧ f e ≤ k :=
  Iff.rfl

/-- Since every AR-labeling takes strictly positive values, `IsARLabelingWithBound G f k` holds iff
`IsARLabeling G f` and `∀ e, f e ≤ k`. -/
lemma isARLabelingWithBound_iff_le {V : Type*} {G : SimpleGraph V}
    {f : G.EdgeLabeling ℕ} {k : ℕ} :
    IsARLabelingWithBound G f k ↔ IsARLabeling G f ∧ ∀ e : G.edgeSet, f e ≤ k := by
  rw [isARLabelingWithBound_def]
  exact ⟨fun ⟨hf, hb⟩ ↦ ⟨hf, fun e ↦ (hb e).2⟩,
    fun ⟨hf, hb⟩ ↦ ⟨hf, fun e ↦ ⟨pos_of_isARLabeling hf e, hb e⟩⟩⟩

/-- A finite simple graph `G` is an AR-graph if it admits an AR-labeling `f : E(G) → {1, ..., m}`,
where `m = #G.edgeFinset` is the number of edges of `G`. -/
def IsARGraph {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] : Prop :=
  ∃ f : G.EdgeLabeling ℕ, IsARLabelingWithBound G f #G.edgeFinset

lemma isARGraph_def {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] :
    IsARGraph G ↔ ∃ f : G.EdgeLabeling ℕ, IsARLabelingWithBound G f #G.edgeFinset :=
  Iff.rfl

/-- Transport of `IsARGraph` along a graph isomorphism `G ≃g H`. -/
theorem IsARGraph.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet]
    (φ : G ≃g H) (hG : IsARGraph G) : IsARGraph H := by
  classical
  obtain ⟨f, hf_ar, hf_bnd⟩ := hG
  let eEdge : H.edgeSet ≃ G.edgeSet :=
    { toFun := fun e ↦ ⟨Sym2.map φ.symm e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.inductionOn with
        | hf u v => exact φ.symm.map_rel_iff.mpr he⟩
      invFun := fun e ↦ ⟨Sym2.map φ e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.inductionOn with
        | hf u v => exact φ.map_rel_iff.mpr he⟩
      left_inv := fun e ↦ by
        rcases e with ⟨e, he⟩
        ext
        induction e using Sym2.inductionOn
        simp
      right_inv := fun e ↦ by
        rcases e with ⟨e, he⟩
        ext
        induction e using Sym2.inductionOn
        simp }
  have hcard : #H.edgeFinset = #G.edgeFinset := by
    simp only [edgeFinset, Set.toFinset_card]
    exact Fintype.card_congr eEdge
  let fH : H.EdgeLabeling ℕ := f ∘ eEdge
  have hfH_inj : Function.Injective fH := hf_ar.1.comp eEdge.injective
  refine ⟨fH, ⟨hfH_inj, fun w S T hsum ↦ ?_⟩, ?_⟩
  · let eInc : {e : Sym2 W // e ∈ H.incidenceSet w} ≃
        {e : Sym2 V // e ∈ G.incidenceSet (φ.symm w)} :=
      { toFun := fun e ↦ ⟨Sym2.map φ.symm e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.inductionOn with
          | hf a b =>
            rcases H.mk'_mem_incidenceSet_iff.mp he with ⟨hab, rfl | rfl⟩
            · exact G.mk'_mem_incidenceSet_iff.mpr ⟨φ.symm.map_rel_iff.mpr hab, Or.inl rfl⟩
            · exact G.mk'_mem_incidenceSet_iff.mpr ⟨φ.symm.map_rel_iff.mpr hab, Or.inr rfl⟩⟩
        invFun := fun e ↦ ⟨Sym2.map φ e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.inductionOn with
          | hf a b =>
            rcases G.mk'_mem_incidenceSet_iff.mp he with ⟨hab, rfl | rfl⟩
            · exact H.mk'_mem_incidenceSet_iff.mpr
                ⟨by simpa using φ.map_rel_iff.mpr hab, Or.inl (by simp)⟩
            · exact H.mk'_mem_incidenceSet_iff.mpr
                ⟨by simpa using φ.map_rel_iff.mpr hab, Or.inr (by simp)⟩⟩
        left_inv := fun e ↦ by
          rcases e with ⟨e, he⟩
          ext
          induction e using Sym2.inductionOn
          simp
        right_inv := fun e ↦ by
          rcases e with ⟨e, he⟩
          ext
          induction e using Sym2.inductionOn
          simp }
    have hsum' : (∑ e ∈ S.map eInc.toEmbedding,
        f ⟨e.1, G.incidenceSet_subset (φ.symm w) e.2⟩) =
        ∑ e ∈ T.map eInc.toEmbedding,
          f ⟨e.1, G.incidenceSet_subset (φ.symm w) e.2⟩ := by
      rw [sum_map, sum_map]
      exact hsum
    have heq := hf_ar.2 (φ.symm w) (S.map eInc.toEmbedding) (T.map eInc.toEmbedding) hsum'
    exact Finset.map_injective eInc.toEmbedding heq
  · intro e
    rw [hcard]
    exact hf_bnd (eEdge e)

/-- The AR-index `ARI(G)` of a finite simple graph `G`: the minimum `k : ℕ` such that there exists
an AR-labeling `f : E(G) → {1, ..., k}`. -/
noncomputable def arIndex {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f : G.EdgeLabeling ℕ, IsARLabelingWithBound G f k}

lemma arIndex_eq_sInf {V : Type*} (G : SimpleGraph V) :
    arIndex G = sInf {k : ℕ | ∃ f : G.EdgeLabeling ℕ, IsARLabelingWithBound G f k} := by
  rfl

/-- Lower bound `m(G) ≤ ARI(G)` whenever the set of valid bounds is nonempty. -/
theorem card_edgeFinset_le_arIndex {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (hne : {k : ℕ | ∃ f : G.EdgeLabeling ℕ, IsARLabelingWithBound G f k}.Nonempty) :
    #G.edgeFinset ≤ arIndex G := by
  rw [arIndex_eq_sInf]
  refine le_csInf hne fun k ⟨f, hf_ar, hf_bnd⟩ ↦ ?_
  classical
  have hsub : (univ : Finset G.edgeSet).image f ⊆ Icc 1 k := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr (hf_bnd e)
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ hf_ar.1, card_univ, Nat.card_Icc, add_tsub_cancel_right] at hcard
  simpa [edgeFinset] using hcard

end Papers.arxiv_2502_11760
