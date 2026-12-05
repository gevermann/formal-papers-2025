module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny,
"Testing H-freeness on sparse graphs, the case of bounded expansion", arXiv:2511.10230 (v1),
https://arxiv.org/abs/2511.10230. Original paper copyright (c) 2025 Samuel Humeau, Mamadou
Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_10230.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# $H$-Freeness, Non-Isolated Reductions, $\varepsilon$-Farness, and Edge-Disjoint Copies

This module formalizes the preliminary graph-copy bridges, non-isolated vertex reductions,
$\varepsilon$-farness characterizations, finite-family reduction, and edge-disjoint copy packing
from Sections 2.1, 2.3, 2.4, and Section 3.1 of Humeau, Kanté, Mock, Picavet, and Vigny,
*"Testing $H$-freeness on sparse graphs, the case of bounded expansion"* (`arXiv:2511.10230v1`).

## Main declarations

* `free_mono`, `free_of_card_lt`, `copyOfEmbedding`, `copyNonEdgeFinset`,
  `mk_mem_copyNonEdgeFinset_iff`, `card_copyNonEdgeFinset`, `copyToDeleteEdgesEmbedding`,
  `copyToInduceIso`: `SimpleGraph.Free` monotonicity and induced-subgraph copy bridges.
* `edgeFinset_nonempty_nonIsolatedSubgraph`, `maxDegree_nonIsolatedSubgraph_eq`,
  `nonempty_copy_iff_nonIsolatedSubgraph`, `free_iff_nonIsolatedSubgraph_free`,
  `IsEpsFarSubgraphFree.nonIsolatedSubgraph`: non-isolated induced subgraph reductions.
* `isEpsFar_free_iff_isEpsFarSubgraphFree`, `IsEpsFarSubgraphFree.nonempty_copy`,
  `IsEpsFarSubgraphFree.card_le`, `IsEpsFar.card_le_of_nonneg`,
  `IsEpsFarSubgraphFree.lt_card_edgeFinset_of_free_bot`, `IsEpsFarSubgraphFree.lt_card_edgeFinset`,
  `IsFamilySubgraphFree.mono`, `isEpsFar_isFamilySubgraphFree_iff_isEpsFarFamilySubgraphFree`,
  `exists_isEpsFarSubgraphFree_div_card_of_isEpsFarFamilySubgraphFree`: $\varepsilon$-farness
  characterizations and finite-family reduction.
* `exists_edgeDisjoint_copy_of_card_mul_le`, `exists_insert_edgeDisjoint_copy_of_card_lt`,
  `exists_edgeDisjoint_copies_of_isEpsFarSubgraphFree`, `two_le_card_of_edgeFinset_nonempty`:
  greedy extraction of pairwise edge-disjoint copies in $\varepsilon$-far graphs.

## Source correspondence

* Section 2.1 (`2-prelim.tex:22-23`) ↔ `free_mono`, `copyOfEmbedding`, `copyNonEdgeFinset`,
  `card_copyNonEdgeFinset`, `copyToDeleteEdgesEmbedding`, `copyToInduceIso`.
* Section 2.3 (`2-prelim.tex:69`) ↔ `isEpsFar_free_iff_isEpsFarSubgraphFree`,
  `IsEpsFarSubgraphFree.nonempty_copy`, `IsEpsFarSubgraphFree.card_le`,
  `IsEpsFar.card_le_of_nonneg`, `IsEpsFarSubgraphFree.lt_card_edgeFinset`.
* Proposition 2.4 (`2-prelim.tex:93-106`) ↔ `IsFamilySubgraphFree.mono`,
  `isEpsFar_isFamilySubgraphFree_iff_isEpsFarFamilySubgraphFree`,
  `exists_isEpsFarSubgraphFree_div_card_of_isEpsFarFamilySubgraphFree`.
* Section 2.4 (`2-prelim.tex:153, 158`) ↔ `free_of_card_lt`,
  `edgeFinset_nonempty_nonIsolatedSubgraph`, `maxDegree_nonIsolatedSubgraph_eq`,
  `nonempty_copy_iff_nonIsolatedSubgraph`, `free_iff_nonIsolatedSubgraph_free`,
  `IsEpsFarSubgraphFree.nonIsolatedSubgraph`.
* Lemma 3.1 (`\label{lem:e-far-edge-disjoint}`, `3-graph-version.tex:32-50`) ↔
  `exists_edgeDisjoint_copy_of_card_mul_le`, `exists_insert_edgeDisjoint_copy_of_card_lt`,
  `exists_edgeDisjoint_copies_of_isEpsFarSubgraphFree`, `two_le_card_of_edgeFinset_nonempty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_10230

open SimpleGraph
open scoped Finset

variable {W V : Type*}

/-! ### 1. `SimpleGraph.Free` and `SimpleGraph.Copy` Bridges (`2-prelim.tex:22-23, 153, 158`) -/

section FreeAndCopy

variable {H : SimpleGraph W} {G : SimpleGraph V}

/-- Subgraph freeness is downward monotone with respect to the subgraph order `G' ≤ G`. -/
theorem free_mono {G' G : SimpleGraph V} (hle : G' ≤ G) (h : H.Free G) : H.Free G' :=
  fun ⟨hcopy⟩ ↦ h ⟨copyOfLE hle hcopy⟩

/-- If `|V(G)| < |V(H)|`, then `G` is automatically `H`-free. -/
theorem free_of_card_lt [Fintype W] [Fintype V]
    (hcard : Fintype.card V < Fintype.card W) : H.Free G :=
  fun ⟨h⟩ ↦ not_le_of_gt hcard (Fintype.card_le_of_injective h h.injective)

/-- Every induced graph embedding `f : H ↪g G` defines a subgraph copy of `H` in `G`. -/
def copyOfEmbedding (f : H ↪g G) : SimpleGraph.Copy H G :=
  f.toCopy

theorem copyOfEmbedding_def (f : H ↪g G) : copyOfEmbedding f = f.toCopy := by
  unfold copyOfEmbedding; rfl

@[simp]
theorem copyOfEmbedding_apply (f : H ↪g G) (u : W) : copyOfEmbedding f u = f u := by
  unfold copyOfEmbedding; rfl

/-- The finset of non-edges of `H` mapped into `Sym2 V` by a copy `h`. Deleting these pairs from
`G` turns `h` into an induced copy of `H`. -/
def copyNonEdgeFinset [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (h : SimpleGraph.Copy H G) : Finset (Sym2 V) :=
  ((⊤ : SimpleGraph W).edgeFinset \ H.edgeFinset).map (copyEdgeEmbedding h)

theorem copyNonEdgeFinset_def [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (h : SimpleGraph.Copy H G) :
    copyNonEdgeFinset h =
      ((⊤ : SimpleGraph W).edgeFinset \ H.edgeFinset).map (copyEdgeEmbedding h) := by
  unfold copyNonEdgeFinset; rfl

@[simp]
theorem mk_mem_copyNonEdgeFinset_iff [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (h : SimpleGraph.Copy H G) {a b : W} :
    s(h a, h b) ∈ copyNonEdgeFinset h ↔ a ≠ b ∧ ¬ H.Adj a b := by
  rw [copyNonEdgeFinset, ← copyEdgeEmbedding_mk, Finset.mem_map' (copyEdgeEmbedding h),
    Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, mem_edgeSet,
    mem_edgeSet, top_adj]

/-- The number of non-edges of `H` inside `h(V(H))` equals `(|V(H)|).choose 2 - |E(H)|`. -/
theorem card_copyNonEdgeFinset [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (h : SimpleGraph.Copy H G) :
    (copyNonEdgeFinset h).card = (Fintype.card W).choose 2 - H.edgeFinset.card := by
  rw [copyNonEdgeFinset, Finset.card_map,
    Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono le_top),
    card_edgeFinset_top_eq_card_choose_two]

/-- Deleting `copyNonEdgeFinset h` from `G` turns a copy `h` into an induced graph embedding of
`H`. -/
def copyToDeleteEdgesEmbedding [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (h : SimpleGraph.Copy H G) :
    H ↪g G.deleteEdges (copyNonEdgeFinset h : Set (Sym2 V)) where
  toEmbedding := h.toEmbedding
  map_rel_iff' := by
    intro a b
    change (G.deleteEdges (copyNonEdgeFinset h : Set (Sym2 V))).Adj (h a) (h b) ↔ H.Adj a b
    rw [deleteEdges_adj, Finset.mem_coe, mk_mem_copyNonEdgeFinset_iff]
    constructor
    · rintro ⟨hadjG, hnot⟩
      by_contra hnad
      exact hnot ⟨fun hab ↦ G.ne_of_adj hadjG (congrArg h hab), hnad⟩
    · intro hadj
      exact ⟨h.toHom.map_adj hadj, fun ⟨_, hnad⟩ ↦ hnad hadj⟩

@[simp]
theorem copyToDeleteEdgesEmbedding_apply [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (h : SimpleGraph.Copy H G) (u : W) :
    copyToDeleteEdgesEmbedding h u = h u := by
  unfold copyToDeleteEdgesEmbedding; rfl

/-- Deleting `copyNonEdgeFinset h` from `G` and inducing on `Set.range h` yields a graph
isomorphic to `H`. -/
noncomputable def copyToInduceIso [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (h : SimpleGraph.Copy H G) :
    H ≃g (G.deleteEdges (copyNonEdgeFinset h : Set (Sym2 V))).induce (Set.range h) where
  toEquiv := Equiv.ofInjective h h.injective
  map_rel_iff' := by
    intro a b
    change (G.deleteEdges (copyNonEdgeFinset h : Set (Sym2 V))).Adj (h a) (h b) ↔ H.Adj a b
    exact (copyToDeleteEdgesEmbedding h).map_rel_iff

@[simp]
theorem coe_copyToInduceIso_apply [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (h : SimpleGraph.Copy H G) (u : W) :
    (copyToInduceIso h u : V) = h u := by
  unfold copyToInduceIso; rfl

end FreeAndCopy

/-! ### 2. Non-Isolated Vertices Reduction (`2-prelim.tex:153, 158`) -/

section NonIsolatedReduction

/-- If `H` has at least one edge, then its non-isolated induced subgraph also has at least one
edge. -/
theorem edgeFinset_nonempty_nonIsolatedSubgraph [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (he : H.edgeFinset.Nonempty) :
    (nonIsolatedSubgraph H).edgeFinset.Nonempty := by
  rcases he with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, mem_edgeSet] at he
    refine ⟨s(⟨a, mem_nonIsolatedVerts_of_adj he⟩,
      ⟨b, mem_nonIsolatedVerts_of_adj he.symm⟩), ?_⟩
    rw [SimpleGraph.mem_edgeFinset, mem_edgeSet, nonIsolatedSubgraph_adj]
    exact he

/-- Restricting `H` to its non-isolated vertices preserves its maximum degree. -/
theorem maxDegree_nonIsolatedSubgraph_eq [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] :
    (nonIsolatedSubgraph H).maxDegree = H.maxDegree := by
  have hdeg : ∀ u : nonIsolatedVerts H, (nonIsolatedSubgraph H).degree u = H.degree u.1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (v : nonIsolatedVerts H) _ ↦ v.1) ?_ ?_ ?_
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset, nonIsolatedSubgraph_adj] at hv
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hv
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine ⟨⟨w, mem_nonIsolatedVerts_of_adj hw.symm⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, nonIsolatedSubgraph_adj]
      exact hw
  refine le_antisymm ?_ ?_
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro u
    rw [hdeg u]
    exact H.degree_le_maxDegree u.1
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro a
    by_cases ha : 0 < H.degree a
    · have ha' : a ∈ nonIsolatedVerts H := mem_nonIsolatedVerts.mpr ha
      rw [← hdeg ⟨a, ha'⟩]
      exact (nonIsolatedSubgraph H).degree_le_maxDegree ⟨a, ha'⟩
    · simp [Nat.eq_zero_of_not_pos ha]

/-- When `|V(H)| ≤ |V(G)|`, `G` contains a copy of `H` if and only if `G` contains a copy of the
non-isolated induced subgraph of `H`: isolated vertices of `H` map injectively to unused vertices
of `G`. -/
theorem nonempty_copy_iff_nonIsolatedSubgraph [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    (hcard : Fintype.card W ≤ Fintype.card V) :
    Nonempty (SimpleGraph.Copy H G) ↔ Nonempty (SimpleGraph.Copy (nonIsolatedSubgraph H) G) := by
  classical
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨⟨fun u ↦ h u.1,
        fun {_ _} hadj ↦ h.toHom.map_adj ((nonIsolatedSubgraph_adj _ _).mp hadj)⟩,
      h.injective.comp Subtype.val_injective⟩⟩
  · rintro ⟨h₀⟩
    let S : Finset V := copyVertexFinset h₀
    have hcardS : S.card = (nonIsolatedVerts H).card := by
      rw [card_copyVertexFinset, Fintype.card_coe]
    have hcompl : Fintype.card ((nonIsolatedVerts H)ᶜ : Finset W) ≤
        Fintype.card (Sᶜ : Finset V) := by
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl, hcardS]
      exact Nat.sub_le_sub_right hcard _
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcompl
    refine ⟨⟨⟨fun a ↦ if ha : a ∈ nonIsolatedVerts H then h₀ ⟨a, ha⟩
        else (g ⟨a, Finset.mem_compl.mpr ha⟩).1, ?_⟩, ?_⟩⟩
    · intro a b hadj
      have ha : a ∈ nonIsolatedVerts H := mem_nonIsolatedVerts_of_adj hadj
      have hb : b ∈ nonIsolatedVerts H := mem_nonIsolatedVerts_of_adj hadj.symm
      rw [dite_eq_left ha, dite_eq_left hb]
      exact h₀.toHom.map_adj ((nonIsolatedSubgraph_adj _ _).mpr hadj)
    · intro a b hab
      change (if ha : a ∈ nonIsolatedVerts H then h₀ ⟨a, ha⟩
          else (g ⟨a, Finset.mem_compl.mpr ha⟩).1) =
        (if hb : b ∈ nonIsolatedVerts H then h₀ ⟨b, hb⟩
          else (g ⟨b, Finset.mem_compl.mpr hb⟩).1) at hab
      by_cases ha : a ∈ nonIsolatedVerts H <;> by_cases hb : b ∈ nonIsolatedVerts H
      · rw [dite_eq_left ha, dite_eq_left hb] at hab
        exact congrArg Subtype.val (h₀.injective hab)
      · rw [dite_eq_left ha, dite_eq_right hb] at hab
        have hmem : (g ⟨b, Finset.mem_compl.mpr hb⟩).1 ∈ S :=
          hab ▸ apply_mem_copyVertexFinset h₀ ⟨a, ha⟩
        exact False.elim ((Finset.mem_compl.mp (g ⟨b, Finset.mem_compl.mpr hb⟩).2) hmem)
      · rw [dite_eq_right ha, dite_eq_left hb] at hab
        have hmem : (g ⟨a, Finset.mem_compl.mpr ha⟩).1 ∈ S :=
          hab.symm ▸ apply_mem_copyVertexFinset h₀ ⟨b, hb⟩
        exact False.elim ((Finset.mem_compl.mp (g ⟨a, Finset.mem_compl.mpr ha⟩).2) hmem)
      · rw [dite_eq_right ha, dite_eq_right hb] at hab
        exact congrArg Subtype.val (g.injective (Subtype.ext hab))

/-- When `|V(H)| ≤ |V(G)|`, `G` is `H`-free if and only if `G` is free of the non-isolated
induced subgraph of `H`. -/
theorem free_iff_nonIsolatedSubgraph_free [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    (hcard : Fintype.card W ≤ Fintype.card V) :
    H.Free G ↔ (nonIsolatedSubgraph H).Free G :=
  (nonempty_copy_iff_nonIsolatedSubgraph hcard).not

/-- When `|V(H)| ≤ |V(G)|`, if `G` is `ε`-far from being `H`-free, then `G` is `ε`-far from
being free of `nonIsolatedSubgraph H`. -/
theorem IsEpsFarSubgraphFree.nonIsolatedSubgraph [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {ε : ℝ} {G : SimpleGraph V}
    (hcard : Fintype.card W ≤ Fintype.card V) (hfar : IsEpsFarSubgraphFree H ε G) :
    IsEpsFarSubgraphFree (nonIsolatedSubgraph H) ε G := by
  rw [isEpsFarSubgraphFree_iff] at hfar ⊢
  intro F hF
  rw [← free_iff_nonIsolatedSubgraph_free hcard]
  exact hfar F hF

end NonIsolatedReduction

/-! ### 3. `IsEpsFar`, `IsEpsFarSubgraphFree`, and Proposition 2.4 (`2-prelim.tex:69, 93-106`) -/

section FarnessAndFamily

private lemma isEpsFar_iff_deleteEdges_of_anti [Fintype V] {P : SimpleGraph V → Prop}
    (hanti : ∀ ⦃G₁ G₂ : SimpleGraph V⦄, G₁ ≤ G₂ → P G₂ → P G₁)
    {ε : ℝ} {G : SimpleGraph V} :
    IsEpsFar P ε G ↔
      ∀ F : Finset (Sym2 V),
        (F.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
          ¬ P (G.deleteEdges (F : Set (Sym2 V))) := by
  classical
  rw [isEpsFar_iff_symmDiff_edgeFinset]
  constructor
  · intro hfar F hF hP
    have hlt : ε * (Fintype.card V : ℝ) <
        ((symmDiff G.edgeFinset (G.deleteEdges (F : Set (Sym2 V))).edgeFinset).card : ℝ) :=
      hfar (G.deleteEdges (F : Set (Sym2 V))) hP
    have hsub : symmDiff G.edgeFinset (G.deleteEdges (F : Set (Sym2 V))).edgeFinset ⊆ F := by
      intro e he
      rw [Finset.mem_symmDiff] at he
      rcases he with ⟨heG, heG'⟩ | ⟨heG', heG⟩
      · by_contra heF
        apply heG'
        rw [SimpleGraph.mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
          ← SimpleGraph.mem_edgeFinset]
        exact ⟨heG, heF⟩
      · exact False.elim (heG (edgeFinset_mono (deleteEdges_le _) heG'))
    have hle :
        ((symmDiff G.edgeFinset (G.deleteEdges (F : Set (Sym2 V))).edgeFinset).card : ℝ) ≤
          (F.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    linarith
  · intro hfar G' _ hP
    let F : Finset (Sym2 V) := G.edgeFinset \ G'.edgeFinset
    have hsub : G.deleteEdges (F : Set (Sym2 V)) ≤ G' := by
      intro u v hadj
      rw [deleteEdges_adj, Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
        mem_edgeSet, SimpleGraph.mem_edgeFinset, mem_edgeSet] at hadj
      by_contra hnot
      exact hadj.2 ⟨hadj.1, hnot⟩
    have hPdel : P (G.deleteEdges (F : Set (Sym2 V))) := hanti hsub hP
    have hgt : ε * (Fintype.card V : ℝ) < (F.card : ℝ) := by
      by_contra hle
      exact hfar F (not_lt.mp hle) hPdel
    have hFsub : F ⊆ symmDiff G.edgeFinset G'.edgeFinset :=
      fun _ he ↦ Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp he))
    have hFle : (F.card : ℝ) ≤ ((symmDiff G.edgeFinset G'.edgeFinset).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hFsub)
    linarith

/-- Because `H`-freeness is closed under edge deletion, `ε`-farness from `H.Free` under
symmetric edge difference is equivalent to `IsEpsFarSubgraphFree H ε G`. -/
theorem isEpsFar_free_iff_isEpsFarSubgraphFree [Fintype V]
    (H : SimpleGraph W) (ε : ℝ) (G : SimpleGraph V) :
    IsEpsFar H.Free ε G ↔ IsEpsFarSubgraphFree H ε G := by
  rw [isEpsFar_iff_deleteEdges_of_anti (fun _ _ hle h ↦ free_mono hle h),
    isEpsFarSubgraphFree_iff]

/-- If `G` is `ε`-far from being `H`-free with `0 ≤ ε`, then `G` contains a copy of `H`. -/
theorem IsEpsFarSubgraphFree.nonempty_copy [Fintype V] {H : SimpleGraph W}
    {ε : ℝ} {G : SimpleGraph V} (hfar : IsEpsFarSubgraphFree H ε G) (hε : 0 ≤ ε) :
    Nonempty (SimpleGraph.Copy H G) := by
  have h0 : ((∅ : Finset (Sym2 V)).card : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  rw [isEpsFarSubgraphFree_iff] at hfar
  have hnot := hfar ∅ h0
  rw [Finset.coe_empty, deleteEdges_empty, not_free] at hnot
  exact hnot

/-- If `G` is `ε`-far from being `H`-free with `0 ≤ ε`, then `|V(H)| ≤ |V(G)|`. -/
theorem IsEpsFarSubgraphFree.card_le [Fintype W] [Fintype V] {H : SimpleGraph W}
    {ε : ℝ} {G : SimpleGraph V} (hfar : IsEpsFarSubgraphFree H ε G) (hε : 0 ≤ ε) :
    Fintype.card W ≤ Fintype.card V :=
  let ⟨h⟩ := hfar.nonempty_copy hε
  Fintype.card_le_of_injective h h.injective

/-- If `0 ≤ ε` and `G` is `ε`-far from `H.Free`, then `|V(H)| ≤ |V(G)|`. -/
theorem IsEpsFar.card_le_of_nonneg [Fintype W] [Fintype V] {H : SimpleGraph W}
    {ε : ℝ} {G : SimpleGraph V} (hε : 0 ≤ ε) (hfar : IsEpsFar H.Free ε G) :
    Fintype.card W ≤ Fintype.card V :=
  ((isEpsFar_free_iff_isEpsFarSubgraphFree H ε G).mp hfar).card_le hε

/-- If `G` is `ε`-far from being `H`-free and `⊥` is `H`-free, then `ε · |V(G)| < |E(G)|`. -/
theorem IsEpsFarSubgraphFree.lt_card_edgeFinset_of_free_bot [Fintype V]
    {H : SimpleGraph W} {ε : ℝ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfar : IsEpsFarSubgraphFree H ε G) (hbot : H.Free (⊥ : SimpleGraph V)) :
    ε * (Fintype.card V : ℝ) < (G.edgeFinset.card : ℝ) := by
  rw [isEpsFarSubgraphFree_iff] at hfar
  by_contra hle
  apply hfar G.edgeFinset (not_lt.mp hle)
  rw [coe_edgeFinset, deleteEdges_edgeSet, sdiff_self]
  exact hbot

/-- If `G` is `ε`-far from being `H`-free and `H` has at least one edge, then
`ε · |V(G)| < |E(G)|`. -/
theorem IsEpsFarSubgraphFree.lt_card_edgeFinset [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {ε : ℝ}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfar : IsEpsFarSubgraphFree H ε G) (he : H.edgeFinset.Nonempty) :
    ε * (Fintype.card V : ℝ) < (G.edgeFinset.card : ℝ) :=
  hfar.lt_card_edgeFinset_of_free_bot (free_bot (edgeFinset_nonempty.mp he))

/-- Finite-family `ℍ`-freeness is downward monotone with respect to `G' ≤ G`. -/
theorem IsFamilySubgraphFree.mono {ι : Type*} {I : Finset ι} {W : ι → Type*}
    {H : ∀ i, SimpleGraph (W i)} {G' G : SimpleGraph V}
    (hle : G' ≤ G) (h : IsFamilySubgraphFree I H G) :
    IsFamilySubgraphFree I H G' := by
  rw [isFamilySubgraphFree_iff] at h ⊢
  exact fun i hi ↦ free_mono hle (h i hi)

/-- Because `ℍ`-freeness is closed under edge deletion, `ε`-farness from `IsFamilySubgraphFree I H`
under symmetric edge difference is equivalent to `IsEpsFarFamilySubgraphFree I H ε G`. -/
theorem isEpsFar_isFamilySubgraphFree_iff_isEpsFarFamilySubgraphFree
    {ι : Type*} [Fintype V] (I : Finset ι) {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) (ε : ℝ) (G : SimpleGraph V) :
    IsEpsFar (IsFamilySubgraphFree I H) ε G ↔ IsEpsFarFamilySubgraphFree I H ε G := by
  rw [isEpsFar_iff_deleteEdges_of_anti (fun _ _ hle h ↦ h.mono hle),
    isEpsFarFamilySubgraphFree_iff]

/-- If `G` is `ε`-far from being `ℍ`-free for a nonempty finite family `ℍ = {H i}_{i ∈ I}`, then
there exists `i ∈ I` such that `G` is `(ε / |I|)`-far from being `(H i)`-free. -/
theorem exists_isEpsFarSubgraphFree_div_card_of_isEpsFarFamilySubgraphFree
    {ι : Type*} [Fintype V] {I : Finset ι} {W : ι → Type*}
    {H : ∀ i, SimpleGraph (W i)} {ε : ℝ} {G : SimpleGraph V}
    (hI : I.Nonempty) (hfar : IsEpsFarFamilySubgraphFree I H ε G) :
    ∃ i ∈ I, IsEpsFarSubgraphFree (H i) (ε / (I.card : ℝ)) G := by
  classical
  rw [isEpsFarFamilySubgraphFree_iff] at hfar
  by_contra hnot
  have hex : ∀ i ∈ I, ∃ F : Finset (Sym2 V),
      (F.card : ℝ) ≤ ε / (I.card : ℝ) * (Fintype.card V : ℝ) ∧
      (H i).Free (G.deleteEdges (F : Set (Sym2 V))) := by
    intro i hi
    by_contra hnoti
    apply hnot
    refine ⟨i, hi, ?_⟩
    rw [isEpsFarSubgraphFree_iff]
    intro F hF hfree
    exact hnoti ⟨F, hF, hfree⟩
  choose F hF using hex
  let F_all : Finset (Sym2 V) := I.biUnion (fun i ↦ if hi : i ∈ I then F i hi else ∅)
  have hcard_le : (F_all.card : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
    have hbi : (F_all.card : ℝ) ≤
        ∑ i ∈ I, ((if hi : i ∈ I then F i hi else ∅).card : ℝ) :=
      (Nat.cast_le.mpr Finset.card_biUnion_le).trans_eq (Nat.cast_sum _ _)
    have hsum : ∑ i ∈ I, ((if hi : i ∈ I then F i hi else ∅).card : ℝ) ≤
        ∑ _i ∈ I, (ε / (I.card : ℝ) * (Fintype.card V : ℝ)) := by
      refine Finset.sum_le_sum (fun i hi ↦ ?_)
      simp only [hi, ↓reduceDIte]
      exact (hF i hi).1
    have hconst : ∑ _i ∈ I, (ε / (I.card : ℝ) * (Fintype.card V : ℝ)) =
        ε * (Fintype.card V : ℝ) := by
      have hI0 : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.card_ne_zero
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hI0]
    linarith
  apply hfar F_all hcard_le
  rw [isFamilySubgraphFree_iff]
  intro i hi
  have hsub : F i hi ⊆ F_all := by
    intro e he
    rw [Finset.mem_biUnion]
    exact ⟨i, hi, by simp [hi, he]⟩
  exact free_mono (deleteEdges_anti (Finset.coe_subset.mpr hsub)) (hF i hi).2

end FarnessAndFamily

/-! ### 4. Packing Edge-Disjoint Copies in $\varepsilon$-Far Graphs (`3-graph-version.tex:32-50`) -/

section EdgeDisjointCopies

/-- Given an edge-disjoint family `ℋ` of copies of `H` in `G` with `|ℋ| · |E(H)| ≤ ε · |V(G)|`,
if `G` is `ε`-far from being `H`-free and `H` has at least one edge, then there exists a copy `h`
outside `ℋ` that is edge-disjoint from every copy in `ℋ`. -/
theorem exists_edgeDisjoint_copy_of_card_mul_le [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {ε : ℝ} {G : SimpleGraph V}
    [DecidableEq (SimpleGraph.Copy H G)]
    (hfar : IsEpsFarSubgraphFree H ε G) (he : H.edgeFinset.Nonempty)
    {ℋ : Finset (SimpleGraph.Copy H G)} (hdisj : IsEdgeDisjointFamily ℋ)
    (hcard : (ℋ.card : ℝ) * (H.edgeFinset.card : ℝ) ≤ ε * (Fintype.card V : ℝ)) :
    ∃ h : SimpleGraph.Copy H G,
      h ∉ ℋ ∧ (∀ h' ∈ ℋ, AreEdgeDisjoint h h') ∧ IsEdgeDisjointFamily (insert h ℋ) := by
  classical
  have hEdges : ((copyUnionEdges ℋ).card : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
    rw [card_copyUnionEdges_of_isEdgeDisjointFamily hdisj, Nat.cast_mul]
    exact hcard
  rw [isEpsFarSubgraphFree_iff] at hfar
  have hnot := hfar (copyUnionEdges ℋ) hEdges
  rw [not_free] at hnot
  rcases hnot with ⟨h₀⟩
  let h : SimpleGraph.Copy H G := copyOfLE (deleteEdges_le _) h₀
  have hnew : ∀ h' ∈ ℋ, AreEdgeDisjoint h h' := by
    intro h' hh'
    rw [areEdgeDisjoint_iff, Finset.disjoint_left]
    intro e he_mem he'
    rw [mem_copyEdgeFinset] at he_mem
    rcases he_mem with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, mem_edgeSet] at he₀
      rw [copyEdgeEmbedding_mk, copyOfLE_apply, copyOfLE_apply] at he'
      have hadj : (G.deleteEdges (copyUnionEdges ℋ : Set (Sym2 V))).Adj (h₀ a) (h₀ b) :=
        h₀.toHom.map_adj he₀
      rw [deleteEdges_adj, Finset.mem_coe] at hadj
      exact hadj.2 (mem_copyUnionEdges.mpr ⟨h', hh', he'⟩)
  have hnotin : h ∉ ℋ := by
    intro hh
    have hdisj_self : Disjoint (copyEdgeFinset h) (copyEdgeFinset h) :=
      areEdgeDisjoint_iff.mp (hnew h hh)
    rw [disjoint_self, Finset.bot_eq_empty, ← Finset.card_eq_zero,
      card_copyEdgeFinset] at hdisj_self
    exact he.card_ne_zero hdisj_self
  exact ⟨h, hnotin, hnew, hdisj.insert hnew⟩

/-- Quotient form of the edge-disjoint copy extension step: if `|ℋ| < ε · |V(G)| / |E(H)|`, we
can insert a new copy `h ∉ ℋ` while preserving pairwise edge-disjointness. -/
theorem exists_insert_edgeDisjoint_copy_of_card_lt [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {ε : ℝ} {G : SimpleGraph V}
    [DecidableEq (SimpleGraph.Copy H G)]
    (hfar : IsEpsFarSubgraphFree H ε G) (he : H.edgeFinset.Nonempty)
    {ℋ : Finset (SimpleGraph.Copy H G)} (hdisj : IsEdgeDisjointFamily ℋ)
    (hcard : (ℋ.card : ℝ) < ε * (Fintype.card V : ℝ) / (H.edgeFinset.card : ℝ)) :
    ∃ h : SimpleGraph.Copy H G,
      h ∉ ℋ ∧ IsEdgeDisjointFamily (insert h ℋ) ∧ (insert h ℋ).card = ℋ.card + 1 := by
  have hEpos : (0 : ℝ) < (H.edgeFinset.card : ℝ) := Nat.cast_pos.mpr he.card_pos
  have hmul : (ℋ.card : ℝ) * (H.edgeFinset.card : ℝ) ≤ ε * (Fintype.card V : ℝ) :=
    le_of_lt ((lt_div_iff₀ hEpos).mp hcard)
  obtain ⟨h, hnotin, _, hins⟩ := exists_edgeDisjoint_copy_of_card_mul_le hfar he hdisj hmul
  exact ⟨h, hnotin, hins, Finset.card_insert_of_notMem hnotin⟩

/-- If `G` is `ε`-far from being `H`-free and `H` has at least one edge, then there exists a
finite family `ℋ` of pairwise edge-disjoint copies of `H` in `G` with cardinality at least
`ε · |V(G)| / |E(H)|`. -/
theorem exists_edgeDisjoint_copies_of_isEpsFarSubgraphFree [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {ε : ℝ} {G : SimpleGraph V}
    (hfar : IsEpsFarSubgraphFree H ε G) (he : H.edgeFinset.Nonempty) :
    ∃ ℋ : Finset (SimpleGraph.Copy H G),
      IsEdgeDisjointFamily ℋ ∧
      ε * (Fintype.card V : ℝ) / (H.edgeFinset.card : ℝ) ≤ (ℋ.card : ℝ) := by
  classical
  let K : ℕ := ⌈ε * (Fintype.card V : ℝ) / (H.edgeFinset.card : ℝ)⌉₊
  have hind : ∀ k ≤ K, ∃ ℋ : Finset (SimpleGraph.Copy H G),
      IsEdgeDisjointFamily ℋ ∧ ℋ.card = k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, isEdgeDisjointFamily_empty, Finset.card_empty⟩
    | succ k ih =>
      intro hk
      obtain ⟨ℋ, hdisj, hcard⟩ := ih (Nat.le_of_succ_le hk)
      have hlt : (ℋ.card : ℝ) < ε * (Fintype.card V : ℝ) / (H.edgeFinset.card : ℝ) := by
        rw [hcard]
        exact Nat.lt_ceil.mp hk
      obtain ⟨h, _, hins, hcard_ins⟩ :=
        exists_insert_edgeDisjoint_copy_of_card_lt hfar he hdisj hlt
      exact ⟨insert h ℋ, hins, hcard_ins.trans (congrArg (· + 1) hcard)⟩
  obtain ⟨ℋ, hdisj, hcard⟩ := hind K le_rfl
  refine ⟨ℋ, hdisj, ?_⟩
  rw [hcard]
  exact Nat.le_ceil _

/-- Any graph `H` with at least one edge has at least two vertices. -/
theorem two_le_card_of_edgeFinset_nonempty [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (he : H.edgeFinset.Nonempty) :
    2 ≤ Fintype.card W := by
  rcases he with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, mem_edgeSet] at he
    exact Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨a, b, H.ne_of_adj he⟩)

end EdgeDisjointCopies

end Papers.arxiv_2511_10230
