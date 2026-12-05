module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2506_05861.Defs

import Papers.arxiv_2506_05861.GirthEight
import Papers.arxiv_2506_05861.GirthFive
import Papers.arxiv_2506_05861.GirthFour
import Papers.arxiv_2506_05861.GirthSixSevenNine
import Papers.arxiv_2506_05861.GirthThree
import Papers.arxiv_2506_05861.SpectralMatrix
import Papers.arxiv_2506_05861.SporadicGraphs

/-!
# Main Classification Theorem (`arXiv:2506.05861v1`)

This module proves the main classification theorem (`intro.tex:94-96`, `\label{mainresult}`) of
Krystal Guo and Gordon F. Royle, *"Cubic graphs with no eigenvalues in the interval (-2,0)"*
(`arXiv:2506.05861v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.«arxiv-2506.05861».mainresult`: a finite connected cubic graph `G` has no adjacency
  eigenvalues in `(-2, 0)` iff `G` is isomorphic to `cubicFamilyGraph n` (`X(n)`) for some
  `n ≥ 2` or to one of the five sporadic cubic graphs (`K₃ □ K₂`, `K₃,₃`, the Petersen graph, the
  dodecahedron graph, or Tutte's `8`-cage).
- `Papers.«arxiv-2506.05861».mainresult_completeEquipartite`: equivalent form expressing `K₃,₃` as
  `SimpleGraph.completeEquipartiteGraph 2 3`.
- `Papers.«arxiv-2506.05861».mainresult_components`: full componentwise extension to arbitrary
  (possibly disconnected) finite cubic graphs: `NoEigenvaluesInOpenNegTwoZero G` iff every
  connected component `C.toSimpleGraph` is isomorphic to `cubicFamilyGraph n` (`n ≥ 2`) or one of
  the five sporadic graphs.
- `Papers.«arxiv-2506.05861».classifiedGraphs_satisfy_mainresult`: joint non-vacuity verification
  confirming that `cubicFamilyGraph n` (`2 ≤ n`) and every sporadic graph in the list are
  nonempty, finite, `3`-regular, connected, and satisfy `NoEigenvaluesInOpenNegTwoZero`.

## Source correspondence

- `intro.tex` (`94-96`, `\label{mainresult}`): `mainresult`, `mainresult_completeEquipartite`,
  `mainresult_components`.
-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2506_05861

section MainClassification

/-- **Main Classification Theorem (`mainresult`, `intro.tex:94-96`)**: a finite connected cubic
graph `G` has no adjacency eigenvalues in `(-2, 0)` if and only if `G` is isomorphic to `X(n)`
(`cubicFamilyGraph n`) for some `n ≥ 2`, or to the `3`-prism `K₃ □ K₂`, the complete bipartite
graph `K₃,₃` (`completeBipartiteGraph (Fin 3) (Fin 3)`), the Petersen graph, the dodecahedron
graph, or Tutte's `8`-cage. -/
theorem mainresult {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected) :
    NoEigenvaluesInOpenNegTwoZero G ↔
      (∃ n ≥ 2, Nonempty (G ≃g cubicFamilyGraph n)) ∨
      Nonempty (G ≃g SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)) ∨
      Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨
      Nonempty (G ≃g SimpleGraph.petersenGraph) ∨
      Nonempty (G ≃g SimpleGraph.dodecahedronGraph) ∨
      Nonempty (G ≃g tutteEightCage) := by
  constructor
  · intro hno
    have : Nonempty V := hconn.nonempty
    obtain ⟨hg3, _, _, _, _, _⟩ := three_le_girth_of_isRegularOfDegree_three G hreg
    by_cases hg3' : G.girth = 3
    · exact Or.inr (Or.inl (nonempty_iso_threePrism_of_girth_three G hreg hconn hg3' hno))
    · by_cases hg4 : G.girth = 4
      · rcases girthFour_classification G hreg hconn hg4 hno with h | hfam
        · obtain ⟨e⟩ := h
          exact Or.inr (Or.inr (Or.inl ⟨e.trans completeBipartiteFinThreeIsoEquipartite.symm⟩))
        · exact Or.inl hfam
      · by_cases hg5 : G.girth = 5
        · rcases nonempty_iso_petersenGraph_or_dodecahedronGraph_of_girth_five
              G hreg hconn hg5 hno with hp | hd
          · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hd))))
        · by_cases hg6 : G.girth = 6
          · exact absurd hno (not_noEigenvaluesInOpenNegTwoZero_of_girth_six G hreg hg6)
          · by_cases hg7 : G.girth = 7
            · exact absurd hno (not_noEigenvaluesInOpenNegTwoZero_of_girth_seven G hreg hg7)
            · by_cases hg8 : G.girth = 8
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (nonempty_iso_tutteEightCage_of_girth_eight G hreg hconn hg8 hno)))))
              · exact absurd hno
                  (not_noEigenvaluesInOpenNegTwoZero_of_nine_le_girth G hreg (by omega))
  · rintro (⟨n, hn, ⟨e⟩⟩ | h | h | h | h | h)
    · exact (Iso.noEigenvaluesInOpenNegTwoZero_iff e).mpr
        (noEigenvaluesInOpenNegTwoZero_cubicFamilyGraph hn)
    · obtain ⟨e⟩ := h
      exact (Iso.noEigenvaluesInOpenNegTwoZero_iff e).mpr
        noEigenvaluesInOpenNegTwoZero_threePrism
    · obtain ⟨e⟩ := h
      exact (Iso.noEigenvaluesInOpenNegTwoZero_iff
          (e.trans completeBipartiteFinThreeIsoEquipartite)).mpr
        noEigenvaluesInOpenNegTwoZero_completeEquipartite_two_three
    · obtain ⟨e⟩ := h
      exact (Iso.noEigenvaluesInOpenNegTwoZero_iff e).mpr
        noEigenvaluesInOpenNegTwoZero_petersenGraph
    · obtain ⟨e⟩ := h
      exact (Iso.noEigenvaluesInOpenNegTwoZero_iff e).mpr
        noEigenvaluesInOpenNegTwoZero_dodecahedronGraph
    · obtain ⟨e⟩ := h
      exact (Iso.noEigenvaluesInOpenNegTwoZero_iff e).mpr
        noEigenvaluesInOpenNegTwoZero_tutteEightCage

/-- Variant of `mainresult` expressing `K₃,₃` as `SimpleGraph.completeEquipartiteGraph 2 3`. -/
theorem mainresult_completeEquipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected) :
    NoEigenvaluesInOpenNegTwoZero G ↔
      (∃ n ≥ 2, Nonempty (G ≃g cubicFamilyGraph n)) ∨
      Nonempty (G ≃g SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)) ∨
      Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph 2 3) ∨
      Nonempty (G ≃g SimpleGraph.petersenGraph) ∨
      Nonempty (G ≃g SimpleGraph.dodecahedronGraph) ∨
      Nonempty (G ≃g tutteEightCage) := by
  rw [mainresult G hreg hconn]
  have hk : Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ↔
      Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph 2 3) :=
    ⟨fun ⟨e⟩ ↦ ⟨e.trans completeBipartiteFinThreeIsoEquipartite⟩,
     fun ⟨e⟩ ↦ ⟨e.trans completeBipartiteFinThreeIsoEquipartite.symm⟩⟩
  simp only [hk]

end MainClassification

section DisconnectedGeneralization

private lemma isRegularOfDegree_connectedComponent {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (C : G.ConnectedComponent) [Fintype C] [DecidableRel C.toSimpleGraph.Adj] :
    C.toSimpleGraph.IsRegularOfDegree 3 := by
  intro x
  have hsub : G.neighborSet x.1 ⊆ C.supp := fun w hw ↦
    C.mem_supp_of_adj_mem_supp x.2 ((G.mem_neighborSet _ _).mp hw)
  rw [← C.toSimpleGraph.card_neighborFinset_eq_degree]
  calc
    #(C.toSimpleGraph.neighborFinset x) = #(G.neighborFinset x.1) := by
      refine Finset.card_bij (fun z _ ↦ z.1) ?_ ?_ ?_
      · intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz ⊢
        exact (C.toSimpleGraph_adj x.2 z.2).mp hz
      · intro z₁ _ z₂ _ hz
        exact Subtype.ext hz
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hwC : w ∈ C.supp := hsub ((G.mem_neighborSet _ _).mpr hw)
        exact ⟨⟨w, hwC⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((C.toSimpleGraph_adj x.2 hwC).mpr hw), rfl⟩
    _ = 3 := by
      rw [G.card_neighborFinset_eq_degree]
      exact hreg x.1

private lemma mMatrix_connectedComponent {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (C : G.ConnectedComponent) [Fintype C] [DecidableEq C]
    [DecidableRel C.toSimpleGraph.Adj] :
    mMatrix C.toSimpleGraph = (mMatrix G).submatrix Subtype.val Subtype.val := by
  ext x y
  rw [Matrix.submatrix_apply, mMatrix_apply, mMatrix_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [isRegularOfDegree_connectedComponent hreg C x, hreg x.1]
  · have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    simp only [hxy, hne, ↓reduceIte, C.toSimpleGraph_adj x.2 y.2]
    congr 1
    exact_mod_cast (Finset.card_bij (fun (z : C) _ ↦ z.1)
      (fun z hz ↦ by
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz ⊢
        exact ⟨(C.toSimpleGraph_adj x.2 z.2).mp hz.1, (C.toSimpleGraph_adj y.2 z.2).mp hz.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ by
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        have hwC : w ∈ C.supp := C.mem_supp_of_adj_mem_supp x.2 hw.1
        refine ⟨⟨w, hwC⟩, ?_, rfl⟩
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨(C.toSimpleGraph_adj x.2 hwC).mpr hw.1, (C.toSimpleGraph_adj y.2 hwC).mpr hw.2⟩))

private lemma mMatrix_eq_zero_of_ne_connectedComponent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hneC : G.connectedComponentMk u ≠ G.connectedComponentMk v) :
    mMatrix G u v = 0 := by
  have hne : u ≠ v := by rintro rfl; exact hneC rfl
  have hnadj : ¬ G.Adj u v := fun h ↦
    hneC (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h)
  rw [mMatrix_apply_of_ne_of_not_adj G hne hnadj]
  have hinter : G.neighborFinset u ∩ G.neighborFinset v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
    have h1 := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hw.1
    have h2 := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hw.2
    exact hneC (h1.trans h2.symm)
  rw [hinter, Finset.card_empty, Nat.cast_zero]

private lemma dotProduct_mMatrix_eq_sum_connectedComponent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C]
    [∀ C : G.ConnectedComponent, DecidableEq C]
    [∀ C : G.ConnectedComponent, DecidableRel C.toSimpleGraph.Adj]
    (x : V → ℝ) :
    x ⬝ᵥ (mMatrix G *ᵥ x) =
      ∑ C : G.ConnectedComponent,
        (fun v : C ↦ x v.1) ⬝ᵥ (mMatrix C.toSimpleGraph *ᵥ (fun v : C ↦ x v.1)) := by
  have hsymm (C : G.ConnectedComponent) (u : C) :
      G.verticesEquivSigmaConnectedComponent.symm ⟨C, u⟩ = u.1 := by
    rw [SimpleGraph.verticesEquivSigmaConnectedComponent_symm_apply]
    rfl
  simp only [dotProduct, Matrix.mulVec]
  rw [← Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent.symm _
    (fun p : V ↦ x p * ∑ v : V, mMatrix G p v * x v) (fun _ ↦ rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hsymm C u]
  congr 1
  rw [← Fintype.sum_equiv G.verticesEquivSigmaConnectedComponent.symm _
    (fun v : V ↦ mMatrix G u.1 v * x v) (fun _ ↦ rfl), Fintype.sum_sigma]
  rw [Finset.sum_eq_single C]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hsymm C v, mMatrix_connectedComponent hreg C, Matrix.submatrix_apply]
  · intro C' _ hC'
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [hsymm C' v]
    have hne : G.connectedComponentMk u.1 ≠ G.connectedComponentMk v.1 := by
      rw [u.2, v.2]; exact hC'.symm
    rw [mMatrix_eq_zero_of_ne_connectedComponent G hne, zero_mul]
  · intro hC
    exact absurd (Finset.mem_univ C) hC

/-- **Componentwise Generalization of `mainresult`**: an arbitrary (not necessarily connected)
finite cubic graph `G` has no adjacency eigenvalues in `(-2, 0)` if and only if each connected
component `C.toSimpleGraph` (`G.induce C.supp`) is isomorphic to `cubicFamilyGraph n` (`n ≥ 2`) or
one of the five sporadic cubic graphs (`K₃ □ K₂`, `K₃,₃`, Petersen, dodecahedron, or Tutte's
`8`-cage). -/
theorem mainresult_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) :
    NoEigenvaluesInOpenNegTwoZero G ↔
      ∀ C : G.ConnectedComponent,
        (∃ n ≥ 2, Nonempty (C.toSimpleGraph ≃g cubicFamilyGraph n)) ∨
        Nonempty (C.toSimpleGraph ≃g
          SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)) ∨
        Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨
        Nonempty (C.toSimpleGraph ≃g SimpleGraph.petersenGraph) ∨
        Nonempty (C.toSimpleGraph ≃g SimpleGraph.dodecahedronGraph) ∨
        Nonempty (C.toSimpleGraph ≃g tutteEightCage) := by
  classical
  constructor
  · intro hno C
    have hpsd := (mMatrix_posSemidef_iff_noEigenvaluesInOpenNegTwoZero G).mpr hno
    have hpsdC : (mMatrix C.toSimpleGraph).PosSemidef := by
      rw [mMatrix_connectedComponent hreg C]
      exact hpsd.submatrix Subtype.val
    have hnoC := (mMatrix_posSemidef_iff_noEigenvaluesInOpenNegTwoZero C.toSimpleGraph).mp hpsdC
    exact (mainresult C.toSimpleGraph (isRegularOfDegree_connectedComponent hreg C)
      C.connected_toSimpleGraph).mp hnoC
  · intro hcomp
    rw [← mMatrix_posSemidef_iff_noEigenvaluesInOpenNegTwoZero G,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_mMatrix G, fun x ↦ ?_⟩
    change 0 ≤ x ⬝ᵥ (mMatrix G *ᵥ x)
    rw [dotProduct_mMatrix_eq_sum_connectedComponent G hreg x]
    refine Finset.sum_nonneg fun C _ ↦ ?_
    have hnoC := (mainresult C.toSimpleGraph (isRegularOfDegree_connectedComponent hreg C)
      C.connected_toSimpleGraph).mpr (hcomp C)
    have hpsdC := (mMatrix_posSemidef_iff_noEigenvaluesInOpenNegTwoZero C.toSimpleGraph).mpr hnoC
    have hx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsdC).2 (fun v : C ↦ x v.1)
    simpa only [star_trivial] using hx

end DisconnectedGeneralization

section NonVacuity

private lemma connected_completeBipartiteFinThree :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
  have : Nonempty (Fin 3 ⊕ Fin 3) := ⟨.inl 0⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  rcases u with a | a <;> rcases v with b | b
  · exact SimpleGraph.Adj.reachable (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
      (.inl a) (.inr 0) by simp) |>.trans
      (SimpleGraph.Adj.reachable (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
        (.inr 0) (.inl b) by simp))
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact SimpleGraph.Adj.reachable (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
      (.inr a) (.inl 0) by simp) |>.trans
      (SimpleGraph.Adj.reachable (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
        (.inl 0) (.inr b) by simp))

private lemma isRegularOfDegree_completeBipartiteFinThree
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 := by
  intro x
  have hdeg : (SimpleGraph.completeEquipartiteGraph 2 3).degree
      (completeBipartiteFinThreeIsoEquipartite x) =
      (completeBipartiteGraph (Fin 3) (Fin 3)).degree x := by
    convert completeBipartiteFinThreeIsoEquipartite.degree_eq x
  rw [← hdeg, SimpleGraph.degree_completeEquipartiteGraph]

/-- **Joint Non-Vacuity Witness**: every graph appearing in the classification of `mainresult`
(`cubicFamilyGraph n` for `n ≥ 2` and all five sporadic cubic graphs) is nonempty, finite,
`3`-regular, connected, and satisfies `NoEigenvaluesInOpenNegTwoZero`. -/
theorem classifiedGraphs_satisfy_mainresult :
    (∀ n ≥ 2, (cubicFamilyGraph n).IsRegularOfDegree 3 ∧ (cubicFamilyGraph n).Connected ∧
      NoEigenvaluesInOpenNegTwoZero (cubicFamilyGraph n)) ∧
    ((SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)).IsRegularOfDegree 3 ∧
      (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)).Connected ∧
      NoEigenvaluesInOpenNegTwoZero
        (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2))) ∧
    ((∀ [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj],
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
      NoEigenvaluesInOpenNegTwoZero (completeBipartiteGraph (Fin 3) (Fin 3))) ∧
      ((SimpleGraph.completeEquipartiteGraph 2 3).IsRegularOfDegree 3 ∧
      (SimpleGraph.completeEquipartiteGraph 2 3).Connected ∧
      NoEigenvaluesInOpenNegTwoZero (SimpleGraph.completeEquipartiteGraph 2 3))) ∧
    (SimpleGraph.petersenGraph.IsRegularOfDegree 3 ∧ SimpleGraph.petersenGraph.Connected ∧
      NoEigenvaluesInOpenNegTwoZero SimpleGraph.petersenGraph) ∧
    (SimpleGraph.dodecahedronGraph.IsRegularOfDegree 3 ∧ SimpleGraph.dodecahedronGraph.Connected ∧
      NoEigenvaluesInOpenNegTwoZero SimpleGraph.dodecahedronGraph) ∧
    (tutteEightCage.IsRegularOfDegree 3 ∧ tutteEightCage.Connected ∧
      NoEigenvaluesInOpenNegTwoZero tutteEightCage) := by
  refine ⟨fun n hn ↦ ⟨isRegularOfDegree_cubicFamilyGraph n,
      connected_cubicFamilyGraph (by omega), noEigenvaluesInOpenNegTwoZero_cubicFamilyGraph hn⟩,
    ⟨isRegularOfDegree_threePrism, connected_threePrism, noEigenvaluesInOpenNegTwoZero_threePrism⟩,
    ⟨@fun _ ↦ ⟨isRegularOfDegree_completeBipartiteFinThree, connected_completeBipartiteFinThree,
        (Iso.noEigenvaluesInOpenNegTwoZero_iff completeBipartiteFinThreeIsoEquipartite).mpr
          noEigenvaluesInOpenNegTwoZero_completeEquipartite_two_three⟩,
     ⟨fun v ↦ by simp [SimpleGraph.degree_completeEquipartiteGraph],
      connected_completeBipartiteFinThree.map completeBipartiteFinThreeIsoEquipartite.toHom
        completeBipartiteFinThreeIsoEquipartite.surjective,
      noEigenvaluesInOpenNegTwoZero_completeEquipartite_two_three⟩⟩,
    ⟨SimpleGraph.isRegularOfDegree_petersenGraph, connected_petersenGraph,
      noEigenvaluesInOpenNegTwoZero_petersenGraph⟩,
    ⟨SimpleGraph.isRegularOfDegree_dodecahedronGraph, SimpleGraph.connected_dodecahedronGraph,
      noEigenvaluesInOpenNegTwoZero_dodecahedronGraph⟩,
    ⟨isRegularOfDegree_tutteEightCage, connected_tutteEightCage,
      noEigenvaluesInOpenNegTwoZero_tutteEightCage⟩⟩

end NonVacuity

end Papers.arxiv_2506_05861
